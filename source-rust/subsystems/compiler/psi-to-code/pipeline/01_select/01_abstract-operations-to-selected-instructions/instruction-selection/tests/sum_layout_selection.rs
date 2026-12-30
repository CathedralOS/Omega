// Integration tests pinning selected opcodes, tags, offsets, sizes, and memory
// accesses for stored sum rows prepared through Stage 04 fixture builders.
// Because dead-store elimination removes unread stores to non-escaping local
// slots, `establish-case` observes its sum through a `StructuralCase` dispatch.

use abstract_operations::{
    AbstractOperation, AbstractOperationPlan, AbstractStructuralCaseSuccessor,
};
use optimization_unit::reconstruct_psi_optimization_unit_seed;
use selected_instructions::{
    SelectedInstruction, SelectedInstructionKind, SelectedSuccessor, SelectedTerminator,
};
use semantic_vocabulary::{
    IntegerValue, ScalarType, StructuralFieldId, StructuralTypeId, WorkScheduleIdentity,
};
use target_lowering::test_support::*;
use target_operations::{
    TargetCasePointerSlot, TargetControlCaseSuccessor, TargetControlTerminator,
    TargetOperationPlan, TargetStructuralCaseSource, TargetStructuralHomeLayout,
    TargetUnitOperation, TargetUnitScalarArgumentSource,
};
use target_operations_to_selected_instructions::test_support as selection;
use terminal_psi::{
    BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalIdentityTableBuilder, TerminalModule,
};

#[test]
fn stored_sum_rows_select_the_same_instructions_as_main() {
    let dump = [
        tag_only(),
        payload_behind_pointer(),
        tag_only_behind_pointer(),
        sum_inside_record(),
        membership_behind_pointer(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
        establish_case(),
        activation_claim(),
    ]
    .join("");
    let expected = include_str!("sum_layout_selection.expected.txt");
    assert_eq!(dump, expected, "selected opcodes, offsets, tags, and sizes");
}

#[test]
fn a_returned_sum_keeps_its_tag_and_payload_locations() {
    let mut names = TerminalIdentityTableBuilder::default();
    let field = names.intern("value");
    let types = [sum_type(
        1,
        names.intern("Outcome"),
        &mut names,
        &[scalar_field(1, field, u32_type())],
    )];
    let geometry = calling_conventions::terminal_layout::NativeGeometry::new(&types).unwrap();
    let layout = geometry.sum_layout(ty(1)).unwrap();
    let shape = layout.shape;
    let accepts = |home: TargetStructuralHomeLayout| home.checked_shape(ty(1), &geometry);
    assert_eq!(
        accepts(TargetStructuralHomeLayout::Sum(layout.clone().into())),
        Some(shape)
    );
    assert_eq!(accepts(TargetStructuralHomeLayout::Aggregate(shape)), None);
    let mut moved_tag = layout.clone();
    moved_tag.tag_byte_offset += 1;
    assert_eq!(
        accepts(TargetStructuralHomeLayout::Sum(moved_tag.into())),
        None
    );
    let mut moved_field = layout;
    moved_field.cases[0].fields[0].byte_offset += 1;
    assert_eq!(
        accepts(TargetStructuralHomeLayout::Sum(moved_field.into())),
        None
    );
}

#[test]
fn authored_dispatch_uses_the_declared_bytes_and_case_values() {
    for (width, offset, tags) in [
        (1, 0, [7, 42]),
        (3, 1, [0x01_02_03, 0xff_ff_fe]),
        (8, 0, [1 << 63, u64::MAX]),
    ] {
        let (mut names, sum) = authored_tag(width, offset, tags);
        let extent = offset + width;
        let reference = reference_type(2, names.intern("ReadingRef"), ty(1));
        let selected = dispatch(
            "authored tag",
            names,
            vec![sum, reference],
            ty(2),
            vec![StructuralPathSegment::Referent],
        );
        for tag in tags {
            assert!(
                selected.contains(&format!("case tag={tag} size={extent}")),
                "{selected}"
            );
        }
        assert!(
            selected.contains(&format!("MaterializeI64 Unsigned({})", tags[0])),
            "{selected}"
        );
        match width {
            1 => assert!(selected.contains("Load8 { byte_offset: 0 }")),
            3 => {
                assert!(selected.contains("Load16 { byte_offset: 1 }"), "{selected}");
                assert!(selected.contains("Load8 { byte_offset: 3 }"), "{selected}");
                assert!(selected.contains("BitwiseOrI64"), "{selected}");
            }
            8 => assert!(selected.contains("Load64 { byte_offset: 0 }")),
            _ => unreachable!(),
        }
    }
}

fn authored_tag(
    width: u64,
    offset: u64,
    tags: [u64; 2],
) -> (TerminalIdentityTableBuilder, StructuralTypeDeclaration) {
    let mut names = TerminalIdentityTableBuilder::default();
    let mut sum = sum_type(1, names.intern("Reading"), &mut names, &[]);
    let StructuralTypeShape::Sum { cases } = sum.shape else {
        unreachable!()
    };
    let extent = offset + width;
    sum.shape = StructuralTypeShape::TargetSum {
        fields: Vec::new(),
        cases,
        storage: terminal_psi::StructuralSumStorage::Resolved(std::sync::Arc::new(
            layout_plans::ConventionalSumGeometry {
                storage: layout_plans::StorageGeometry {
                    byte_size: extent,
                    byte_alignment: 1,
                },
                tag: layout_plans::StorageGeometry {
                    byte_size: width,
                    byte_alignment: 1,
                },
                tag_byte_offset: offset,
                common_field_offsets: Vec::new(),
                payload_byte_offset: extent,
                case_field_offsets: vec![vec![], vec![]],
                discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
                case_tag_values: Some(tags.to_vec()),
            },
        )),
    };
    (names, sum)
}

#[test]
fn authored_case_construction_writes_only_the_selected_tag_bytes() {
    for (width, offset, tags) in [
        (1, 0, [42, 7]),
        (3, 1, [0x010203, 0x040506]),
        (8, 0, [1 << 63, 7]),
    ] {
        let (names, sum) = authored_tag(width, offset, tags);
        let selected = establish(names, sum);
        match width {
            1 => assert!(selected.contains("MaterializeI64 Unsigned(42)\n  Store { byte_offset: 0, byte_size: 1 }"), "{selected}"),
            3 => {
                assert!(selected.contains("MaterializeI64 Unsigned(515)\n  Store { byte_offset: 1, byte_size: 2 }"), "{selected}");
                assert!(selected.contains("MaterializeI64 Unsigned(1)\n  Store { byte_offset: 3, byte_size: 1 }"), "{selected}");
            }
            8 => assert!(selected.contains("MaterializeI64 Unsigned(9223372036854775808)\n  Store { byte_offset: 0, byte_size: 8 }"), "{selected}"),
            _ => unreachable!(),
        }
    }
}

#[test]
fn borrowed_storage_maps_each_case_to_its_own_payload_at_the_shared_offset() {
    let (mut names, mut reading) = authored_tag(1, 0, [42, 7]);
    let byte = |sign| semantic_vocabulary::IntegerType::new(sign, 8).unwrap();
    let fields = [
        scalar_field(
            1,
            names.intern("code"),
            byte(semantic_vocabulary::IntegerSign::Unsigned),
        ),
        scalar_field(
            2,
            names.intern("degrees"),
            byte(semantic_vocabulary::IntegerSign::Signed),
        ),
    ];
    let StructuralTypeShape::TargetSum {
        cases,
        storage: terminal_psi::StructuralSumStorage::Resolved(geometry),
        ..
    } = &mut reading.shape
    else {
        unreachable!()
    };
    let geometry = std::sync::Arc::make_mut(geometry);
    geometry.storage.byte_size = 2;
    geometry.payload_byte_offset = 1;
    for ((case, offsets), mut field) in cases
        .iter_mut()
        .zip(&mut geometry.case_field_offsets)
        .zip(fields)
    {
        field.storage = Some(semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset: 1 });
        case.fields.push(field);
        offsets.push(1);
    }
    let types = [reading.clone()];
    let geometry = calling_conventions::terminal_layout::NativeGeometry::new(&types).unwrap();
    let recipe = geometry.borrowed_storage(ty(1)).unwrap();
    assert_eq!(recipe.byte_size, 2);
    let tag = recipe.discriminators().next().unwrap();
    assert_eq!((tag.byte_offset, tag.tag_byte_size), (0, 1));
    let tags: Vec<_> = recipe
        .discriminator_cases(tag)
        .map(|row| (row.case, row.native_tag))
        .collect();
    assert_eq!(tags, [(case_id(1), 42), (case_id(2), 7)]);
    assert_eq!(recipe.fields().len(), 2);
    for (ordinal, field) in recipe.fields().iter().enumerate() {
        let id = (ordinal + 1) as u64;
        assert_eq!(field.byte_offset, 1);
        assert_eq!(
            recipe.field_path(field).collect::<Vec<_>>(),
            [
                semantic_vocabulary::CanonicalStructuralPathSegment::Case(case_id(id)),
                semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    StructuralFieldId::new(id).unwrap()
                ),
            ]
        );
    }
    // A member that disagrees with its selected sum layout changes identity
    // and must never supply a boundary recipe for the original bytes.
    let mut identity = Vec::new();
    target_vocabulary::identity::structural_types::encode_structural_type(&mut identity, &reading);
    if let StructuralTypeShape::TargetSum { cases, .. } = &mut reading.shape {
        cases[1].fields[0].storage =
            Some(semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset: 0 });
    }
    let mut changed = Vec::new();
    target_vocabulary::identity::structural_types::encode_structural_type(&mut changed, &reading);
    assert_ne!(changed, identity);
    let types = [reading];
    let geometry = calling_conventions::terminal_layout::NativeGeometry::new(&types).unwrap();
    assert!(geometry.borrowed_storage(ty(1)).is_none());
}

#[test]
fn placing_an_entire_u32_payload_preserves_its_native_shape() {
    let (mut names, mut reading) = authored_tag(1, 0, [42, 7]);
    let mut field = scalar_field(1, names.intern("number"), u32_type());
    field.storage = Some(semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset: 4 });
    let StructuralTypeShape::TargetSum {
        cases,
        storage: terminal_psi::StructuralSumStorage::Resolved(geometry),
        ..
    } = &mut reading.shape
    else {
        unreachable!()
    };
    let geometry = std::sync::Arc::make_mut(geometry);
    geometry.storage = layout_plans::StorageGeometry {
        byte_size: 8,
        byte_alignment: 4,
    };
    geometry.payload_byte_offset = 4;
    geometry.case_field_offsets[0].push(4);
    cases[0].fields.push(field);
    let selected = establish(names, reading);
    assert!(
        selected.contains("MaterializeI64 Unsigned(37)"),
        "{selected}"
    );
    assert!(
        selected.contains("Store { byte_offset: 4, byte_size: 4 }"),
        "{selected}"
    );
}

fn tag_only() -> String {
    let mut names = TerminalIdentityTableBuilder::default();
    let sum = sum_type(1, names.intern("TagOnly"), &mut names, &[]);
    dispatch("tag-only", names, vec![sum], ty(1), Vec::new())
}

fn payload_behind_pointer() -> String {
    let mut names = TerminalIdentityTableBuilder::default();
    let byte = names.intern("byte");
    let sum = sum_type(
        1,
        names.intern("Payload"),
        &mut names,
        &[scalar_field(1, byte, u32_type())],
    );
    let reference = reference_type(2, names.intern("PayloadRef"), ty(1));
    dispatch(
        "payload-behind-pointer",
        names,
        vec![sum, reference],
        ty(2),
        vec![StructuralPathSegment::Referent],
    )
}

fn tag_only_behind_pointer() -> String {
    let mut names = TerminalIdentityTableBuilder::default();
    let sum = sum_type(1, names.intern("Pointed"), &mut names, &[]);
    let reference = reference_type(2, names.intern("PointedRef"), ty(1));
    dispatch(
        "tag-only-behind-pointer",
        names,
        vec![sum, reference],
        ty(2),
        vec![StructuralPathSegment::Referent],
    )
}

fn sum_inside_record() -> String {
    let mut names = TerminalIdentityTableBuilder::default();
    let prefix = names.intern("prefix");
    let body = names.intern("body");
    let sum = sum_type(1, names.intern("Inner"), &mut names, &[]);
    let record = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: ty(2),
        identity: names.intern("Outer"),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: vec![
                scalar_field(1, prefix, u32_type()),
                StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(2).unwrap(),
                    identity: body,
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(ty(1)),
                    storage: None,
                },
            ],
        },
        scalar_restriction: None,
        requires: Vec::new(),
    };
    dispatch(
        "sum-inside-record",
        names,
        vec![sum, record],
        ty(2),
        vec![StructuralPathSegment::Field(body)],
    )
}

#[test]
fn membership_uses_the_selected_boolean_carrier() {
    let byte = membership_behind_pointer(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));
    for bits in [1, 16] {
        let width = semantic_vocabulary::BooleanWidth::new(bits).unwrap();
        assert_eq!(
            membership_behind_pointer(ScalarType::BooleanBits(width)),
            byte
        );
    }
}

fn membership_behind_pointer(scalar_type: ScalarType) -> String {
    let mut result = boolean_result();
    result.scalar_type = scalar_type;
    let mut names = TerminalIdentityTableBuilder::default();
    let payload = names.intern("payload");
    let sum = sum_type(
        1,
        names.intern("Member"),
        &mut names,
        &[scalar_field(1, payload, u32_type())],
    );
    let reference = reference_type(2, names.intern("MemberRef"), ty(1));
    let plan = plan(
        names,
        vec![sum, reference],
        function_with_body(
            vec![parameter(ty(2))],
            vec![entry(
                1,
                vec![
                    AbstractOperation::StructuralCaseMembership {
                        psi_operation: op(1),
                        result,
                        source: place(1),
                        path: vec![StructuralPathSegment::Referent],
                        case: case_id(1),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        ),
    );
    let geometry = geometry(&plan, ty(2), &[StructuralPathSegment::Referent]);
    assert_eq!(geometry.pointer_slots.len(), 1);
    let membership = TargetUnitOperation::StructuralCaseMembership {
        psi_operation: op(1),
        result,
        source: place(1),
        path: vec![StructuralPathSegment::Referent].into(),
        tag_byte_offset: 0,
        tag_byte_size: 4,
        discriminant: calling_conventions::SumDiscriminantEncoding::Tagged,
        case: case_id(1),
        case_tag: 0,
        indices: Vec::new().into(),
        pointer_slots: carried_slots(&geometry).into(),
    };
    let target = target_plan(&plan, vec![block(1, vec![membership], return_unit(1))]);
    select("membership-behind-pointer", &plan, target)
}

fn establish_case() -> String {
    let mut names = TerminalIdentityTableBuilder::default();
    let sum = sum_type(1, names.intern("Established"), &mut names, &[]);
    establish(names, sum)
}

fn establish(names: TerminalIdentityTableBuilder, sum: StructuralTypeDeclaration) -> String {
    let result = structural_result(place(1), ty(1));
    let mut operations = Vec::new();
    let mut lowered = Vec::new();
    let mut fields = Vec::new();
    for (index, field) in sum.shape.cases()[0].fields.iter().enumerate() {
        let ScalarType::Integer(integer) = field.field_type.scalar_type().unwrap() else {
            unreachable!()
        };
        let ordinal = index as u64 + 1;
        let value = IntegerValue::Unsigned(37);
        operations.push(AbstractOperation::IntegerConstant {
            observed: None,
            psi_operation: op(ordinal),
            result: val(ordinal),
            scalar_type: ScalarType::Integer(integer),
            value,
        });
        lowered.push(TargetUnitOperation::IntegerConstant {
            psi_operation: op(ordinal),
            result: val(ordinal),
            scalar_type: integer,
            value,
        });
        fields.push(terminal_psi::RecordFieldInitializer {
            field: field.id,
            value: terminal_psi::RecordFieldValue::Scalar {
                value: val(ordinal),
                range_obligation: None,
            },
        });
    }
    let operation = op(fields.len() as u64 + 1);
    operations.push(AbstractOperation::EstablishCase {
        psi_operation: operation,
        result: result.clone(),
        result_case: case_id(1),
        fields: fields.clone(),
    });
    let arms = vec![
        AbstractStructuralCaseSuccessor {
            psi_edge: edge(1),
            target: block_id(2),
            case: case_id(1),
            payloads: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        },
        AbstractStructuralCaseSuccessor {
            psi_edge: edge(2),
            target: block_id(3),
            case: case_id(2),
            payloads: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        },
    ];
    operations.push(AbstractOperation::StructuralCase {
        psi_block: block_id(1),
        source: place(1),
        path: Vec::new(),
        cases: arms.clone(),
    });
    let plan = plan(
        names,
        vec![sum],
        function_with_body(
            Vec::new(),
            vec![
                entry(1, operations),
                entry(
                    2,
                    vec![AbstractOperation::ReturnUnit {
                        psi_edge: edge(3),
                        cleanup_actions: Vec::new(),
                    }],
                ),
                entry(
                    3,
                    vec![AbstractOperation::ReturnUnit {
                        psi_edge: edge(4),
                        cleanup_actions: Vec::new(),
                    }],
                ),
            ],
        ),
    );
    let layout = std::sync::Arc::new(sum_layout(&plan, ty(1)));
    let result_home = home(
        operation,
        &result,
        TargetStructuralHomeLayout::Sum(layout.clone()),
    );
    lowered.push(TargetUnitOperation::EstablishCase {
        psi_operation: operation,
        result_home: result_home.clone(),
        result_case: case_id(1),
        fields: fields.into(),
    });
    let terminator = TargetControlTerminator::StructuralCase {
        psi_block: block_id(1),
        indices: std::sync::Arc::from([]),
        source: TargetStructuralCaseSource::Home(result_home),
        path: std::sync::Arc::from([]),
        byte_offset: 0,
        region_byte_size: layout.shape.byte_size,
        cases: arms
            .iter()
            .enumerate()
            .map(|(ordinal, arm)| TargetControlCaseSuccessor {
                psi_edge: arm.psi_edge,
                case: arm.case,
                case_tag: layout.case_selector(ordinal).unwrap(),
                target: arm.target,
                payloads: std::sync::Arc::from([]),
                structural_bindings: std::sync::Arc::from([]),
                structural_indices: std::sync::Arc::from([]),
                work: std::sync::Arc::from([]),
                cleanup_actions: std::sync::Arc::from([]),
            })
            .collect(),
        layout,
        pointer_slots: std::sync::Arc::from([]),
    };
    let target = target_plan(
        &plan,
        vec![
            block(1, lowered, terminator),
            block(2, Vec::new(), return_unit(3)),
            block(3, Vec::new(), return_unit(4)),
        ],
    );
    select("establish-case", &plan, target)
}

fn activation_claim() -> String {
    let mut names = TerminalIdentityTableBuilder::default();
    let bound = names.intern("bound");
    let sum = sum_type(
        1,
        names.intern("Claim"),
        &mut names,
        &[scalar_field(1, bound, u64_type())],
    );
    let result = structural_result(place(1), ty(1));
    let integer = u64_type();
    let plan = plan(
        names,
        vec![sum],
        function_with_body(
            vec![parameter_at(2, ty(1))],
            vec![entry(
                1,
                vec![
                    AbstractOperation::IntegerConstant {
                        observed: None,
                        psi_operation: op(1),
                        result: val(1),
                        scalar_type: ScalarType::Integer(integer),
                        value: IntegerValue::Unsigned(4),
                    },
                    AbstractOperation::EstablishActivationClaim {
                        psi_operation: op(2),
                        result: result.clone(),
                        bound: 8,
                        committed: val(1),
                        backing_type: ty(1),
                        established_case: case_id(1),
                        rejected_case: case_id(2),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        ),
    );
    let layout = sum_layout(&plan, ty(1));
    let claim = TargetUnitOperation::EstablishActivationClaim {
        psi_operation: op(2),
        result_home: home(
            op(2),
            &result,
            TargetStructuralHomeLayout::Sum(layout.into()),
        ),
        bound: 8,
        committed: TargetUnitScalarArgumentSource::IntegerImmediate {
            defining_operation: op(1),
            source_value: val(1),
            scalar_type: integer,
            value: IntegerValue::Unsigned(4),
        },
        backing_type: ty(1),
        established_case: case_id(1),
        rejected_case: case_id(2),
    };
    let constant = TargetUnitOperation::IntegerConstant {
        psi_operation: op(1),
        result: val(1),
        scalar_type: integer,
        value: IntegerValue::Unsigned(4),
    };
    let target = target_plan(&plan, vec![block(1, vec![constant, claim], return_unit(1))]);
    select("activation-claim", &plan, target)
}

fn dispatch(
    name: &str,
    names: TerminalIdentityTableBuilder,
    types: Vec<StructuralTypeDeclaration>,
    root: StructuralTypeId,
    path: Vec<StructuralPathSegment>,
) -> String {
    let arms = vec![
        AbstractStructuralCaseSuccessor {
            psi_edge: edge(1),
            target: block_id(2),
            case: case_id(1),
            payloads: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        },
        AbstractStructuralCaseSuccessor {
            psi_edge: edge(2),
            target: block_id(3),
            case: case_id(2),
            payloads: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        },
    ];
    let plan = plan(
        names,
        types,
        function_with_body(
            vec![parameter(root)],
            vec![
                entry(
                    1,
                    vec![AbstractOperation::StructuralCase {
                        psi_block: block_id(1),
                        source: place(1),
                        path: path.clone(),
                        cases: arms.clone(),
                    }],
                ),
                entry(
                    2,
                    vec![AbstractOperation::ReturnUnit {
                        psi_edge: edge(3),
                        cleanup_actions: Vec::new(),
                    }],
                ),
                entry(
                    3,
                    vec![AbstractOperation::ReturnUnit {
                        psi_edge: edge(4),
                        cleanup_actions: Vec::new(),
                    }],
                ),
            ],
        ),
    );
    let geometry = geometry(&plan, root, &path);
    let selected = sum_layout(&plan, geometry.selected);
    let layouts =
        legalized_operations::native_geometry::NativeGeometry::new(&plan.structural_types, HOST())
            .unwrap();
    let root_declaration = plan
        .structural_types
        .iter()
        .find(|declaration| declaration.id == root)
        .unwrap_or_else(|| panic!("{name}: missing root declaration"));
    let root_layout = if matches!(
        root_declaration.shape,
        terminal_psi::sum_or_mixed_shape_pattern!()
    ) {
        TargetStructuralHomeLayout::Sum(
            layouts
                .sum_layout(root)
                .unwrap_or_else(|error| panic!("{name}: root sum layout {error:?}"))
                .into(),
        )
    } else {
        TargetStructuralHomeLayout::Aggregate(
            legalized_operations::structural_inputs::shape(root, &layouts)
                .unwrap_or_else(|| panic!("{name}: root aggregate shape")),
        )
    };
    let source = TargetStructuralCaseSource::BorrowedParameter {
        parameter: abi_parameter(&plan, &plan.functions[0].structural_parameters[0]),
        layout: root_layout,
    };
    let terminator = TargetControlTerminator::StructuralCase {
        psi_block: block_id(1),
        indices: std::sync::Arc::from([]),
        source,
        path: path.clone().into(),
        byte_offset: geometry.byte_offset,
        layout: selected.clone().into(),
        pointer_slots: carried_slots(&geometry).into(),
        region_byte_size: carried_region_size(&plan, &geometry, selected.shape.byte_size),
        cases: arms
            .iter()
            .enumerate()
            .map(|(ordinal, arm)| TargetControlCaseSuccessor {
                psi_edge: arm.psi_edge,
                case: arm.case,
                case_tag: selected.case_selector(ordinal).unwrap(),
                target: arm.target,
                payloads: std::sync::Arc::from([]),
                structural_bindings: std::sync::Arc::from([]),
                structural_indices: std::sync::Arc::from([]),
                work: std::sync::Arc::from([]),
                cleanup_actions: std::sync::Arc::from([]),
            })
            .collect(),
    };
    let target = target_plan(
        &plan,
        vec![
            block(1, Vec::new(), terminator),
            block(2, Vec::new(), return_unit(3)),
            block(3, Vec::new(), return_unit(4)),
        ],
    );
    select(name, &plan, target)
}

fn select(name: &str, plan: &AbstractOperationPlan, target: TargetOperationPlan) -> String {
    let unit = reconstruct_psi_optimization_unit_seed(plan, WorkScheduleIdentity::new(1).unwrap())
        .unwrap_or_else(|error| panic!("{name}: unit {error:?}"));
    let module = TerminalModule::for_entry(plan.entry);
    let interrupts = provider_cohorts::AdmittedInstalledInterruptCohort::empty(plan.psi);
    let callable_program =
        optimization_unit_semantics::callable_values::optimized_callable_values(&unit)
            .unwrap_or_else(|reason| panic!("{name}: callable projection {reason}"));
    assert!(
        callable_program
            .bodies
            .iter()
            .all(|(_, body)| body.invocations.is_empty()),
        "{name}: the sum-layout fixture has no call occurrences"
    );
    let callable_bindings = NativeCallableBindings::default();
    let prepared = prepare_fixture_execution_plan(
        &target,
        &unit,
        BoundaryOriginFacts {
            installation: None,
            target_context: None,
            module: &module,
        },
        &callable_bindings,
        &interrupts,
        fixture_types(),
    )
    .unwrap_or_else(|error| panic!("{name}: prepare {error:?}"));
    // From here selection sees the prepared plan and nothing behind it.
    let mut session = selection::PreparedSelectionSession::prepare::<selection::SingleRange>(
        selection::FixtureInput(
            prepared,
            selection::BoundInstallations::empty(interrupts.psi()),
        ),
    )
    .unwrap_or_else(|error| panic!("{name}: select {error:?}"));
    let mut text = format!("== {name}\n");
    let mut sources = session.take_wave_sources();
    let mut scratch = session.new_worker_scratch().unwrap();
    let mut selected = selected_instructions::SelSlab::default();
    for index in 0..session.function_count() {
        let function = session
            .select_wave_function(index, sources.take(index), &mut scratch, &mut selected)
            .unwrap()
            .function;
        for slot in &function.local_storage_slots {
            text.push_str(&format!(
                "slot size={} align={}\n",
                slot.byte_size, slot.alignment
            ));
        }
        for block in function.blocks.iter() {
            text.push_str(&format!("block {:?} {:?}\n", block.id, block.origin));
            for instruction in &block.instructions {
                text.push_str(&format!("  {}\n", opcode(instruction)));
            }
            text.push_str(&format!(
                "  term {}\n",
                opcode(term_instruction(&block.terminator))
            ));
            for successor in term_successors(&block.terminator) {
                if let Some(case) = &successor.structural_case {
                    text.push_str(&format!(
                        "  case tag={} size={}\n",
                        case.case_tag,
                        case.source
                            .byte_size()
                            .map(|size| size.to_string())
                            .unwrap_or_else(|| "-".to_owned())
                    ));
                }
            }
        }
        for access in &function.memory_accesses {
            text.push_str(&format!(
                "access offset={} count={}\n",
                access.byte_offset, access.byte_count
            ));
        }
    }
    text
}

fn opcode(instruction: &SelectedInstruction) -> String {
    match instruction.kind {
        SelectedInstructionKind::MaterializeI64 { value } => format!("MaterializeI64 {value:?}"),
        other => format!("{other:?}"),
    }
}

fn term_instruction(terminator: &SelectedTerminator) -> &SelectedInstruction {
    match terminator {
        SelectedTerminator::EliminateEmpty { instruction, .. }
        | SelectedTerminator::InvokeNoNormal { instruction, .. }
        | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
        | SelectedTerminator::OperationTrap { instruction, .. }
        | SelectedTerminator::Crash { instruction, .. }
        | SelectedTerminator::PrivilegeExit { instruction, .. }
        | SelectedTerminator::HostedExitProcess { instruction, .. }
        | SelectedTerminator::Jump { instruction, .. }
        | SelectedTerminator::ConditionalBranch { instruction, .. }
        | SelectedTerminator::ConditionalBranchZero { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { instruction, .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { instruction, .. }
        | SelectedTerminator::Return { instruction, .. }
        | SelectedTerminator::TailCall { instruction, .. } => instruction,
    }
}

fn term_successors(terminator: &SelectedTerminator) -> Vec<&SelectedSuccessor> {
    match terminator {
        SelectedTerminator::Jump { successor, .. } => vec![successor],
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchZero {
            when_zero: when_nonzero,
            when_nonzero: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64LessThan {
            when_less: when_nonzero,
            when_not_less: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64LessThan {
            when_less: when_nonzero,
            when_not_less: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less: when_nonzero,
            when_less: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            when_not_less: when_nonzero,
            when_less: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal: when_nonzero,
            when_greater: when_zero,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater: when_nonzero,
            when_less_or_equal: when_zero,
            ..
        } => vec![when_nonzero, when_zero],
        _ => Vec::new(),
    }
}

fn carried_slots(
    geometry: &legalized_operations::structural_inputs::structural_reference_input::ReferenceSourceGeometry,
) -> Vec<TargetCasePointerSlot> {
    geometry
        .pointer_slots
        .iter()
        .map(|slot| TargetCasePointerSlot {
            byte_offset: slot.byte_offset,
            index_start: u32::try_from(slot.indices.start).expect("pointer index"),
            index_end: u32::try_from(slot.indices.end).expect("pointer index"),
            scalar_descriptor: slot.scalar_descriptor,
        })
        .collect()
}

fn carried_region_size(
    plan: &AbstractOperationPlan,
    geometry: &legalized_operations::structural_inputs::structural_reference_input::ReferenceSourceGeometry,
    sum_size: u32,
) -> u32 {
    if geometry.pointer_slots.is_empty() && geometry.region_root == geometry.selected {
        sum_size
    } else {
        let layouts = legalized_operations::native_geometry::NativeGeometry::new(
            &plan.structural_types,
            HOST(),
        )
        .unwrap();
        legalized_operations::structural_inputs::structural_reference_input::shape(
            geometry.region_root,
            &layouts,
        )
        .expect("region size")
        .byte_size
    }
}

fn geometry(
    plan: &AbstractOperationPlan,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> legalized_operations::structural_inputs::structural_reference_input::ReferenceSourceGeometry {
    let layouts =
        legalized_operations::native_geometry::NativeGeometry::new(&plan.structural_types, HOST())
            .unwrap();
    legalized_operations::structural_inputs::structural_reference_input::reference_source_geometry(
        root, path, &layouts,
    )
    .expect("sum geometry")
}

fn sum_layout(
    plan: &AbstractOperationPlan,
    sum: StructuralTypeId,
) -> calling_conventions::ConventionalSumLayout {
    let layouts =
        legalized_operations::native_geometry::NativeGeometry::new(&plan.structural_types, HOST())
            .unwrap();
    layouts.sum_layout(sum).expect("sum layout")
}
