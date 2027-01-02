// Unit tests for target-neutral abstract call inlining.

use super::*;
use crate::test_support;

fn call_site_arguments_compatible(
    callee: &AbstractFunction,
    arguments: &[StructuralArgument],
    result_multiplicity: Option<terminal_psi::StructuralMultiplicity>,
    roots: &DenseIdMap<PlaceId, StructuralScalarStoreDestination>,
    types: &[StructuralTypeDeclaration],
) -> bool {
    let layouts = StructuralLayouts::new(types).unwrap();
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(types);
    compatibility::plan_borrow_copies(callee, arguments, roots, types, &layouts).is_some_and(
        |copies| {
            compatibility::call_site_arguments_compatible(
                callee,
                arguments,
                result_multiplicity,
                roots,
                types,
                &type_index,
                &copies,
            )
        },
    )
}

fn inline_entry_call(
    caller: &mut AbstractFunction,
    callee: &AbstractFunction,
    roots: &mut DenseIdMap<PlaceId, StructuralScalarStoreDestination>,
    types: &[StructuralTypeDeclaration],
    allocator: &mut IdAllocator,
) -> Option<isize> {
    let AbstractOperation::CallStructural {
        structural_arguments,
        ..
    } = &caller.blocks[0].operations[0]
    else {
        panic!("expected a structural call");
    };
    let layouts = StructuralLayouts::new(types).unwrap();
    let site = InlineSite {
        block_index: 0,
        operation_index: 0,
        callee_index: 0,
        local_bytes: 0,
        copies: compatibility::plan_borrow_copies(
            callee,
            structural_arguments,
            roots,
            types,
            &layouts,
        )?,
    };
    inline_call_site(caller, &site, callee, roots, types, allocator)
}

fn element_view_decl(
    names: &mut terminal_psi::TerminalIdentityTableBuilder,
    id: StructuralTypeId,
    element: StructuralTypeId,
    access: Option<StructuralAccess>,
) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id,
        identity: names.intern("view"),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        requires: Vec::new(),
        shape: StructuralTypeShape::ElementView { element, access },
    }
}

fn primitive_decl(
    names: &mut terminal_psi::TerminalIdentityTableBuilder,
    id: StructuralTypeId,
    scalar: semantic_vocabulary::ScalarType,
) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id,
        identity: names.intern("elem"),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        requires: Vec::new(),
        shape: StructuralTypeShape::PrimitiveScalar(scalar),
    }
}

#[test]
fn call_site_view_descriptor_requires_exact_type_and_access_match() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let element_type = test_support::ty(1);
    let shared_view_type = test_support::ty(2);
    let mutable_view_type = test_support::ty(3);
    let canonical_view_type = test_support::ty(4);
    let types = vec![
        primitive_decl(
            &mut names,
            element_type,
            semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
        ),
        element_view_decl(
            &mut names,
            shared_view_type,
            element_type,
            Some(StructuralAccess::SharedBorrow),
        ),
        element_view_decl(
            &mut names,
            mutable_view_type,
            element_type,
            Some(StructuralAccess::MutableBorrow),
        ),
        element_view_decl(&mut names, canonical_view_type, element_type, None),
    ];

    let make_callee = |param_ty: StructuralTypeId, param_access: StructuralAccess| {
        let mut param = test_support::parameter_at(1, param_ty);
        param.access = param_access;
        test_support::function_with_body(
            vec![param],
            vec![test_support::entry(
                1,
                vec![
                    AbstractOperation::StructuralLeafCopy {
                        psi_operation: test_support::op(1),
                        result: test_support::structural_result(
                            test_support::place(2),
                            shared_view_type,
                        ),
                        source: test_support::place(1),
                        path: StructuralCopyPath::Ordinary(Vec::new()),
                        package_storage_type: None,
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        )
    };
    let make_roots = |caller_ty: StructuralTypeId, caller_access: StructuralAccess| {
        let mut param = test_support::parameter_at(10, caller_ty);
        param.access = caller_access;
        let mut roots = DenseIdMap::new();
        roots.insert(
            test_support::place(10),
            StructuralScalarStoreDestination::Parameter(param),
        );
        roots
    };
    let argument = StructuralArgument {
        place: test_support::place(10),
        path: Vec::new().into(),
        access: StructuralAccess::SharedBorrow,
    };

    // Positive: matching descriptor `StructuralTypeId` and access allows inlining.
    let shared_callee = make_callee(shared_view_type, StructuralAccess::SharedBorrow);
    assert!(call_site_arguments_compatible(
        &shared_callee,
        std::slice::from_ref(&argument),
        None,
        &make_roots(shared_view_type, StructuralAccess::SharedBorrow),
        &types,
    ));

    // Positive 2: mutable `ElementView { access: None }` reborrowed as shared view parameter.
    assert!(call_site_arguments_compatible(
        &shared_callee,
        std::slice::from_ref(&argument),
        None,
        &make_roots(canonical_view_type, StructuralAccess::MutableBorrow),
        &types,
    ));

    // Positive 3: `ElementView { access: Some(MutableBorrow) }` reborrowed as shared view parameter.
    assert!(call_site_arguments_compatible(
        &shared_callee,
        std::slice::from_ref(&argument),
        None,
        &make_roots(mutable_view_type, StructuralAccess::MutableBorrow),
        &types,
    ));

    // Positive 4: canonical `ElementView { access: None }` reborrowed from mutable to shared.
    let canonical_callee = make_callee(canonical_view_type, StructuralAccess::SharedBorrow);
    assert!(call_site_arguments_compatible(
        &canonical_callee,
        std::slice::from_ref(&argument),
        None,
        &make_roots(canonical_view_type, StructuralAccess::MutableBorrow),
        &types,
    ));

    // Negative 1: shared view must NEVER be passed to a mutable view parameter.
    let mutable_callee = make_callee(mutable_view_type, StructuralAccess::MutableBorrow);
    let mutable_argument = StructuralArgument {
        place: test_support::place(10),
        path: Vec::new().into(),
        access: StructuralAccess::MutableBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &mutable_callee,
        std::slice::from_ref(&mutable_argument),
        None,
        &make_roots(shared_view_type, StructuralAccess::SharedBorrow),
        &types,
    ));

    // Negative 2: canonical `ElementView { access: None }` with shared caller must not satisfy mutable formal.
    let canonical_mut_callee = make_callee(canonical_view_type, StructuralAccess::MutableBorrow);
    assert!(!call_site_arguments_compatible(
        &canonical_mut_callee,
        std::slice::from_ref(&mutable_argument),
        None,
        &make_roots(canonical_view_type, StructuralAccess::SharedBorrow),
        &types,
    ));

    // Negative 3: view descriptor with a mismatched element type must still be rejected.
    let other_element_type = test_support::ty(5);
    let other_view_type = test_support::ty(6);
    let mut types_with_other = types.clone();
    types_with_other.push(primitive_decl(
        &mut names,
        other_element_type,
        semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap(),
        ),
    ));
    types_with_other.push(element_view_decl(
        &mut names,
        other_view_type,
        other_element_type,
        Some(StructuralAccess::SharedBorrow),
    ));
    assert!(!call_site_arguments_compatible(
        &shared_callee,
        std::slice::from_ref(&argument),
        None,
        &make_roots(other_view_type, StructuralAccess::SharedBorrow),
        &types_with_other,
    ));
}

#[test]
fn call_site_rejects_runtime_index_caller_path_and_canonical_view_scalar_read() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let element_type = test_support::ty(1);
    let canonical_view_type = test_support::ty(2);
    let types = vec![
        primitive_decl(
            &mut names,
            element_type,
            semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
        ),
        element_view_decl(&mut names, canonical_view_type, element_type, None),
    ];

    let mut parameter = test_support::parameter_at(1, element_type);
    parameter.access = StructuralAccess::SharedBorrow;
    let callee = test_support::function_with_body(
        vec![parameter],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::PrimitiveScalarRead {
                    storage_scalar: semantic_vocabulary::ScalarType::Integer(
                        test_support::u32_type(),
                    ),
                    psi_operation: test_support::op(1),
                    result: AbstractResult {
                        value: test_support::val(1),
                        scalar_type: semantic_vocabulary::ScalarType::Integer(
                            test_support::u32_type(),
                        ),
                    },
                    source: test_support::place(1),
                    path: Vec::new(),
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );

    let mut caller_parameter = test_support::parameter_at(10, canonical_view_type);
    caller_parameter.access = StructuralAccess::SharedBorrow;
    let mut roots = DenseIdMap::new();
    roots.insert(
        test_support::place(10),
        StructuralScalarStoreDestination::Parameter(caller_parameter),
    );

    // Negative 1: `RuntimeIndex` in caller argument path owns a caller obligation.
    let runtime_argument = StructuralArgument {
        place: test_support::place(10),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(9),
            obligation: semantic_vocabulary::ObligationId::new(3).unwrap(),
        }]
        .into(),
        access: StructuralAccess::SharedBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &callee,
        &[runtime_argument],
        None,
        &roots,
        &types,
    ));

    // Negative 2: `FixedIndex` crossing canonical `ElementView { access: None }`.
    let fixed_argument = StructuralArgument {
        place: test_support::place(10),
        path: vec![StructuralPathSegment::FixedIndex(0)].into(),
        access: StructuralAccess::SharedBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &callee,
        &[fixed_argument],
        None,
        &roots,
        &types,
    ));
}

#[test]
fn large_callers_only_extend_the_leaf_budget_for_storage_free_reads() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let scalar_type = ScalarType::Integer(test_support::u64_type());
    let word = test_support::ty(1);
    let view = test_support::ty(2);
    let types = [
        primitive_decl(&mut names, word, scalar_type),
        element_view_decl(&mut names, view, word, Some(StructuralAccess::SharedBorrow)),
    ];
    let layouts = StructuralLayouts::new(&types).unwrap();
    let mut parameter = test_support::parameter_at(1, view);
    parameter.access = StructuralAccess::SharedBorrow;
    let mut operations = (1..=17)
        .map(|index| AbstractOperation::ElementViewLength {
            psi_operation: test_support::op(index),
            result: AbstractResult {
                value: test_support::val(index),
                scalar_type,
            },
            source: StructuralArgument {
                place: parameter.place,
                path: Vec::new().into(),
                access: StructuralAccess::SharedBorrow,
            },
        })
        .collect::<Vec<_>>();
    let result = test_support::val(18);
    operations.push(AbstractOperation::Return {
        psi_edge: test_support::edge(1),
        result,
        value: test_support::val(17),
        scalar_type,
        cleanup_actions: Vec::new(),
    });
    let mut callee =
        test_support::function_with_body(vec![parameter], vec![test_support::entry(1, operations)]);
    callee.result = AbstractFunctionResult::Scalar(AbstractResult {
        value: result,
        scalar_type,
    });
    callee.place_facts = compute_function_place_facts(&callee, &types);
    let accepts = |callee: &AbstractFunction, caller_ops| {
        CalleeInlineFacts::default().within_budget(
            callee,
            &layouts,
            2,
            InlineMode::FullAcyclic,
            caller_ops,
            0,
        )
    };
    assert!(accepts(&callee, CALLER_MAX_OPS));
    assert!(!accepts(&callee, SMALL_LEAF_CALLER_MAX_OPS));
    callee.blocks[0].operations[0] = AbstractOperation::EstablishZeroedStructural {
        psi_operation: test_support::op(1),
        result: test_support::structural_result(test_support::place(2), word),
    };
    callee.place_facts = compute_function_place_facts(&callee, &types);
    assert!(!accepts(&callee, CALLER_MAX_OPS));
}

#[test]
fn inline_budget_counts_padded_record_array_locals_but_excludes_parameters() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let record = test_support::ty(1);
    let array = test_support::ty(2);
    let scalar = ScalarType::Integer(test_support::u32_type());
    let mut row = primitive_decl(&mut names, record, scalar);
    row.shape = StructuralTypeShape::Record {
        fields: vec![
            test_support::scalar_field(1, names.intern("offset"), test_support::u64_type()),
            test_support::scalar_field(2, names.intern("length"), test_support::u32_type()),
        ],
        storage: terminal_psi::StructuralRecordStorage::Packed,
    };
    // Tail padding makes each row 16 bytes. Exercise both the 4 KiB frame
    // ceiling and the smaller repeated-site limit with real place facts.
    for (count, single, repeated) in [
        (2, true, true),
        (32, true, true),
        (33, true, false),
        (256, true, false),
        (257, false, false),
        (65_536, false, false),
        (u64::MAX, false, false),
    ] {
        let mut buffer = primitive_decl(&mut names, array, scalar);
        buffer.shape = StructuralTypeShape::FixedArray {
            element: record,
            length: terminal_psi::ArrayExtent::Literal(count),
        };
        let byte = test_support::ty(3);
        let byte_scalar =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap();
        let types = [
            row.clone(),
            buffer,
            primitive_decl(&mut names, byte, ScalarType::Integer(byte_scalar)),
        ];
        let layouts = StructuralLayouts::new(&types).unwrap();
        let mut callee = test_support::function_with_body(
            vec![test_support::parameter_at(1, array)],
            vec![test_support::entry(
                1,
                vec![
                    AbstractOperation::EstablishStructuralLocal {
                        psi_operation: test_support::op(1),
                        result: test_support::structural_result(test_support::place(2), array),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        );
        callee.place_facts = compute_function_place_facts(&callee, &types);
        let mut facts = CalleeInlineFacts::default();
        assert_eq!(
            facts.local_frame_bytes(&callee, &layouts),
            count.saturating_mul(16)
        );
        for (sites, eligible) in [(1, single), (2, repeated)] {
            assert_eq!(
                facts.within_budget(&callee, &layouts, sites, InlineMode::FullAcyclic, 4, 0),
                eligible,
                "rows={count}, sites={sites}"
            );
        }
        if count == 256 {
            // A further one-byte temporary crosses the exact frame limit,
            // even when the array alone fits the local storage budget.
            let operations = &mut callee.blocks[0].operations;
            let terminator = operations.pop().unwrap();
            operations.push(AbstractOperation::EstablishPrimitiveLocal {
                psi_operation: test_support::op(2),
                result: test_support::structural_result(test_support::place(3), byte),
                value: AbstractResult {
                    value: test_support::val(1),
                    scalar_type: ScalarType::Integer(byte_scalar),
                },
                range_obligation: None,
            });
            operations.push(terminator);
            callee.place_facts = compute_function_place_facts(&callee, &types);
            assert_eq!(callee_local_frame_bytes(&callee, &layouts), 4097);
            assert!(!CalleeInlineFacts::default().within_budget(
                &callee,
                &layouts,
                1,
                InlineMode::FullAcyclic,
                4,
                0,
            ));
            continue;
        }
        callee.blocks[0].operations.remove(0);
        callee.place_facts = compute_function_place_facts(&callee, &types);
        assert_eq!(callee_local_frame_bytes(&callee, &layouts), 0);
    }
}

#[test]
fn call_site_rejects_linear_local_substituted_into_mutable_block_parameter_binding() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let u32_ty = test_support::ty(1);
    let record_type = test_support::ty(2);
    let types = vec![
        primitive_decl(
            &mut names,
            u32_ty,
            semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
        ),
        StructuralTypeDeclaration {
            id: record_type,
            declaration_identity: Default::default(),
            identity: names.intern("Buffer"),
            shape: StructuralTypeShape::FixedArray {
                element: u32_ty,
                length: terminal_psi::ArrayExtent::Literal(4),
            },
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];

    let mut parameter = test_support::parameter_at(1, record_type);
    parameter.access = StructuralAccess::MutableBorrow;
    let mut loop_parameter = test_support::parameter_at(2, record_type);
    loop_parameter.access = StructuralAccess::MutableBorrow;
    let callee = test_support::function_with_body(
        vec![parameter],
        vec![
            test_support::entry(
                1,
                vec![AbstractOperation::Jump {
                    psi_edge: test_support::edge(1),
                    target: test_support::block_id(2),
                    bindings: Vec::new(),
                    structural_bindings: vec![AbstractStructuralBinding {
                        parameter: loop_parameter.place,
                        argument: StructuralArgument {
                            place: test_support::place(1),
                            path: Vec::new().into(),
                            access: StructuralAccess::MutableBorrow,
                        },
                    }],
                    cleanup_actions: Vec::new(),
                }],
            ),
            AbstractBlock {
                block: test_support::block_id(2),
                structural_parameters: vec![loop_parameter],
                parameters: Vec::new(),
                operations: vec![AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(2),
                    cleanup_actions: Vec::new(),
                }],
            },
        ],
    );

    let argument = StructuralArgument {
        place: test_support::place(50),
        path: Vec::new().into(),
        access: StructuralAccess::MutableBorrow,
    };
    let make_roots = |multiplicity: terminal_psi::StructuralMultiplicity| {
        let mut roots = DenseIdMap::new();
        roots.insert(
            argument.place,
            StructuralScalarStoreDestination::OwnedResult {
                producer: test_support::op(55),
                result: StructuralOperationResult {
                    place: argument.place,
                    structural_type: record_type,
                    multiplicity,
                    claims: Vec::new().into(),
                    qualifications: Vec::new().into(),
                    qualification_establishments: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                },
            },
        );
        roots
    };

    assert!(!call_site_arguments_compatible(
        &callee,
        std::slice::from_ref(&argument),
        None,
        &make_roots(terminal_psi::StructuralMultiplicity::Linear),
        &types,
    ));
    assert!(call_site_arguments_compatible(
        &callee,
        std::slice::from_ref(&argument),
        None,
        &make_roots(terminal_psi::StructuralMultiplicity::Unrestricted),
        &types,
    ));
}

#[test]
fn indexed_shared_borrow_packed_leaf_materializes_copy_and_fails_closed() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let f32_ty = test_support::ty(1);
    let f32x4_arr_ty = test_support::ty(2);
    let lanes_type = test_support::ty(3);
    let table_type = test_support::ty(4);
    let large_array_type = test_support::ty(5);
    let large_table_type = test_support::ty(6);
    let atomic_type = test_support::ty(7);
    let atomic_table_type = test_support::ty(8);

    let values_identity = names.intern("values");
    let make_plain_decl =
        |id: StructuralTypeId,
         identity: terminal_psi::TerminalIdentityIndex,
         shape: StructuralTypeShape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id,
            identity,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape,
        };

    let types = vec![
        primitive_decl(
            &mut names,
            f32_ty,
            semantic_vocabulary::ScalarType::IeeeFloat(
                semantic_vocabulary::IeeeFloatFormat::Binary32,
            ),
        ),
        make_plain_decl(
            f32x4_arr_ty,
            names.intern("f32x4_arr"),
            StructuralTypeShape::FixedArray {
                element: f32_ty,
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        ),
        make_plain_decl(
            lanes_type,
            names.intern("LanesF32x4"),
            StructuralTypeShape::Record {
                fields: vec![terminal_psi::StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    identity: values_identity,
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(f32x4_arr_ty),
                    storage: None,
                }],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        ),
        make_plain_decl(
            table_type,
            names.intern("LanesTable"),
            StructuralTypeShape::FixedArray {
                element: lanes_type,
                length: terminal_psi::ArrayExtent::Literal(16),
            },
        ),
        make_plain_decl(
            large_array_type,
            names.intern("LargeF32x20"),
            StructuralTypeShape::FixedArray {
                element: f32_ty,
                length: terminal_psi::ArrayExtent::Literal(20),
            },
        ),
        make_plain_decl(
            large_table_type,
            names.intern("LargeTable"),
            StructuralTypeShape::FixedArray {
                element: large_array_type,
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        ),
        make_plain_decl(
            atomic_type,
            names.intern("AtomicU32"),
            StructuralTypeShape::AtomicCell(
                semantic_vocabulary::AtomicCellType::from_scalar(
                    semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
                )
                .unwrap(),
            ),
        ),
        make_plain_decl(
            atomic_table_type,
            names.intern("AtomicTable"),
            StructuralTypeShape::FixedArray {
                element: atomic_type,
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        ),
    ];

    let mut left_parameter = test_support::parameter_at(1, lanes_type);
    left_parameter.access = StructuralAccess::SharedBorrow;
    let mut right_parameter = test_support::parameter_at(2, lanes_type);
    right_parameter.access = StructuralAccess::SharedBorrow;
    let callee = test_support::function_with_body(
        vec![left_parameter, right_parameter],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::PackedFloatBinary {
                    psi_operation: test_support::op(1),
                    result: test_support::structural_result(test_support::place(3), f32x4_arr_ty),
                    operation: semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4,
                    left: StructuralArgument {
                        place: test_support::place(1),
                        path: vec![StructuralPathSegment::Field(values_identity)].into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    right: StructuralArgument {
                        place: test_support::place(2),
                        path: vec![StructuralPathSegment::Field(values_identity)].into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                },
                AbstractOperation::ReturnStructural {
                    psi_edge: test_support::edge(1),
                    source: test_support::place(3),
                    returned_claims: Vec::new(),
                    trivial_affine_locals: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );

    let mut caller_table = test_support::parameter_at(10, table_type);
    caller_table.access = StructuralAccess::SharedBorrow;
    let mut roots = DenseIdMap::new();
    roots.insert(
        test_support::place(10),
        StructuralScalarStoreDestination::Parameter(caller_table.clone()),
    );

    let obligation_alpha = semantic_vocabulary::ObligationId::new(11).unwrap();
    let obligation_beta = semantic_vocabulary::ObligationId::new(12).unwrap();
    let indexed_arg_alpha = StructuralArgument {
        place: test_support::place(10),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(10),
            obligation: obligation_alpha,
        }]
        .into(),
        access: StructuralAccess::SharedBorrow,
    };
    let indexed_arg_beta = StructuralArgument {
        place: test_support::place(10),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(11),
            obligation: obligation_beta,
        }]
        .into(),
        access: StructuralAccess::SharedBorrow,
    };

    // Positive 1: indexed shared borrows of plain 16-byte SIMD aggregates are compatible.
    assert!(call_site_arguments_compatible(
        &callee,
        &[indexed_arg_alpha.clone(), indexed_arg_beta.clone()],
        Some(terminal_psi::StructuralMultiplicity::Unrestricted),
        &roots,
        &types,
    ));

    // Positive 2: `inline_call_site` materializes one `StructuralLeafCopy` per distinct
    // indexed argument, records fresh `InlinedObligationOrigin` entries, and leaves
    // `PackedFloatBinary` with runtime-index-free operands.
    let mut caller = test_support::function_with_body(
        vec![caller_table.clone()],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: test_support::op(50),
                    callee: AbstractCallTarget::Machine(callee.machine),
                    arguments: Vec::new(),
                    structural_arguments: vec![indexed_arg_alpha.clone(), indexed_arg_beta.clone()],
                    claim_transfers: Vec::new(),
                    opening: None,
                    suspension_crossing: None,
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                    result: AbstractStructuralCallResult::Structural {
                        result: test_support::structural_result(
                            test_support::place(20),
                            f32x4_arr_ty,
                        ),
                        selected_evidence: Vec::new(),
                    },
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(50),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let mut alloc = IdAllocator::from_function(&caller);
    let mut inline_roots = roots.clone();
    let delta = inline_entry_call(&mut caller, &callee, &mut inline_roots, &types, &mut alloc);
    assert!(delta.is_some());
    let leaf_copies: Vec<&AbstractOperation> = caller.blocks[0]
        .operations
        .iter()
        .filter(|op| matches!(op, AbstractOperation::StructuralLeafCopy { .. }))
        .collect();
    assert_eq!(leaf_copies.len(), 2);
    assert_eq!(caller.inlined_origins.obligations().len(), 2);
    let packed_ops: Vec<&AbstractOperation> = caller.blocks[0]
        .operations
        .iter()
        .filter(|op| matches!(op, AbstractOperation::PackedFloatBinary { .. }))
        .collect();
    assert_eq!(packed_ops.len(), 1);
    if let AbstractOperation::PackedFloatBinary { left, right, .. } = packed_ops[0] {
        assert!(
            !left
                .path
                .iter()
                .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
        );
        assert!(
            !right
                .path
                .iter()
                .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
        );
    }

    // Positive 3: passing the same indexed argument twice deduplicates to one `StructuralLeafCopy`.
    let mut caller_dup = test_support::function_with_body(
        vec![caller_table],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: test_support::op(51),
                    callee: AbstractCallTarget::Machine(callee.machine),
                    arguments: Vec::new(),
                    structural_arguments: vec![
                        indexed_arg_alpha.clone(),
                        indexed_arg_alpha.clone(),
                    ],
                    claim_transfers: Vec::new(),
                    opening: None,
                    suspension_crossing: None,
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                    result: AbstractStructuralCallResult::Structural {
                        result: test_support::structural_result(
                            test_support::place(20),
                            f32x4_arr_ty,
                        ),
                        selected_evidence: Vec::new(),
                    },
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(51),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let mut alloc_dup = IdAllocator::from_function(&caller_dup);
    let mut inline_roots_dup = roots.clone();
    assert!(
        inline_entry_call(
            &mut caller_dup,
            &callee,
            &mut inline_roots_dup,
            &types,
            &mut alloc_dup,
        )
        .is_some()
    );
    let dup_leaf_copies = caller_dup.blocks[0]
        .operations
        .iter()
        .filter(|op| matches!(op, AbstractOperation::StructuralLeafCopy { .. }))
        .count();
    assert_eq!(dup_leaf_copies, 1);

    // Negative 1 (fail-closed): callee observing storage identity must not materialize a copy.
    let mut address_callee = callee.clone();
    address_callee.blocks[0].operations.insert(
        0,
        AbstractOperation::ObserveStorageLocation {
            query: terminal_psi::StorageLocationQuery::Address,
            psi_operation: test_support::op(9),
            result: AbstractResult {
                value: test_support::val(9),
                scalar_type: semantic_vocabulary::ScalarType::Integer(test_support::u64_type()),
            },
            source: test_support::place(1),
            path: Vec::new(),
        },
    );
    assert!(!call_site_arguments_compatible(
        &address_callee,
        &[indexed_arg_alpha.clone(), indexed_arg_beta.clone()],
        Some(terminal_psi::StructuralMultiplicity::Unrestricted),
        &roots,
        &types,
    ));

    // An 80-byte indexed borrow fits the copy budget. Its ordinary
    // unprojected counterpart never needs a temporary.
    let mut large_parameter = test_support::parameter_at(1, large_array_type);
    large_parameter.access = StructuralAccess::SharedBorrow;
    let mut large_callee = test_support::function_with_body(
        vec![large_parameter],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::MoveStructuralValue {
                    psi_operation: test_support::op(1),
                    result: test_support::structural_result(
                        test_support::place(2),
                        large_array_type,
                    ),
                    source: StructuralArgument {
                        place: test_support::place(1),
                        path: Vec::new().into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    package_storage_type: None,
                    reclassify_storage: false,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let mut large_caller = test_support::parameter_at(30, large_table_type);
    large_caller.access = StructuralAccess::SharedBorrow;
    let mut large_roots = DenseIdMap::new();
    large_roots.insert(
        test_support::place(30),
        StructuralScalarStoreDestination::Parameter(large_caller),
    );
    let large_argument = StructuralArgument {
        place: test_support::place(30),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(10),
            obligation: obligation_alpha,
        }]
        .into(),
        access: StructuralAccess::SharedBorrow,
    };
    large_callee.place_facts = compute_function_place_facts(&large_callee, &types);
    assert!(call_site_arguments_compatible(
        &large_callee,
        std::slice::from_ref(&large_argument),
        None,
        &large_roots,
        &types,
    ));
    let layouts = StructuralLayouts::new(&types).unwrap();
    let copies = compatibility::plan_borrow_copies(
        &large_callee,
        std::slice::from_ref(&large_argument),
        &large_roots,
        &types,
        &layouts,
    )
    .unwrap();
    assert_eq!((copies.count(), copies.bytes), (1, 80));
    let fits = |previous_bytes| {
        let mut facts = CalleeInlineFacts::default();
        if copies
            .charge(&mut facts, &large_callee, &layouts, previous_bytes)
            .is_none()
        {
            return false;
        }
        facts.within_budget(
            &large_callee,
            &layouts,
            2,
            InlineMode::FullAcyclic,
            4,
            previous_bytes,
        )
    };
    // 80 bytes for the move result plus 80 for the projected source.
    assert!(fits(MAX_CALLER_LOCAL_BYTES - 160));
    assert!(!fits(MAX_CALLER_LOCAL_BYTES - 159));
    assert!(!fits(u64::MAX));

    // At offset 8020 the copy and move end at 8180. The next local
    // requires eight-byte alignment, so the final word crosses 8192.
    let mut mixed_types = types.clone();
    let wide = test_support::ty(9);
    let wide_scalar = ScalarType::Integer(test_support::u64_type());
    mixed_types.push(primitive_decl(&mut names, wide, wide_scalar));
    let mut mixed = large_callee.clone();
    let operations = &mut mixed.blocks[0].operations;
    let terminator = operations.pop().unwrap();
    for (index, type_id, scalar_type) in [
        (3, wide, wide_scalar),
        (
            4,
            f32_ty,
            ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32),
        ),
    ] {
        operations.push(AbstractOperation::EstablishPrimitiveLocal {
            psi_operation: test_support::op(index),
            result: test_support::structural_result(test_support::place(index), type_id),
            value: AbstractResult {
                value: test_support::val(index),
                scalar_type,
            },
            range_obligation: None,
        });
    }
    operations.push(terminator);
    mixed.place_facts = compute_function_place_facts(&mixed, &mixed_types);
    let mixed_layouts = StructuralLayouts::new(&mixed_types).unwrap();
    for (offset, expected) in [(8016, true), (8020, false)] {
        let mut facts = CalleeInlineFacts::default();
        copies
            .charge(&mut facts, &mixed, &mixed_layouts, offset)
            .unwrap();
        assert_eq!(
            facts.within_budget(
                &mixed,
                &mixed_layouts,
                2,
                InlineMode::FullAcyclic,
                4,
                offset
            ),
            expected,
        );
    }
    let mut direct_roots = DenseIdMap::new();
    direct_roots.insert(
        test_support::place(31),
        StructuralScalarStoreDestination::Parameter(test_support::parameter_at(
            31,
            large_array_type,
        )),
    );
    let direct = StructuralArgument {
        place: test_support::place(31),
        path: Vec::new().into(),
        access: StructuralAccess::SharedBorrow,
    };
    let direct_copies = compatibility::plan_borrow_copies(
        &large_callee,
        &[direct],
        &direct_roots,
        &types,
        &layouts,
    )
    .unwrap();
    assert_eq!((direct_copies.count(), direct_copies.bytes), (0, 0));

    // 33 padded rows occupy 528 bytes even though their fields add up
    // to only 396 bytes and vector classification reports no size.
    let mut oversized = types.clone();
    let row_type = test_support::ty(9);
    oversized.push(make_plain_decl(
        row_type,
        names.intern("Row"),
        StructuralTypeShape::Record {
            fields: vec![
                test_support::scalar_field(1, names.intern("offset"), test_support::u64_type()),
                test_support::scalar_field(2, names.intern("length"), test_support::u32_type()),
            ],
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    ));
    oversized[4].shape = StructuralTypeShape::FixedArray {
        element: row_type,
        length: terminal_psi::ArrayExtent::Literal(33),
    };
    large_callee.place_facts = compute_function_place_facts(&large_callee, &oversized);
    let padded_layouts = StructuralLayouts::new(&oversized).unwrap();
    let padded = compatibility::plan_borrow_copies(
        &large_callee,
        &[large_argument],
        &large_roots,
        &oversized,
        &padded_layouts,
    )
    .unwrap();
    assert_eq!((padded.count(), padded.bytes), (1, 528));
    let mut facts = CalleeInlineFacts::default();
    padded
        .charge(&mut facts, &large_callee, &padded_layouts, 0)
        .unwrap();
    assert_eq!(facts.local_bytes, Some(1056));
    for (sites, expected) in [(1, true), (2, false)] {
        assert_eq!(
            facts.within_budget(
                &large_callee,
                &padded_layouts,
                sites,
                InlineMode::FullAcyclic,
                4,
                0
            ),
            expected,
        );
    }

    // Negative 3 (fail-closed): write-only caller root must not materialize a read copy.
    let mut write_only_table = test_support::parameter_at(10, table_type);
    write_only_table.access = StructuralAccess::WriteOnlyBorrow;
    let mut write_only_roots = DenseIdMap::new();
    write_only_roots.insert(
        test_support::place(10),
        StructuralScalarStoreDestination::Parameter(write_only_table),
    );
    assert!(!call_site_arguments_compatible(
        &callee,
        &[indexed_arg_alpha, indexed_arg_beta],
        Some(terminal_psi::StructuralMultiplicity::Unrestricted),
        &write_only_roots,
        &types,
    ));

    // Negative 4 (fail-closed): non-plain atomic cell types must never be copied.
    let mut atomic_parameter = test_support::parameter_at(1, atomic_type);
    atomic_parameter.access = StructuralAccess::SharedBorrow;
    let atomic_callee = test_support::function_with_body(
        vec![atomic_parameter],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::MoveStructuralValue {
                    psi_operation: test_support::op(1),
                    result: test_support::structural_result(test_support::place(2), atomic_type),
                    source: StructuralArgument {
                        place: test_support::place(1),
                        path: Vec::new().into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    package_storage_type: None,
                    reclassify_storage: false,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let mut atomic_caller = test_support::parameter_at(40, atomic_table_type);
    atomic_caller.access = StructuralAccess::SharedBorrow;
    let mut atomic_roots = DenseIdMap::new();
    atomic_roots.insert(
        test_support::place(40),
        StructuralScalarStoreDestination::Parameter(atomic_caller),
    );
    let atomic_argument = StructuralArgument {
        place: test_support::place(40),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(10),
            obligation: obligation_alpha,
        }]
        .into(),
        access: StructuralAccess::SharedBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &atomic_callee,
        &[atomic_argument],
        None,
        &atomic_roots,
        &types,
    ));
}

#[test]
fn counted_slice_inlining_preserves_address_count_access_and_origin() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let element = test_support::ty(1);
    let view = test_support::ty(2);
    let reference = test_support::ty(3);
    let address = ScalarType::Integer(semantic_vocabulary::IntegerType::address(64).unwrap());
    let count = ScalarType::Integer(test_support::u64_type());
    for access in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
    ] {
        let types = [
            primitive_decl(
                &mut names,
                element,
                ScalarType::Integer(test_support::u32_type()),
            ),
            element_view_decl(&mut names, view, element, Some(access)),
            test_support::reference_type(3, names.intern("reference"), element),
        ];
        let source = test_support::place(2);
        let make_wrapper = |result_type, element_count| {
            let mut wrapper = test_support::function_with_body(
                Vec::new(),
                vec![test_support::entry(
                    1,
                    vec![
                        AbstractOperation::BorrowAt {
                            psi_operation: test_support::op(1),
                            result: test_support::structural_result(source, result_type),
                            address: test_support::val(1),
                            element_count,
                        },
                        AbstractOperation::ReturnStructural {
                            psi_edge: test_support::edge(1),
                            source,
                            returned_claims: Vec::new(),
                            trivial_affine_locals: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                )],
            );
            wrapper.parameters = std::sync::Arc::from([
                AbstractParameter {
                    value: test_support::val(1),
                    scalar_type: address,
                },
                AbstractParameter {
                    value: test_support::val(2),
                    scalar_type: count,
                },
            ]);
            wrapper.result =
                AbstractFunctionResult::Structural(terminal_psi::StructuralResultDeclaration {
                    place: test_support::place(3),
                    structural_type: result_type,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    reference_sources: Vec::new().into(),
                });
            wrapper
        };
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let eligible = |callee: &AbstractFunction| {
            compatibility::callee_is_sound_to_inline(callee, None, &DenseIdMap::new(), &type_index)
        };
        let length = Some(test_support::val(2));
        assert!(!eligible(&make_wrapper(reference, None)));
        assert!(!eligible(&make_wrapper(reference, length)));
        assert!(!eligible(&make_wrapper(view, None)));
        assert!(!eligible(&make_wrapper(test_support::ty(4), length)));

        let wrapper = make_wrapper(view, length);
        assert!(eligible(&wrapper));
        let destination = test_support::structural_result(test_support::place(20), view);
        let mut caller = test_support::function_with_body(
            Vec::new(),
            vec![test_support::entry(
                1,
                vec![
                    AbstractOperation::CallStructural {
                        psi_operation: test_support::op(50),
                        callee: AbstractCallTarget::Machine(wrapper.machine),
                        arguments: vec![test_support::val(12), test_support::val(11)],
                        structural_arguments: Vec::new(),
                        claim_transfers: Vec::new(),
                        opening: None,
                        suspension_crossing: None,
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                        result: AbstractStructuralCallResult::Structural {
                            result: destination.clone(),
                            selected_evidence: Vec::new(),
                        },
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(50),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        );
        caller.machine = MachineId::new(2).unwrap();
        caller.parameters = std::sync::Arc::from([
            AbstractParameter {
                value: test_support::val(11),
                scalar_type: count,
            },
            AbstractParameter {
                value: test_support::val(12),
                scalar_type: address,
            },
        ]);
        assert!(
            !eligible(&caller),
            "the nested borrowed call still needs its origins"
        );
        let mut allocator = IdAllocator::from_function(&caller);
        let mut roots = DenseIdMap::new();
        assert!(call_site_arguments_compatible(
            &wrapper,
            &[],
            Some(destination.multiplicity),
            &roots,
            &types
        ));
        assert!(
            inline_entry_call(&mut caller, &wrapper, &mut roots, &types, &mut allocator).is_some()
        );
        let [
            AbstractOperation::BorrowAt {
                psi_operation,
                result,
                address,
                element_count,
            },
            AbstractOperation::ReturnUnit { .. },
        ] = caller.blocks[0].operations.as_slice()
        else {
            panic!("expected the counted borrow to replace the call");
        };
        assert!(eligible(&caller));
        assert_eq!(result, &destination);
        assert_eq!(*address, test_support::val(12));
        assert_eq!(*element_count, Some(test_support::val(11)));
        assert_eq!(
            caller
                .inlined_origins
                .resolve_operation(caller.machine, *psi_operation),
            (wrapper.machine, test_support::op(1))
        );
    }
}

#[test]
fn only_sealed_resident_slice_projections_with_matching_custody_can_inline() {
    use StructuralAccess::{MutableBorrow, SharedBorrow};
    use terminal_psi::CheckedBoundaryExecution::{CoreResident, Provider};

    assert_eq!(compatibility::resident_slice_access(Provider), None);
    assert_eq!(
        compatibility::resident_slice_access(CoreResident(CoreResidentOperation::BorrowShared)),
        None
    );
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let element = test_support::ty(1);
    let view = test_support::ty(2);
    let boundary = BoundaryMachineId::new(1).unwrap();
    for (operation, access, other_access) in [
        (
            CoreResidentOperation::BorrowSlice,
            SharedBorrow,
            MutableBorrow,
        ),
        (
            CoreResidentOperation::BorrowSliceMut,
            MutableBorrow,
            SharedBorrow,
        ),
    ] {
        let types = [
            primitive_decl(
                &mut names,
                element,
                ScalarType::Integer(test_support::u64_type()),
            ),
            element_view_decl(&mut names, view, element, Some(access)),
        ];
        let mut projections = DenseIdMap::new();
        let projection = compatibility::resident_slice_access(CoreResident(operation)).unwrap();
        assert_eq!(projection, access);
        projections.insert(boundary, projection);
        let mut parameter = test_support::parameter_at(1, element);
        parameter.access = access;
        let source = test_support::place(2);
        let wrapper = test_support::function_with_body(
            vec![parameter],
            vec![test_support::entry(
                1,
                vec![
                    AbstractOperation::BoundaryCall {
                        psi_operation: test_support::op(1),
                        boundary,
                        arguments: [1, 2, 1, 3, 2].map(test_support::val).to_vec(),
                        structural_arguments: vec![StructuralArgument {
                            place: test_support::place(1),
                            path: Vec::new().into(),
                            access,
                        }],
                        result: AbstractBoundaryResult::Structural(
                            test_support::structural_result(source, view),
                        ),
                        suspension_crossing: None,
                        completion_claim_sources: Vec::new(),
                        completion_receipts: Vec::new(),
                    },
                    AbstractOperation::ReturnStructural {
                        psi_edge: test_support::edge(1),
                        source,
                        returned_claims: Vec::new(),
                        trivial_affine_locals: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        assert!(compatibility::callee_is_sound_to_inline(
            &wrapper,
            None,
            &projections,
            &type_index
        ));
        assert!(!compatibility::callee_is_sound_to_inline(
            &wrapper,
            None,
            &DenseIdMap::new(),
            &type_index
        ));
        projections.insert(boundary, other_access);
        assert!(!compatibility::callee_is_sound_to_inline(
            &wrapper,
            None,
            &projections,
            &type_index
        ));
    }
}

#[test]
fn call_site_reference_establishment_requires_unprojected_matching_root_type() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let u8_ty = test_support::ty(1);
    let record_type = test_support::ty(2);
    let record_reference_type = test_support::ty(3);
    let bytes_type = test_support::ty(4);
    let bytes_reference_type = test_support::ty(5);
    let types = vec![
        primitive_decl(
            &mut names,
            u8_ty,
            semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    8,
                )
                .unwrap(),
            ),
        ),
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: record_type,
            identity: names.intern("record"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::Record {
                fields: vec![terminal_psi::StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    identity: names.intern("byte"),
                    field_type: terminal_psi::StructuralFieldType::Structural(u8_ty),
                    storage: None,
                    relevance: terminal_psi::BindingRelevance::Relevant,
                }],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: record_reference_type,
            identity: names.intern("ref_record"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::Reference {
                access: StructuralAccess::SharedBorrow,
                referent: record_type,
            },
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: bytes_type,
            identity: names.intern("bytes"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::FixedArray {
                element: u8_ty,
                length: terminal_psi::ArrayExtent::Literal(1),
            },
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: bytes_reference_type,
            identity: names.intern("ref_bytes"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::Reference {
                access: StructuralAccess::SharedBorrow,
                referent: bytes_type,
            },
        },
    ];

    let mut parameter = test_support::parameter_at(1, record_type);
    parameter.access = StructuralAccess::SharedBorrow;
    let source = StructuralArgument {
        place: test_support::place(1),
        path: Vec::new().into(),
        access: StructuralAccess::SharedBorrow,
    };
    let make_callee = |op: AbstractOperation| {
        test_support::function_with_body(
            vec![parameter.clone()],
            vec![test_support::entry(
                1,
                vec![
                    op,
                    AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        )
    };
    let establish_ref_callee = make_callee(AbstractOperation::EstablishReference {
        psi_operation: test_support::op(1),
        result: test_support::structural_result(test_support::place(2), bytes_reference_type),
        source: source.clone(),
        storage: Some(terminal_psi::ReferenceStorageView {
            byte_offset: test_support::val(1),
            stored_scalar: None,
            window_end: None,
        }),
    });
    let plain_ref_callee = make_callee(AbstractOperation::EstablishReference {
        psi_operation: test_support::op(1),
        result: test_support::structural_result(test_support::place(2), record_reference_type),
        source: source.clone(),
        storage: None,
    });
    let upgrade_callee = make_callee(AbstractOperation::UpgradeMutability {
        psi_operation: test_support::op(1),
        result: test_support::structural_result(test_support::place(2), record_reference_type),
        source,
    });

    let mut direct_caller = test_support::parameter_at(10, record_type);
    direct_caller.access = StructuralAccess::SharedBorrow;
    let mut ref_caller = test_support::parameter_at(11, record_reference_type);
    ref_caller.access = StructuralAccess::Owned;
    let mut roots = DenseIdMap::new();
    roots.insert(
        test_support::place(10),
        StructuralScalarStoreDestination::Parameter(direct_caller),
    );
    roots.insert(
        test_support::place(11),
        StructuralScalarStoreDestination::Parameter(ref_caller),
    );

    let direct_argument = StructuralArgument {
        place: test_support::place(10),
        path: Vec::new().into(),
        access: StructuralAccess::SharedBorrow,
    };
    let projected_referent_argument = StructuralArgument {
        place: test_support::place(11),
        path: vec![StructuralPathSegment::Referent].into(),
        access: StructuralAccess::SharedBorrow,
    };
    let mismatched_root_argument = StructuralArgument {
        place: test_support::place(11),
        path: Vec::new().into(),
        access: StructuralAccess::SharedBorrow,
    };

    for callee in [&establish_ref_callee, &plain_ref_callee, &upgrade_callee] {
        assert!(call_site_arguments_compatible(
            callee,
            std::slice::from_ref(&direct_argument),
            None,
            &roots,
            &types,
        ));
        assert!(!call_site_arguments_compatible(
            callee,
            std::slice::from_ref(&projected_referent_argument),
            None,
            &roots,
            &types,
        ));
        assert!(!call_site_arguments_compatible(
            callee,
            std::slice::from_ref(&mismatched_root_argument),
            None,
            &roots,
            &types,
        ));
    }
}

#[test]
fn feature_probe_branch_blocks_guard_only_dedicated_probe_arms() {
    let probe_value = ValueId::new(10).unwrap();
    let entry_block = AbstractBlock {
        block: test_support::block_id(1),
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations: vec![
            AbstractOperation::RegisterAccess {
                psi_operation: test_support::op(1),
                service: None,
                event: RegisterAccessEvent::CpuFeatureProbe(target::CpuFeature::X86_64(
                    target::X86TargetFeature::Avx2,
                )),
                result: Some(AbstractResult {
                    value: probe_value,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                }),
            },
            AbstractOperation::Conditional {
                condition: probe_value,
                when_true: AbstractSuccessor {
                    psi_edge: test_support::edge(1),
                    target: test_support::block_id(2),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
                when_false: AbstractSuccessor {
                    psi_edge: test_support::edge(2),
                    target: test_support::block_id(3),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            },
        ],
    };
    let true_arm = AbstractBlock {
        block: test_support::block_id(2),
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations: vec![AbstractOperation::Jump {
            psi_edge: test_support::edge(3),
            target: test_support::block_id(4),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        }],
    };
    let false_arm = AbstractBlock {
        block: test_support::block_id(3),
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations: vec![AbstractOperation::Jump {
            psi_edge: test_support::edge(4),
            target: test_support::block_id(4),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        }],
    };
    let merge_block = AbstractBlock {
        block: test_support::block_id(4),
        structural_parameters: Vec::new(),
        parameters: Vec::new(),
        operations: vec![AbstractOperation::ReturnUnit {
            psi_edge: test_support::edge(5),
            cleanup_actions: Vec::new(),
        }],
    };
    let dispatcher = test_support::function_with_body(
        Vec::new(),
        vec![entry_block, true_arm, false_arm, merge_block],
    );
    let guarded = compatibility::collect_feature_probe_branch_blocks(&dispatcher)
        .expect("probe arms should be detected");
    assert_eq!(guarded, vec![false, true, true, false]);

    // Splice the four-block dispatcher itself. The remapped conditional
    // must still isolate the two guarded arms after merging the entry jump.
    let mut caller = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: test_support::op(11),
                    callee: AbstractCallTarget::Machine(dispatcher.machine),
                    arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    opening: None,
                    suspension_crossing: None,
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                    result: AbstractStructuralCallResult::Unit,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(12),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    caller.machine = MachineId::new(2).unwrap();
    assert!(CalleeInlineFacts::default().within_budget(
        &dispatcher,
        &StructuralLayouts::new(&[]).unwrap(),
        2,
        InlineMode::FullAcyclic,
        CALLER_MAX_OPS,
        MAX_CALLER_LOCAL_BYTES,
    ));
    let mut allocator = IdAllocator::from_function(&caller);
    inline_entry_call(
        &mut caller,
        &dispatcher,
        &mut DenseIdMap::new(),
        &[],
        &mut allocator,
    )
    .unwrap();
    merge_trivial_jump_blocks(&mut caller);
    assert_eq!(
        compatibility::collect_feature_probe_branch_blocks(&caller),
        Some(guarded)
    );
    assert!(
        caller
            .blocks
            .iter()
            .flat_map(|block| &block.operations)
            .all(|operation| direct_callee_machine(operation).is_none())
    );
}

#[test]
fn fold_impossible_cpu_feature_probes_handles_claims_and_short_circuit_and() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let element_type = test_support::ty(1);
    let types = vec![primitive_decl(
        &mut names,
        element_type,
        ScalarType::Integer(test_support::u32_type()),
    )];
    let avx2_helper = MachineId::new(99).unwrap();
    let build_plain = |feature: target::CpuFeature, claims: Vec<terminal_psi::EntryClaim>| {
        let probe_value = ValueId::new(10).unwrap();
        let mut function = test_support::function_with_body(
            Vec::new(),
            vec![
                AbstractBlock {
                    block: test_support::block_id(1),
                    structural_parameters: Vec::new(),
                    parameters: Vec::new(),
                    operations: vec![
                        AbstractOperation::RegisterAccess {
                            psi_operation: test_support::op(1),
                            service: None,
                            event: RegisterAccessEvent::CpuFeatureProbe(feature),
                            result: Some(AbstractResult {
                                value: probe_value,
                                scalar_type: ScalarType::BooleanBits(
                                    semantic_vocabulary::BooleanWidth::BYTE,
                                ),
                            }),
                        },
                        AbstractOperation::Conditional {
                            condition: probe_value,
                            when_true: AbstractSuccessor {
                                psi_edge: test_support::edge(1),
                                target: test_support::block_id(2),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                            when_false: AbstractSuccessor {
                                psi_edge: test_support::edge(2),
                                target: test_support::block_id(3),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                        },
                    ],
                },
                AbstractBlock {
                    block: test_support::block_id(2),
                    structural_parameters: vec![test_support::parameter_at(50, element_type)],
                    parameters: Vec::new(),
                    operations: vec![
                        AbstractOperation::CallStructural {
                            psi_operation: test_support::op(2),
                            suspension_crossing: None,
                            callee: AbstractCallTarget::Machine(avx2_helper),
                            opening: None,
                            arguments: Vec::new(),
                            structural_arguments: Vec::new(),
                            claim_transfers: Vec::new(),
                            result: AbstractStructuralCallResult::Scalar(AbstractResult {
                                value: ValueId::new(90).unwrap(),
                                scalar_type: ScalarType::BooleanBits(
                                    semantic_vocabulary::BooleanWidth::BYTE,
                                ),
                            }),
                            requirement_obligations: Vec::new(),
                            crash_continuations: Vec::new(),
                        },
                        AbstractOperation::ReturnUnit {
                            psi_edge: test_support::edge(3),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                },
                AbstractBlock {
                    block: test_support::block_id(3),
                    structural_parameters: Vec::new(),
                    parameters: Vec::new(),
                    operations: vec![AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(4),
                        cleanup_actions: Vec::new(),
                    }],
                },
            ],
        );
        function.block_entry_claims = claims.into();
        function
    };

    // 1. Plain Avx2 on macos_arm64 folds and drops the dead branch (empty claims).
    let avx2 = target::CpuFeature::X86_64(target::X86TargetFeature::Avx2);
    let mut plain = build_plain(avx2, Vec::new());
    assert!(fold_impossible_cpu_feature_probes(
        &mut plain,
        target::NativeTarget::macos_arm64(),
        &types
    ));
    assert!(
        plain
            .blocks
            .iter()
            .flat_map(|block| &block.operations)
            .all(|op| direct_callee_machine(op) != Some(avx2_helper))
    );

    // 2. Non-conflicting entry claim (references an entry-block/unrelated place) still folds.
    let non_conflicting_claim = terminal_psi::EntryClaim {
        claim: semantic_vocabulary::ClaimId::new(1).unwrap(),
        input: test_support::place(999),
        path: Vec::new().into(),
    };
    let mut with_safe_claim = build_plain(avx2, vec![non_conflicting_claim]);
    assert!(fold_impossible_cpu_feature_probes(
        &mut with_safe_claim,
        target::NativeTarget::macos_arm64(),
        &types
    ));
    assert!(
        with_safe_claim
            .blocks
            .iter()
            .flat_map(|block| &block.operations)
            .all(|op| direct_callee_machine(op) != Some(avx2_helper))
    );

    // 3. Conflicting entry claim referencing an unreachable block's structural param fails closed.
    let conflicting_claim = terminal_psi::EntryClaim {
        claim: semantic_vocabulary::ClaimId::new(2).unwrap(),
        input: test_support::place(50),
        path: Vec::new().into(),
    };
    let mut with_bad_claim = build_plain(avx2, vec![conflicting_claim]);
    let before = with_bad_claim.blocks.clone();
    assert!(!fold_impossible_cpu_feature_probes(
        &mut with_bad_claim,
        target::NativeTarget::macos_arm64(),
        &types
    ));
    assert_eq!(with_bad_claim.blocks, before);

    // 4. Dead Aarch64 probe on linux_x64 folds; same-arch probes are retained.
    let dotprod = target::CpuFeature::Aarch64(target::Aarch64TargetFeature::DotProd);
    let mut neon_on_x64 = build_plain(dotprod, Vec::new());
    assert!(fold_impossible_cpu_feature_probes(
        &mut neon_on_x64,
        target::NativeTarget::linux_x64(),
        &types
    ));
    assert!(
        neon_on_x64
            .blocks
            .iter()
            .flat_map(|block| &block.operations)
            .all(|op| direct_callee_machine(op) != Some(avx2_helper))
    );
    let mut dotprod_on_arm64 = build_plain(dotprod, Vec::new());
    assert!(!fold_impossible_cpu_feature_probes(
        &mut dotprod_on_arm64,
        target::NativeTarget::linux_arm64(),
        &types
    ));
    let mut avx2_on_x64 = build_plain(avx2, Vec::new());
    assert!(!fold_impossible_cpu_feature_probes(
        &mut avx2_on_x64,
        target::NativeTarget::linux_x64(),
        &types
    ));

    // 5. Short-circuit `cpu_supports(Avx2) && cond` via single-predecessor join block param folds completely.
    let probe_val = ValueId::new(10).unwrap();
    let false_const = ValueId::new(11).unwrap();
    let condition_parameter = ValueId::new(12).unwrap();
    let join_parameter = ValueId::new(13).unwrap();
    let mut short_circuit = test_support::function_with_body(
        Vec::new(),
        vec![
            AbstractBlock {
                block: test_support::block_id(1),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![
                    AbstractOperation::RegisterAccess {
                        psi_operation: test_support::op(1),
                        service: None,
                        event: RegisterAccessEvent::CpuFeatureProbe(avx2),
                        result: Some(AbstractResult {
                            value: probe_val,
                            scalar_type: ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
                        }),
                    },
                    AbstractOperation::BooleanConstant {
                        psi_operation: test_support::op(2),
                        result: false_const,
                        result_type: ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        value: false,
                    },
                    AbstractOperation::Conditional {
                        condition: probe_val,
                        when_true: AbstractSuccessor {
                            psi_edge: test_support::edge(1),
                            target: test_support::block_id(2),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                        when_false: AbstractSuccessor {
                            psi_edge: test_support::edge(2),
                            target: test_support::block_id(3),
                            bindings: vec![ValueBinding {
                                parameter: join_parameter,
                                argument: false_const,
                                scalar_type: ScalarType::BooleanBits(
                                    semantic_vocabulary::BooleanWidth::BYTE,
                                ),
                            }],
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                    },
                ],
            },
            AbstractBlock {
                block: test_support::block_id(2),
                structural_parameters: Vec::new(),
                parameters: vec![AbstractParameter {
                    value: condition_parameter,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                }],
                operations: vec![AbstractOperation::Jump {
                    psi_edge: test_support::edge(3),
                    target: test_support::block_id(3),
                    bindings: vec![ValueBinding {
                        parameter: join_parameter,
                        argument: condition_parameter,
                        scalar_type: ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    }],
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                }],
            },
            AbstractBlock {
                block: test_support::block_id(3),
                structural_parameters: Vec::new(),
                parameters: vec![AbstractParameter {
                    value: join_parameter,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                }],
                operations: vec![AbstractOperation::Conditional {
                    condition: join_parameter,
                    when_true: AbstractSuccessor {
                        psi_edge: test_support::edge(4),
                        target: test_support::block_id(4),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                    when_false: AbstractSuccessor {
                        psi_edge: test_support::edge(5),
                        target: test_support::block_id(5),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                }],
            },
            AbstractBlock {
                block: test_support::block_id(4),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![
                    AbstractOperation::CallStructural {
                        psi_operation: test_support::op(3),
                        suspension_crossing: None,
                        callee: AbstractCallTarget::Machine(avx2_helper),
                        opening: None,
                        arguments: Vec::new(),
                        structural_arguments: Vec::new(),
                        claim_transfers: Vec::new(),
                        result: AbstractStructuralCallResult::Scalar(AbstractResult {
                            value: ValueId::new(91).unwrap(),
                            scalar_type: ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
                        }),
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(6),
                        cleanup_actions: Vec::new(),
                    },
                ],
            },
            AbstractBlock {
                block: test_support::block_id(5),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(7),
                    cleanup_actions: Vec::new(),
                }],
            },
        ],
    );
    assert!(fold_impossible_cpu_feature_probes(
        &mut short_circuit,
        target::NativeTarget::macos_arm64(),
        &types
    ));
    assert!(
        short_circuit
            .blocks
            .iter()
            .flat_map(|block| &block.operations)
            .all(|op| direct_callee_machine(op) != Some(avx2_helper))
    );
}

#[test]
fn inlining_transfers_operation_buffers_and_refreshes_only_changed_evidence() {
    use optimization_core::function_ranges::SingleRange;
    use optimization_unit::{
        OptimizationPlanSource, OptimizationUnitRequest, reconstruct_psi_optimization_unit,
        reconstruct_psi_optimization_unit_seed, refresh_functions_after_abstract_inlining_taking,
        take_plan_blocks_for_inlining,
    };
    use test_support::{edge, entry, function_with_body, op, val};

    let make_function = |machine| {
        let mut function = function_with_body(
            vec![],
            vec![entry(
                1,
                vec![
                    AbstractOperation::BooleanConstant {
                        psi_operation: op(1),
                        result: val(1),
                        result_type: ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        value: false,
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: edge(1),
                        cleanup_actions: vec![],
                    },
                ],
            )],
        );
        function.machine = machine;
        function
    };
    let changed = MachineId::new(3).unwrap();
    let mut plan = test_support::plan(
        Default::default(),
        vec![],
        make_function(test_support::machine()),
    );
    plan.functions.push(make_function(changed));
    let original_storage = plan.functions[0].blocks[0].operations.as_ptr();
    let schedule = semantic_vocabulary::WorkScheduleIdentity::new(1).unwrap();
    let mut unit = reconstruct_psi_optimization_unit(
        OptimizationPlanSource::Taking(&mut plan),
        OptimizationUnitRequest::seed(schedule),
    )
    .unwrap();
    let original_identity = unit.identity;
    assert_eq!(
        unit.functions[0].blocks[0].operations().as_ptr(),
        original_storage
    );
    take_plan_blocks_for_inlining::<SingleRange>(&mut plan, &mut unit);
    assert_eq!(
        plan.functions[0].blocks[0].operations.as_ptr(),
        original_storage
    );
    let rewritten = &mut plan.functions[1].blocks[0].operations;
    rewritten.remove(0);
    let changed_storage = rewritten.as_ptr();
    let expected = reconstruct_psi_optimization_unit_seed(&plan, schedule).unwrap();
    refresh_functions_after_abstract_inlining_taking::<SingleRange>(
        &mut unit,
        &mut plan,
        &[changed],
    )
    .unwrap();

    assert_ne!(unit.identity, original_identity);
    assert_eq!(unit, expected);
    assert_eq!(
        unit.functions[0].blocks[0].operations().as_ptr(),
        original_storage
    );
    assert_eq!(
        unit.functions[1].blocks[0].operations().as_ptr(),
        changed_storage
    );
}

#[test]
fn inlining_graph_counts_surviving_sites_and_orders_unique_callees_across_ranges() {
    use test_support::{block_id, edge, entry, function_with_body, op, val};
    struct TwoRanges;
    impl optimization_core::function_ranges::FunctionRanges for TwoRanges {
        fn workers() -> usize {
            2
        }
        fn map<T: Send, R: Send>(jobs: Vec<T>, run: impl Fn(T) -> R + Sync + Send) -> Vec<R> {
            let mut ranges = jobs.into_iter();
            let first = ranges.next().unwrap();
            let second = ranges.next().unwrap();
            assert!(ranges.next().is_none());
            std::thread::scope(|scope| {
                let first = scope.spawn(|| run(first));
                let second = run(second);
                vec![first.join().unwrap(), second]
            })
        }
    }

    let machines = [1, 3, 5].map(|id| MachineId::new(id).unwrap());
    let index = machines
        .into_iter()
        .enumerate()
        .map(|(slot, machine)| (machine, slot))
        .collect();
    let successor = |id| AbstractSuccessor {
        psi_edge: edge(id),
        target: block_id(id),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    let call = |id, callee| AbstractOperation::CallStructural {
        psi_operation: op(id),
        suspension_crossing: None,
        callee: AbstractCallTarget::Machine(callee),
        opening: None,
        arguments: Vec::new(),
        structural_arguments: Vec::new(),
        claim_transfers: Vec::new(),
        result: AbstractStructuralCallResult::Scalar(AbstractResult {
            value: val(id),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        }),
        requirement_obligations: Vec::new(),
        crash_continuations: Vec::new(),
    };
    let finish = |id| AbstractOperation::Return {
        psi_edge: edge(id),
        result: val(6),
        value: val(id),
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        cleanup_actions: Vec::new(),
    };
    let mut functions = machines.map(|machine| {
        let mut function = function_with_body(
            Vec::new(),
            vec![
                entry(
                    1,
                    vec![
                        AbstractOperation::BooleanConstant {
                            psi_operation: op(1),
                            result: val(1),
                            result_type: ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
                            value: false,
                        },
                        AbstractOperation::Conditional {
                            condition: val(1),
                            when_true: successor(2),
                            when_false: successor(3),
                        },
                    ],
                ),
                entry(2, vec![call(4, machines[0]), finish(4)]),
                entry(
                    3,
                    vec![
                        call(2, machines[2]),
                        call(3, machines[1]),
                        call(5, machines[2]),
                        finish(5),
                    ],
                ),
            ],
        );
        function.machine = machine;
        function.result = AbstractFunctionResult::Scalar(AbstractResult {
            value: val(6),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        });
        function
    });
    let (changed, counts, edges) = prepare_inlining_graph::<TwoRanges>(
        &mut functions,
        &index,
        test_support::HOST(),
        &[],
        |machine| machine != machines[1],
    );
    assert_eq!(changed, [machines[0], machines[2]]);
    assert_eq!(counts, [1, 3, 6]);
    assert_eq!(edges.row(0), &[1, 2]);
    assert_eq!(edges.row(1), &[0, 1, 2]);
    assert_eq!(edges.row(2), &[1, 2]);
}

#[test]
fn reachability_includes_direct_selected_and_cleanup_calls_and_extra_roots() {
    let entry_id = MachineId::new(1).unwrap();
    let live_id = MachineId::new(2).unwrap();
    let indirect_id = MachineId::new(3).unwrap();
    let dead_avx2_id = MachineId::new(4).unwrap();
    let extra_root_id = MachineId::new(5).unwrap();
    let cleanup_id = MachineId::new(6).unwrap();
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let descriptor_id = semantic_vocabulary::MachineDescriptorId::new(1).unwrap();
    let contract_id = semantic_vocabulary::CallableContractId::new(1).unwrap();
    let callables = terminal_psi::TerminalCallableCatalog {
        contracts: Vec::new(),
        descriptors: vec![terminal_psi::TerminalMachineDescriptor {
            id: descriptor_id,
            contract: contract_id,
            machine: indirect_id,
            origin: terminal_psi::TerminalMachineDescriptorOrigin {
                application: names.intern("indirect"),
                conformance: None,
                requirement: None,
            },
            refinement_obligations: Vec::new(),
            refinement_evidence: Vec::new(),
        }],
        machine_envelopes: Vec::new(),
        boundary_envelopes: Vec::new(),
        declaration_envelopes: Vec::new(),
    };
    let mut entry = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: test_support::op(1),
                    suspension_crossing: None,
                    callee: AbstractCallTarget::Machine(live_id),
                    opening: None,
                    arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    result: AbstractStructuralCallResult::Scalar(AbstractResult {
                        value: ValueId::new(92).unwrap(),
                        scalar_type: ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    }),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                AbstractOperation::SelectMachine {
                    psi_operation: test_support::op(2),
                    descriptor: descriptor_id,
                    result: AbstractResult {
                        value: ValueId::new(1).unwrap(),
                        scalar_type: ScalarType::Callable(contract_id),
                    },
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: vec![TerminalAffineCleanupAction::InvokeOwned(
                        terminal_psi::OwnedCleanupInvocation {
                            subject: terminal_psi::StructuralArgument::whole(
                                test_support::place(1),
                                terminal_psi::StructuralAccess::Owned,
                            ),
                            structural_type: test_support::ty(1),
                            cleanup_machine: cleanup_id,
                            claim_transfers: Vec::new(),
                            requirement_obligations: Vec::new(),
                        },
                    )],
                },
            ],
        )],
    );
    entry.machine = entry_id;
    let empty_fn = |id: MachineId| {
        let mut func = test_support::function_with_body(
            Vec::new(),
            vec![test_support::entry(
                1,
                vec![AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                }],
            )],
        );
        func.machine = id;
        func
    };
    let functions = vec![
        entry,
        empty_fn(live_id),
        empty_fn(indirect_id),
        empty_fn(dead_avx2_id),
        empty_fn(extra_root_id),
        empty_fn(cleanup_id),
    ];
    let keep =
        compute_reachable_from_roots(&functions, &callables, &[], &[entry_id, extra_root_id])
            .expect("all descriptors resolve");
    assert_eq!(keep, vec![true, true, true, false, true, true]);
}

#[test]
fn compute_reachable_from_roots_retains_live_provider_candidates_and_prunes_dead_ones() {
    let entry_id = MachineId::new(1).unwrap();
    let live_provider_id = MachineId::new(2).unwrap();
    let provider_helper_id = MachineId::new(3).unwrap();
    let dead_provider_id = MachineId::new(4).unwrap();
    let live_boundary = BoundaryMachineId::new(10).unwrap();
    let dead_boundary = BoundaryMachineId::new(11).unwrap();
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let symbol = names.intern("prov");
    let make_candidate = |boundary: BoundaryMachineId, candidate: MachineId| {
        terminal_psi::ProviderCandidateConformance {
            boundary,
            requirement_identity: symbol,
            source_requirement_identity: symbol,
            declaration_application: symbol,
            receiving_application: symbol,
            receiving_region_arguments: Vec::new(),
            provider_identity: symbol,
            provider_declaration: terminal_psi::NominalDeclarationIdentity::new(symbol),
            candidate_identity: symbol,
            source_candidate_identity: symbol,
            source_candidate_package_identity: None,
            candidate,
            signature: terminal_psi::ProviderSignature::empty(),
            refinement: terminal_psi::ProviderRefinement::empty(),
        }
    };
    let providers = vec![
        make_candidate(live_boundary, live_provider_id),
        make_candidate(dead_boundary, dead_provider_id),
    ];
    let callables = terminal_psi::TerminalCallableCatalog {
        contracts: Vec::new(),
        descriptors: Vec::new(),
        machine_envelopes: Vec::new(),
        boundary_envelopes: Vec::new(),
        declaration_envelopes: Vec::new(),
    };
    let mut entry = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::BoundaryCall {
                    psi_operation: test_support::op(1),
                    boundary: live_boundary,
                    result: abstract_operations::AbstractBoundaryResult::Unit,
                    arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    completion_claim_sources: Vec::new(),
                    completion_receipts: Vec::new(),
                    suspension_crossing: None,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    entry.machine = entry_id;
    let mut live_provider = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: test_support::op(2),
                    suspension_crossing: None,
                    callee: AbstractCallTarget::Machine(provider_helper_id),
                    opening: None,
                    arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    result: AbstractStructuralCallResult::Scalar(AbstractResult {
                        value: ValueId::new(1).unwrap(),
                        scalar_type: ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    }),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    live_provider.machine = live_provider_id;
    let empty_fn = |id: MachineId| {
        let mut func = test_support::function_with_body(
            Vec::new(),
            vec![test_support::entry(
                1,
                vec![AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                }],
            )],
        );
        func.machine = id;
        func
    };
    let functions = vec![
        entry,
        live_provider,
        empty_fn(provider_helper_id),
        empty_fn(dead_provider_id),
    ];
    let keep = compute_reachable_from_roots(&functions, &callables, &providers, &[entry_id])
        .expect("provider reachability resolves");
    assert_eq!(keep, vec![true, true, true, false]);
}

#[test]
fn hotness_scales_inlining_budget_for_cold_warm_and_hot_sites() {
    let layouts = StructuralLayouts::new(&[]).unwrap();
    let make_ops_callee = |count: usize| {
        let mut ops = Vec::with_capacity(count);
        for index in 1..count {
            ops.push(AbstractOperation::IntegerConstant {
                psi_operation: test_support::op(index as u64),
                result: ValueId::new(index as u64).unwrap(),
                scalar_type: ScalarType::Integer(test_support::u32_type()),
                value: semantic_vocabulary::IntegerValue::Unsigned(index as u128),
                observed: None,
            });
        }
        ops.push(AbstractOperation::ReturnUnit {
            psi_edge: test_support::edge(1),
            cleanup_actions: Vec::new(),
        });
        test_support::function_with_body(Vec::new(), vec![test_support::entry(1, ops)])
    };

    // Medium non-tiny callee (40 ops): rejected at Cold sites, accepted at Warm and Hot sites.
    let medium = make_ops_callee(40);
    assert!(!CalleeInlineFacts::default().within_budget_at_hotness(
        &medium,
        &layouts,
        2,
        InlineMode::FullAcyclic,
        CallSiteHotness::Cold,
        10,
        0,
    ));
    assert!(CalleeInlineFacts::default().within_budget_at_hotness(
        &medium,
        &layouts,
        2,
        InlineMode::FullAcyclic,
        CallSiteHotness::Warm,
        10,
        0,
    ));

    // Larger multi-site callee (220 ops): rejected at Warm sites (>180), accepted at Hot sites (<=280).
    let hot_only = make_ops_callee(220);
    assert!(!CalleeInlineFacts::default().within_budget_at_hotness(
        &hot_only,
        &layouts,
        2,
        InlineMode::FullAcyclic,
        CallSiteHotness::Warm,
        10,
        0,
    ));
    assert!(CalleeInlineFacts::default().within_budget_at_hotness(
        &hot_only,
        &layouts,
        2,
        InlineMode::FullAcyclic,
        CallSiteHotness::Hot,
        10,
        0,
    ));
}

#[test]
fn multi_block_structural_return_nrvo_elides_continuation_copy_and_refuses_divergent_returns() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let byte_type = test_support::ty(1);
    let array_type = test_support::ty(2);
    let types = vec![
        primitive_decl(
            &mut names,
            byte_type,
            ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    8,
                )
                .unwrap(),
            ),
        ),
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: array_type,
            identity: names.intern("bytes16"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::FixedArray {
                element: byte_type,
                length: terminal_psi::ArrayExtent::Literal(16),
            },
        },
    ];
    let u8_scalar = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .unwrap(),
    );

    let make_callee = |divergent_return: bool| {
        let param_place = test_support::place(1);
        let local_place = test_support::place(2);
        let second_local = test_support::place(3);
        let b1 = test_support::entry(
            1,
            vec![
                AbstractOperation::StructuralLeafCopy {
                    psi_operation: test_support::op(1),
                    result: test_support::structural_result(local_place, array_type),
                    source: param_place,
                    path: StructuralCopyPath::Ordinary(Vec::new()),
                    package_storage_type: None,
                },
                AbstractOperation::Conditional {
                    condition: test_support::val(1),
                    when_true: AbstractSuccessor {
                        psi_edge: test_support::edge(1),
                        target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                    when_false: AbstractSuccessor {
                        psi_edge: test_support::edge(2),
                        target: BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                },
            ],
        );
        let b2_ops = if divergent_return {
            vec![
                AbstractOperation::StructuralLeafCopy {
                    psi_operation: test_support::op(2),
                    result: test_support::structural_result(second_local, array_type),
                    source: param_place,
                    path: StructuralCopyPath::Ordinary(Vec::new()),
                    package_storage_type: None,
                },
                AbstractOperation::ReturnStructural {
                    psi_edge: test_support::edge(3),
                    source: second_local,
                    returned_claims: Vec::new(),
                    trivial_affine_locals: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            ]
        } else {
            vec![AbstractOperation::Jump {
                psi_edge: test_support::edge(3),
                target: BlockId::new(3).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                cleanup_actions: Vec::new(),
            }]
        };
        let b2 = AbstractBlock {
            block: BlockId::new(2).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: b2_ops,
        };
        let b3 = AbstractBlock {
            block: BlockId::new(3).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![AbstractOperation::ReturnStructural {
                psi_edge: test_support::edge(4),
                source: local_place,
                returned_claims: Vec::new(),
                trivial_affine_locals: Vec::new(),
                cleanup_actions: Vec::new(),
            }],
        };
        let mut param = test_support::parameter_at(1, array_type);
        param.access = StructuralAccess::SharedBorrow;
        let mut callee = test_support::function_with_body(vec![param], vec![b1, b2, b3]);
        callee.parameters = std::sync::Arc::from([AbstractParameter {
            value: test_support::val(1),
            scalar_type: u8_scalar,
        }]);
        callee.result =
            AbstractFunctionResult::Structural(terminal_psi::StructuralResultDeclaration {
                place: test_support::place(4),
                structural_type: array_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                reference_sources: Vec::new().into(),
            });
        callee
    };

    let make_caller = |callee_machine: MachineId| {
        let mut caller_param = test_support::parameter_at(10, array_type);
        caller_param.access = StructuralAccess::SharedBorrow;
        let dest_place = test_support::place(20);
        let mut caller = test_support::function_with_body(
            vec![caller_param],
            vec![test_support::entry(
                1,
                vec![
                    AbstractOperation::CallStructural {
                        psi_operation: test_support::op(50),
                        callee: AbstractCallTarget::Machine(callee_machine),
                        arguments: vec![test_support::val(10)],
                        structural_arguments: vec![StructuralArgument {
                            place: test_support::place(10),
                            path: Vec::new().into(),
                            access: StructuralAccess::SharedBorrow,
                        }],
                        claim_transfers: Vec::new(),
                        opening: None,
                        suspension_crossing: None,
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                        result: AbstractStructuralCallResult::Structural {
                            result: test_support::structural_result(dest_place, array_type),
                            selected_evidence: Vec::new(),
                        },
                    },
                    AbstractOperation::ReturnStructural {
                        psi_edge: test_support::edge(50),
                        source: dest_place,
                        returned_claims: Vec::new(),
                        trivial_affine_locals: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        );
        caller.machine = MachineId::new(2).unwrap();
        caller.parameters = std::sync::Arc::from([AbstractParameter {
            value: test_support::val(10),
            scalar_type: u8_scalar,
        }]);
        caller
    };

    // Positive twin: multi-block callee creating one entry-local owned place and
    // returning it on every path writes straight into the caller's result place
    // with zero continuation structural parameters and zero return-edge copies.
    let single_ret_callee = make_callee(false);
    let mut nrvo_caller = make_caller(single_ret_callee.machine);
    let mut roots = DenseIdMap::new();
    roots.insert(
        test_support::place(10),
        StructuralScalarStoreDestination::Parameter(nrvo_caller.structural_parameters[0].clone()),
    );
    let mut allocator = IdAllocator::from_function(&nrvo_caller);
    assert!(
        inline_entry_call(
            &mut nrvo_caller,
            &single_ret_callee,
            &mut roots,
            &types,
            &mut allocator
        )
        .is_some()
    );
    let continuation = nrvo_caller.blocks.last().expect("continuation block");
    assert!(
        continuation.structural_parameters.is_empty(),
        "multi-block NRVO must not emit a continuation structural block parameter"
    );
    assert!(
        nrvo_caller.blocks.iter().all(|block| {
            block.operations.iter().all(|op| {
                if let AbstractOperation::Jump {
                    structural_bindings,
                    ..
                } = op
                {
                    structural_bindings.is_empty()
                } else {
                    true
                }
            })
        }),
        "multi-block NRVO must not emit return-edge structural_bindings"
    );
    assert!(
        matches!(
            roots.get(&test_support::place(20)),
            Some(StructuralScalarStoreDestination::OwnedResult { .. })
        ),
        "caller result root must point directly to the inlined entry producer"
    );

    // Negative twin: multi-block callee returning two different local places on
    // two paths must keep the continuation structural parameter and edge copies.
    let divergent_callee = make_callee(true);
    let mut copy_caller = make_caller(divergent_callee.machine);
    let mut div_roots = DenseIdMap::new();
    div_roots.insert(
        test_support::place(10),
        StructuralScalarStoreDestination::Parameter(copy_caller.structural_parameters[0].clone()),
    );
    let mut div_allocator = IdAllocator::from_function(&copy_caller);
    assert!(
        inline_entry_call(
            &mut copy_caller,
            &divergent_callee,
            &mut div_roots,
            &types,
            &mut div_allocator
        )
        .is_some()
    );
    let div_cont = copy_caller.blocks.last().expect("continuation block");
    assert_eq!(
        div_cont.structural_parameters.len(),
        1,
        "divergent multi-block returns must keep continuation structural parameter when caller result does not match"
    );

    // Direct tail-return structural inlining: when the caller's own structural
    // result matches the callee's and the call is immediately followed by
    // ReturnStructural(result.place), divergent multi-block returns emit
    // ReturnStructural directly without a continuation block or Owned parameter.
    let mut tail_caller = make_caller(divergent_callee.machine);
    tail_caller.result = divergent_callee.result.clone();
    let mut tail_roots = DenseIdMap::new();
    tail_roots.insert(
        test_support::place(10),
        StructuralScalarStoreDestination::Parameter(tail_caller.structural_parameters[0].clone()),
    );
    let mut tail_allocator = IdAllocator::from_function(&tail_caller);
    assert!(
        inline_entry_call(
            &mut tail_caller,
            &divergent_callee,
            &mut tail_roots,
            &types,
            &mut tail_allocator
        )
        .is_some()
    );
    assert_eq!(
        tail_caller.blocks.len(),
        1 + divergent_callee.blocks.len(),
        "direct tail-return structural inlining must not create a continuation block"
    );
    assert!(
        tail_caller
            .blocks
            .iter()
            .all(|block| block.structural_parameters.is_empty()),
        "direct tail-return structural inlining must not introduce Owned structural block parameters"
    );
    let direct_return_count = tail_caller
        .blocks
        .iter()
        .filter(|block| {
            matches!(
                block.operations.last(),
                Some(AbstractOperation::ReturnStructural { .. })
            )
        })
        .count();
    assert_eq!(
        direct_return_count, 2,
        "both divergent callee return arms must emit direct ReturnStructural terminators"
    );
}

#[test]
fn parallel_reachability_fails_closed_only_for_reachable_missing_select_descriptor() {
    struct TwoWorkers;
    impl optimization_core::function_ranges::FunctionRanges for TwoWorkers {
        fn workers() -> usize {
            2
        }

        fn map<T: Send, R: Send>(jobs: Vec<T>, run: impl Fn(T) -> R + Sync + Send) -> Vec<R> {
            std::thread::scope(|scope| {
                let run_ref = &run;
                let handles: Vec<_> = jobs
                    .into_iter()
                    .map(|job| scope.spawn(move || run_ref(job)))
                    .collect();
                handles
                    .into_iter()
                    .map(|handle| handle.join().expect("worker thread"))
                    .collect()
            })
        }
    }

    let entry_id = MachineId::new(10).unwrap();
    let live_id = MachineId::new(11).unwrap();
    let dead_missing_id = MachineId::new(12).unwrap();
    let contract_id = semantic_vocabulary::CallableContractId::new(1).unwrap();
    let missing_descriptor = semantic_vocabulary::MachineDescriptorId::new(999).unwrap();

    let mut entry_fn = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: test_support::op(1),
                    callee: AbstractCallTarget::Machine(live_id),
                    arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    opening: None,
                    suspension_crossing: None,
                    result: AbstractStructuralCallResult::Unit,
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    entry_fn.machine = entry_id;

    let mut live_fn = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            2,
            vec![AbstractOperation::ReturnUnit {
                psi_edge: test_support::edge(2),
                cleanup_actions: Vec::new(),
            }],
        )],
    );
    live_fn.machine = live_id;

    let mut dead_missing_fn = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            3,
            vec![
                AbstractOperation::SelectMachine {
                    psi_operation: test_support::op(2),
                    descriptor: missing_descriptor,
                    result: AbstractResult {
                        value: ValueId::new(1).unwrap(),
                        scalar_type: ScalarType::Callable(contract_id),
                    },
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(3),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    dead_missing_fn.machine = dead_missing_id;

    let callables = terminal_psi::TerminalCallableCatalog {
        contracts: Vec::new(),
        descriptors: Vec::new(),
        machine_envelopes: Vec::new(),
        boundary_envelopes: Vec::new(),
        declaration_envelopes: Vec::new(),
    };
    let functions = vec![entry_fn, live_fn, dead_missing_fn];

    // Positive: an unreachable function with a missing SelectMachine descriptor
    // must NOT prevent pruning dead code, and multi-worker agrees with single-worker.
    let single = compute_reachable_from_roots(&functions, &callables, &[], &[entry_id]);
    let parallel =
        compute_reachable_from_roots_in::<TwoWorkers>(&functions, &callables, &[], &[entry_id]);
    assert_eq!(single, Some(vec![true, true, false]));
    assert_eq!(parallel, single);

    // Negative twin: once the missing-descriptor function IS reachable, both
    // single-worker and multi-worker fail closed and return `None`.
    let fail_single =
        compute_reachable_from_roots(&functions, &callables, &[], &[entry_id, dead_missing_id]);
    let fail_parallel = compute_reachable_from_roots_in::<TwoWorkers>(
        &functions,
        &callables,
        &[],
        &[entry_id, dead_missing_id],
    );
    assert_eq!(fail_single, None);
    assert_eq!(fail_parallel, None);
}

#[test]
fn pending_value_substs_resolves_chained_updates_and_resets_cleanly() {
    let mut pending = PendingValueSubsts::default();
    let first = ValueId::new(10).unwrap();
    let second = ValueId::new(20).unwrap();
    let third = ValueId::new(30).unwrap();
    let untouched = ValueId::new(5).unwrap();

    pending.insert(first.get(), second.get());
    pending.insert(second.get(), third.get());
    assert_eq!(pending.resolve(first), third);
    assert_eq!(pending.resolve(second), third);
    assert_eq!(pending.resolve(third), third);
    assert_eq!(pending.resolve(untouched), untouched);

    // Epoch clear resets both the table and [min_key, max_key] bounds in O(1).
    pending.clear();
    assert!(pending.is_empty());
    assert_eq!(pending.resolve(first), first);
    assert_eq!(pending.resolve(second), second);
}

#[test]
fn inlining_secret_callee_merges_remapped_secret_values_and_skips_boundary_callers() {
    let caller_id = MachineId::new(40).unwrap();
    let callee_id = MachineId::new(41).unwrap();
    let boundary_id = BoundaryMachineId::new(99).unwrap();
    let u64_int =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap();
    let u64_scalar = semantic_vocabulary::ScalarType::Integer(u64_int);
    let param_decl = abstract_operations::AbstractParameter {
        value: test_support::val(1),
        scalar_type: u64_scalar,
    };

    let mut callee = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::ScalarClassify {
                    psi_operation: test_support::op(1),
                    result: AbstractResult {
                        value: test_support::val(2),
                        scalar_type: u64_scalar,
                    },
                    value: test_support::val(1),
                },
                AbstractOperation::IntegerBitwiseXor {
                    psi_operation: test_support::op(2),
                    result: test_support::val(3),
                    left: test_support::val(2),
                    right: test_support::val(2),
                    scalar_type: u64_int,
                },
                AbstractOperation::Return {
                    psi_edge: test_support::edge(1),
                    result: test_support::val(4),
                    value: test_support::val(3),
                    scalar_type: u64_scalar,
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    callee.machine = callee_id;
    callee.parameters = vec![param_decl].into();
    callee.result = AbstractFunctionResult::Scalar(AbstractResult {
        value: test_support::val(4),
        scalar_type: u64_scalar,
    });
    callee.secret_values = abstract_operations::SecretValues {
        scalars: vec![
            test_support::val(2),
            test_support::val(3),
            test_support::val(4),
        ]
        .into(),
        packed_types: vec![test_support::ty(7)].into(),
        entry_aarch64_features_bits: 0,
    };

    // Positive: a pure caller with no scalar secrets of its own must inherit the
    // remapped secret scalar ValueIds when it inlines a secret callee.
    let mut pure_caller = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::CallStructural {
                    psi_operation: test_support::op(1),
                    callee: AbstractCallTarget::Machine(callee_id),
                    suspension_crossing: None,
                    opening: None,
                    arguments: vec![test_support::val(1)],
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                    result: AbstractStructuralCallResult::Scalar(AbstractResult {
                        value: test_support::val(2),
                        scalar_type: u64_scalar,
                    }),
                },
                AbstractOperation::Return {
                    psi_edge: test_support::edge(1),
                    result: test_support::val(3),
                    value: test_support::val(2),
                    scalar_type: u64_scalar,
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    pure_caller.machine = caller_id;
    pure_caller.parameters = vec![param_decl].into();
    pure_caller.result = AbstractFunctionResult::Scalar(AbstractResult {
        value: test_support::val(3),
        scalar_type: u64_scalar,
    });

    let mut allocator = IdAllocator::from_function(&pure_caller);
    assert!(
        inline_entry_call(
            &mut pure_caller,
            &callee,
            &mut DenseIdMap::new(),
            &[],
            &mut allocator
        )
        .is_some(),
        "pure caller should inline secret callee"
    );
    assert!(
        pure_caller.has_secret_values(),
        "caller must preserve secret_values after inlining a secret callee"
    );
    let ret_val = match pure_caller.blocks[0].operations.last() {
        Some(AbstractOperation::Return { value, .. }) => *value,
        other => panic!("expected Return, got {other:?}"),
    };
    assert!(
        pure_caller
            .secret_values
            .scalars
            .binary_search(&ret_val)
            .is_ok(),
        "returned inlined secret value {ret_val:?} must stay in caller.secret_values.scalars ({:?})",
        pure_caller.secret_values.scalars
    );
    assert!(
        pure_caller
            .secret_values
            .packed_types
            .binary_search(&test_support::ty(7))
            .is_ok(),
        "inlined secret packed_types must be merged into caller.secret_values.packed_types"
    );

    // Negative: a caller containing an opaque BoundaryCall must NOT be eligible
    // to inline a secret callee (otherwise promoting the caller to secret would
    // wrap BoundaryCall in an AArch64 DIT frame).
    let mut boundary_caller = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::BoundaryCall {
                    psi_operation: test_support::op(1),
                    boundary: boundary_id,
                    suspension_crossing: None,
                    arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    completion_claim_sources: Vec::new(),
                    completion_receipts: Vec::new(),
                    result: AbstractBoundaryResult::Unit,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(2),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    boundary_caller.machine = caller_id;
    let slice_borrows = DenseIdMap::new();
    assert!(
        !compatibility::caller_forbids_secret_inlining(&pure_caller, None, &slice_borrows),
        "pure caller without boundary calls or suspensions may inline secret callees"
    );
    assert!(
        compatibility::caller_forbids_secret_inlining(&boundary_caller, None, &slice_borrows),
        "boundary-calling caller must forbid inlining secret callees"
    );
}
