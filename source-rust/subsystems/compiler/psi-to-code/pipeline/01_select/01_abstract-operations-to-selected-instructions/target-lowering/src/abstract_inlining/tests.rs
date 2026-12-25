// Unit tests for target-neutral abstract call inlining.

use super::*;
use crate::test_support;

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
    let elem_ty = test_support::ty(1);
    let shared_view_ty = test_support::ty(2);
    let mutable_view_ty = test_support::ty(3);
    let canonical_view_ty = test_support::ty(4);
    let types = vec![
        primitive_decl(
            &mut names,
            elem_ty,
            semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
        ),
        element_view_decl(
            &mut names,
            shared_view_ty,
            elem_ty,
            Some(StructuralAccess::SharedBorrow),
        ),
        element_view_decl(
            &mut names,
            mutable_view_ty,
            elem_ty,
            Some(StructuralAccess::MutableBorrow),
        ),
        element_view_decl(&mut names, canonical_view_ty, elem_ty, None),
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
                            shared_view_ty,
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
            StructuralWindowRoot::Parameter(param),
        );
        roots
    };
    let arg = StructuralArgument {
        place: test_support::place(10),
        path: Vec::new(),
        access: StructuralAccess::SharedBorrow,
    };

    // Positive: matching descriptor `StructuralTypeId` and access allows inlining.
    let shared_callee = make_callee(shared_view_ty, StructuralAccess::SharedBorrow);
    assert!(call_site_arguments_compatible(
        &shared_callee,
        std::slice::from_ref(&arg),
        None,
        &make_roots(shared_view_ty, StructuralAccess::SharedBorrow),
        &types,
    ));

    // Positive 2: mutable `ElementView { access: None }` reborrowed as shared view parameter.
    assert!(call_site_arguments_compatible(
        &shared_callee,
        std::slice::from_ref(&arg),
        None,
        &make_roots(canonical_view_ty, StructuralAccess::MutableBorrow),
        &types,
    ));

    // Positive 3: `ElementView { access: Some(MutableBorrow) }` reborrowed as shared view parameter.
    assert!(call_site_arguments_compatible(
        &shared_callee,
        std::slice::from_ref(&arg),
        None,
        &make_roots(mutable_view_ty, StructuralAccess::MutableBorrow),
        &types,
    ));

    // Positive 4: canonical `ElementView { access: None }` reborrowed from mutable to shared.
    let canonical_callee = make_callee(canonical_view_ty, StructuralAccess::SharedBorrow);
    assert!(call_site_arguments_compatible(
        &canonical_callee,
        std::slice::from_ref(&arg),
        None,
        &make_roots(canonical_view_ty, StructuralAccess::MutableBorrow),
        &types,
    ));

    // Negative 1: shared view must NEVER be passed to a mutable view parameter.
    let mutable_callee = make_callee(mutable_view_ty, StructuralAccess::MutableBorrow);
    let mut_arg = StructuralArgument {
        place: test_support::place(10),
        path: Vec::new(),
        access: StructuralAccess::MutableBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &mutable_callee,
        std::slice::from_ref(&mut_arg),
        None,
        &make_roots(shared_view_ty, StructuralAccess::SharedBorrow),
        &types,
    ));

    // Negative 2: canonical `ElementView { access: None }` with shared caller must not satisfy mutable formal.
    let canonical_mut_callee = make_callee(canonical_view_ty, StructuralAccess::MutableBorrow);
    assert!(!call_site_arguments_compatible(
        &canonical_mut_callee,
        std::slice::from_ref(&mut_arg),
        None,
        &make_roots(canonical_view_ty, StructuralAccess::SharedBorrow),
        &types,
    ));

    // Negative 3: view descriptor with a mismatched element type must still be rejected.
    let other_elem_ty = test_support::ty(5);
    let other_view_ty = test_support::ty(6);
    let mut types_with_other = types.clone();
    types_with_other.push(primitive_decl(
        &mut names,
        other_elem_ty,
        semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap(),
        ),
    ));
    types_with_other.push(element_view_decl(
        &mut names,
        other_view_ty,
        other_elem_ty,
        Some(StructuralAccess::SharedBorrow),
    ));
    assert!(!call_site_arguments_compatible(
        &shared_callee,
        std::slice::from_ref(&arg),
        None,
        &make_roots(other_view_ty, StructuralAccess::SharedBorrow),
        &types_with_other,
    ));
}

#[test]
fn call_site_rejects_runtime_index_caller_path_and_canonical_view_scalar_read() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let elem_ty = test_support::ty(1);
    let canonical_view_ty = test_support::ty(2);
    let types = vec![
        primitive_decl(
            &mut names,
            elem_ty,
            semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
        ),
        element_view_decl(&mut names, canonical_view_ty, elem_ty, None),
    ];

    let mut param = test_support::parameter_at(1, elem_ty);
    param.access = StructuralAccess::SharedBorrow;
    let callee = test_support::function_with_body(
        vec![param],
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

    let mut caller_param = test_support::parameter_at(10, canonical_view_ty);
    caller_param.access = StructuralAccess::SharedBorrow;
    let mut roots = DenseIdMap::new();
    roots.insert(
        test_support::place(10),
        StructuralWindowRoot::Parameter(caller_param),
    );

    // Negative 1: `RuntimeIndex` in caller argument path owns a caller obligation.
    let runtime_arg = StructuralArgument {
        place: test_support::place(10),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(9),
            obligation: semantic_vocabulary::ObligationId::new(3).unwrap(),
        }],
        access: StructuralAccess::SharedBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &callee,
        &[runtime_arg],
        None,
        &roots,
        &types,
    ));

    // Negative 2: `FixedIndex` crossing canonical `ElementView { access: None }`.
    let fixed_arg = StructuralArgument {
        place: test_support::place(10),
        path: vec![StructuralPathSegment::FixedIndex(0)],
        access: StructuralAccess::SharedBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &callee,
        &[fixed_arg],
        None,
        &roots,
        &types,
    ));
}

#[test]
fn inline_budget_rejects_large_callee_local_frames() {
    let u32_ty = test_support::ty(1);
    let buf_ty = test_support::ty(2);
    let make_place_fact =
        |place_id: u64, ty: StructuralTypeId, byte_size: u32, escapes_address: bool| {
            abstract_operations::PlaceFact {
                place: test_support::place(place_id),
                structural_type: ty,
                byte_size,
                alignment: 8,
                reg_class: abstract_operations::PlaceRegisterClass::Aggregate,
                escapes_address,
            }
        };
    let make_callee = |params: Vec<StructuralParameterDeclaration>,
                       place_facts: Vec<abstract_operations::PlaceFact>,
                       is_simd: bool| {
        let mut ops = Vec::new();
        if is_simd {
            ops.push(AbstractOperation::IntegerBitOp {
                psi_operation: test_support::op(1),
                result: test_support::val(2),
                scalar_type: test_support::u32_type(),
                operation: semantic_vocabulary::ScalarBitOperation::CountOnes,
                operand: test_support::val(1),
            });
        }
        ops.push(AbstractOperation::ReturnUnit {
            psi_edge: test_support::edge(1),
            cleanup_actions: Vec::new(),
        });
        let mut function =
            test_support::function_with_body(params, vec![test_support::entry(1, ops)]);
        function.place_facts = place_facts;
        function
    };

    // Negative: tiny 1-block cold fallback with a 64 KiB local buffer must NOT inline
    // under either `FullAcyclic` or `SimdLeavesOnly`.
    let fallback_64k = make_callee(
        Vec::new(),
        vec![make_place_fact(1, buf_ty, 65_536, false)],
        true,
    );
    let mut facts = CalleeInlineFacts::default();
    assert!(!facts.within_budget(&fallback_64k, 1, InlineMode::FullAcyclic, 4, 0));
    assert!(!facts.within_budget(&fallback_64k, 1, InlineMode::SimdLeavesOnly, 4, 0));
    assert_eq!(facts.local_frame_bytes(&fallback_64k), 65_536);

    // Boundary: 4096 B passes, 4097 B fails.
    let at_limit = make_callee(
        Vec::new(),
        vec![make_place_fact(1, buf_ty, 4_096, false)],
        false,
    );
    assert!(CalleeInlineFacts::default().within_budget(
        &at_limit,
        1,
        InlineMode::FullAcyclic,
        4,
        0
    ));
    let over_limit = make_callee(
        Vec::new(),
        vec![make_place_fact(1, buf_ty, 4_097, false)],
        false,
    );
    assert!(!CalleeInlineFacts::default().within_budget(
        &over_limit,
        1,
        InlineMode::FullAcyclic,
        4,
        0
    ));

    // Positive: a 64 KiB borrowed parameter does NOT count as callee local frame growth.
    let mut borrowed_param = test_support::parameter_at(10, buf_ty);
    borrowed_param.access = StructuralAccess::SharedBorrow;
    let borrows_large = make_callee(
        vec![borrowed_param],
        vec![
            make_place_fact(10, buf_ty, 65_536, true),
            make_place_fact(11, u32_ty, 64, false),
        ],
        false,
    );
    let mut borrow_facts = CalleeInlineFacts::default();
    assert_eq!(borrow_facts.local_frame_bytes(&borrows_large), 64);
    assert!(borrow_facts.within_budget(&borrows_large, 1, InlineMode::FullAcyclic, 4, 0));
}

#[test]
fn call_site_rejects_linear_local_substituted_into_mutable_block_parameter_binding() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let u32_ty = test_support::ty(1);
    let record_ty = test_support::ty(2);
    let types = vec![
        primitive_decl(
            &mut names,
            u32_ty,
            semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
        ),
        StructuralTypeDeclaration {
            id: record_ty,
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

    let mut param = test_support::parameter_at(1, record_ty);
    param.access = StructuralAccess::MutableBorrow;
    let mut loop_param = test_support::parameter_at(2, record_ty);
    loop_param.access = StructuralAccess::MutableBorrow;
    let callee = test_support::function_with_body(
        vec![param],
        vec![
            test_support::entry(
                1,
                vec![AbstractOperation::Jump {
                    psi_edge: test_support::edge(1),
                    target: test_support::block_id(2),
                    bindings: Vec::new(),
                    structural_bindings: vec![AbstractStructuralBinding {
                        parameter: loop_param.place,
                        argument: StructuralArgument {
                            place: test_support::place(1),
                            path: Vec::new(),
                            access: StructuralAccess::MutableBorrow,
                        },
                    }],
                    cleanup_actions: Vec::new(),
                }],
            ),
            AbstractBlock {
                block: test_support::block_id(2),
                structural_parameters: vec![loop_param],
                parameters: Vec::new(),
                operations: vec![AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(2),
                    cleanup_actions: Vec::new(),
                }],
            },
        ],
    );

    let arg = StructuralArgument {
        place: test_support::place(50),
        path: Vec::new(),
        access: StructuralAccess::MutableBorrow,
    };
    let make_roots = |multiplicity: terminal_psi::StructuralMultiplicity| {
        let mut roots = DenseIdMap::new();
        roots.insert(
            arg.place,
            StructuralWindowRoot::OwnedResult {
                producer: test_support::op(55),
                result: StructuralOperationResult {
                    place: arg.place,
                    structural_type: record_ty,
                    multiplicity,
                    claims: Vec::new(),
                    qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                },
            },
        );
        roots
    };

    assert!(!call_site_arguments_compatible(
        &callee,
        std::slice::from_ref(&arg),
        None,
        &make_roots(terminal_psi::StructuralMultiplicity::Linear),
        &types,
    ));
    assert!(call_site_arguments_compatible(
        &callee,
        std::slice::from_ref(&arg),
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
    let lanes_ty = test_support::ty(3);
    let table_ty = test_support::ty(4);
    let large_arr_ty = test_support::ty(5);
    let large_table_ty = test_support::ty(6);
    let atomic_ty = test_support::ty(7);
    let atomic_table_ty = test_support::ty(8);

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
            lanes_ty,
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
            table_ty,
            names.intern("LanesTable"),
            StructuralTypeShape::FixedArray {
                element: lanes_ty,
                length: terminal_psi::ArrayExtent::Literal(16),
            },
        ),
        make_plain_decl(
            large_arr_ty,
            names.intern("LargeF32x20"),
            StructuralTypeShape::FixedArray {
                element: f32_ty,
                length: terminal_psi::ArrayExtent::Literal(20),
            },
        ),
        make_plain_decl(
            large_table_ty,
            names.intern("LargeTable"),
            StructuralTypeShape::FixedArray {
                element: large_arr_ty,
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        ),
        make_plain_decl(
            atomic_ty,
            names.intern("AtomicU32"),
            StructuralTypeShape::AtomicCell(
                semantic_vocabulary::AtomicCellType::from_scalar(
                    semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
                )
                .unwrap(),
            ),
        ),
        make_plain_decl(
            atomic_table_ty,
            names.intern("AtomicTable"),
            StructuralTypeShape::FixedArray {
                element: atomic_ty,
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        ),
    ];

    let mut left_param = test_support::parameter_at(1, lanes_ty);
    left_param.access = StructuralAccess::SharedBorrow;
    let mut right_param = test_support::parameter_at(2, lanes_ty);
    right_param.access = StructuralAccess::SharedBorrow;
    let callee = test_support::function_with_body(
        vec![left_param, right_param],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::PackedFloatBinary {
                    psi_operation: test_support::op(1),
                    result: test_support::structural_result(test_support::place(3), f32x4_arr_ty),
                    operation: semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4,
                    left: StructuralArgument {
                        place: test_support::place(1),
                        path: vec![StructuralPathSegment::Field(values_identity)],
                        access: StructuralAccess::SharedBorrow,
                    },
                    right: StructuralArgument {
                        place: test_support::place(2),
                        path: vec![StructuralPathSegment::Field(values_identity)],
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

    let mut caller_table = test_support::parameter_at(10, table_ty);
    caller_table.access = StructuralAccess::SharedBorrow;
    let mut roots = DenseIdMap::new();
    roots.insert(
        test_support::place(10),
        StructuralWindowRoot::Parameter(caller_table.clone()),
    );

    let obligation_alpha = semantic_vocabulary::ObligationId::new(11).unwrap();
    let obligation_beta = semantic_vocabulary::ObligationId::new(12).unwrap();
    let indexed_arg_alpha = StructuralArgument {
        place: test_support::place(10),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(10),
            obligation: obligation_alpha,
        }],
        access: StructuralAccess::SharedBorrow,
    };
    let indexed_arg_beta = StructuralArgument {
        place: test_support::place(10),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(11),
            obligation: obligation_beta,
        }],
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
    let delta = inline_call_site(
        &mut caller,
        0,
        0,
        &callee,
        &mut inline_roots,
        &types,
        &mut alloc,
    );
    assert!(delta.is_some());
    let leaf_copies: Vec<&AbstractOperation> = caller.blocks[0]
        .operations
        .iter()
        .filter(|op| matches!(op, AbstractOperation::StructuralLeafCopy { .. }))
        .collect();
    assert_eq!(leaf_copies.len(), 2);
    assert_eq!(caller.inlined_origins.obligations.len(), 2);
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
        inline_call_site(
            &mut caller_dup,
            0,
            0,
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
    let mut addr_callee = callee.clone();
    addr_callee.blocks[0].operations.insert(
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
        &addr_callee,
        &[indexed_arg_alpha.clone(), indexed_arg_beta.clone()],
        Some(terminal_psi::StructuralMultiplicity::Unrestricted),
        &roots,
        &types,
    ));

    // Negative 2 (fail-closed): aggregates larger than 64 bytes are not materialized.
    let mut large_param = test_support::parameter_at(1, large_arr_ty);
    large_param.access = StructuralAccess::SharedBorrow;
    let large_callee = test_support::function_with_body(
        vec![large_param],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::MoveStructuralValue {
                    psi_operation: test_support::op(1),
                    result: test_support::structural_result(test_support::place(2), large_arr_ty),
                    source: StructuralArgument {
                        place: test_support::place(1),
                        path: Vec::new(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    package_storage_type: None,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let mut large_caller = test_support::parameter_at(30, large_table_ty);
    large_caller.access = StructuralAccess::SharedBorrow;
    let mut large_roots = DenseIdMap::new();
    large_roots.insert(
        test_support::place(30),
        StructuralWindowRoot::Parameter(large_caller),
    );
    let large_arg = StructuralArgument {
        place: test_support::place(30),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(10),
            obligation: obligation_alpha,
        }],
        access: StructuralAccess::SharedBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &large_callee,
        &[large_arg],
        None,
        &large_roots,
        &types,
    ));

    // Negative 3 (fail-closed): write-only caller root must not materialize a read copy.
    let mut write_only_table = test_support::parameter_at(10, table_ty);
    write_only_table.access = StructuralAccess::WriteOnlyBorrow;
    let mut write_only_roots = DenseIdMap::new();
    write_only_roots.insert(
        test_support::place(10),
        StructuralWindowRoot::Parameter(write_only_table),
    );
    assert!(!call_site_arguments_compatible(
        &callee,
        &[indexed_arg_alpha, indexed_arg_beta],
        Some(terminal_psi::StructuralMultiplicity::Unrestricted),
        &write_only_roots,
        &types,
    ));

    // Negative 4 (fail-closed): non-plain atomic cell types must never be copied.
    let mut atomic_param = test_support::parameter_at(1, atomic_ty);
    atomic_param.access = StructuralAccess::SharedBorrow;
    let atomic_callee = test_support::function_with_body(
        vec![atomic_param],
        vec![test_support::entry(
            1,
            vec![
                AbstractOperation::MoveStructuralValue {
                    psi_operation: test_support::op(1),
                    result: test_support::structural_result(test_support::place(2), atomic_ty),
                    source: StructuralArgument {
                        place: test_support::place(1),
                        path: Vec::new(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    package_storage_type: None,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: test_support::edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let mut atomic_caller = test_support::parameter_at(40, atomic_table_ty);
    atomic_caller.access = StructuralAccess::SharedBorrow;
    let mut atomic_roots = DenseIdMap::new();
    atomic_roots.insert(
        test_support::place(40),
        StructuralWindowRoot::Parameter(atomic_caller),
    );
    let atomic_arg = StructuralArgument {
        place: test_support::place(40),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: test_support::val(10),
            obligation: obligation_alpha,
        }],
        access: StructuralAccess::SharedBorrow,
    };
    assert!(!call_site_arguments_compatible(
        &atomic_callee,
        &[atomic_arg],
        None,
        &atomic_roots,
        &types,
    ));
}

#[test]
fn callee_containing_borrow_at_is_refused_from_abstract_inlining() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let elem_ty = test_support::ty(1);
    let ref_ty = test_support::ty(2);
    let types = vec![
        primitive_decl(
            &mut names,
            elem_ty,
            semantic_vocabulary::ScalarType::Integer(test_support::u32_type()),
        ),
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: ref_ty,
            identity: names.intern("ref_u32"),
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
                referent: elem_ty,
            },
        },
    ];

    let plain_callee = test_support::function_with_body(
        Vec::new(),
        vec![test_support::entry(
            1,
            vec![AbstractOperation::ReturnUnit {
                psi_edge: test_support::edge(1),
                cleanup_actions: Vec::new(),
            }],
        )],
    );
    assert!(
        compatibility::callee_is_sound_to_inline_with_optional_facts(&plain_callee, None, &types)
    );

    for element_count in [None, Some(test_support::val(2))] {
        let borrow_callee = test_support::function_with_body(
            Vec::new(),
            vec![test_support::entry(
                1,
                vec![
                    AbstractOperation::BorrowAt {
                        psi_operation: test_support::op(1),
                        result: test_support::structural_result(test_support::place(2), ref_ty),
                        address: test_support::val(1),
                        element_count,
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: test_support::edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        );
        assert!(
            !compatibility::callee_is_sound_to_inline_with_optional_facts(
                &borrow_callee,
                None,
                &types
            ),
            "BorrowAt(element_count={element_count:?}) must block abstract inlining because native_roots are keyed on un-inlined machine operations"
        );
    }
}

#[test]
fn call_site_reference_establishment_requires_unprojected_matching_root_type() {
    let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
    let u8_ty = test_support::ty(1);
    let record_ty = test_support::ty(2);
    let ref_record_ty = test_support::ty(3);
    let bytes_ty = test_support::ty(4);
    let ref_bytes_ty = test_support::ty(5);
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
            id: record_ty,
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
            id: ref_record_ty,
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
                referent: record_ty,
            },
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: bytes_ty,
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
            id: ref_bytes_ty,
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
                referent: bytes_ty,
            },
        },
    ];

    let mut param = test_support::parameter_at(1, record_ty);
    param.access = StructuralAccess::SharedBorrow;
    let source = StructuralArgument {
        place: test_support::place(1),
        path: Vec::new(),
        access: StructuralAccess::SharedBorrow,
    };
    let make_callee = |op: AbstractOperation| {
        test_support::function_with_body(
            vec![param.clone()],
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
        result: test_support::structural_result(test_support::place(2), ref_bytes_ty),
        source: source.clone(),
        storage: Some(terminal_psi::ReferenceStorageView {
            byte_offset: test_support::val(1),
            stored_scalar: None,
            window_end: None,
        }),
    });
    let plain_ref_callee = make_callee(AbstractOperation::EstablishReference {
        psi_operation: test_support::op(1),
        result: test_support::structural_result(test_support::place(2), ref_record_ty),
        source: source.clone(),
        storage: None,
    });
    let upgrade_callee = make_callee(AbstractOperation::UpgradeMutability {
        psi_operation: test_support::op(1),
        result: test_support::structural_result(test_support::place(2), ref_record_ty),
        source,
    });

    let mut direct_caller = test_support::parameter_at(10, record_ty);
    direct_caller.access = StructuralAccess::SharedBorrow;
    let mut ref_caller = test_support::parameter_at(11, ref_record_ty);
    ref_caller.access = StructuralAccess::Owned;
    let mut roots = DenseIdMap::new();
    roots.insert(
        test_support::place(10),
        StructuralWindowRoot::Parameter(direct_caller),
    );
    roots.insert(
        test_support::place(11),
        StructuralWindowRoot::Parameter(ref_caller),
    );

    let direct_arg = StructuralArgument {
        place: test_support::place(10),
        path: Vec::new(),
        access: StructuralAccess::SharedBorrow,
    };
    let projected_referent_arg = StructuralArgument {
        place: test_support::place(11),
        path: vec![StructuralPathSegment::Referent],
        access: StructuralAccess::SharedBorrow,
    };
    let mismatched_root_arg = StructuralArgument {
        place: test_support::place(11),
        path: Vec::new(),
        access: StructuralAccess::SharedBorrow,
    };

    for callee in [&establish_ref_callee, &plain_ref_callee, &upgrade_callee] {
        assert!(call_site_arguments_compatible(
            callee,
            std::slice::from_ref(&direct_arg),
            None,
            &roots,
            &types,
        ));
        assert!(!call_site_arguments_compatible(
            callee,
            std::slice::from_ref(&projected_referent_arg),
            None,
            &roots,
            &types,
        ));
        assert!(!call_site_arguments_compatible(
            callee,
            std::slice::from_ref(&mismatched_root_arg),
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
                    scalar_type: ScalarType::Boolean,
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
}
