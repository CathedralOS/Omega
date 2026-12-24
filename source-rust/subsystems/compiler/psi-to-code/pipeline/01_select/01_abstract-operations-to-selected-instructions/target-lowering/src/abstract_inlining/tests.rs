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
        no_code_affine_cleanup: true,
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
        no_code_affine_cleanup: true,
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
