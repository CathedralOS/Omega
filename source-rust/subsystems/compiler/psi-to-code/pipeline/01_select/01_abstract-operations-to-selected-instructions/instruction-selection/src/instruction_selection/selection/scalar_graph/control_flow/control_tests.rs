// Unit tests for block terminator lowering, successor edge transport, and branch-suffix planning.

use super::{BooleanGuard, BooleanGuards, branch_suffix_start};
use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
use crate::instruction_selection::selection::value_transport;
use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
use legalized_operations::*;
use operation_operands::values::ValueBinding;
use semantic_vocabulary::{
    BlockId, ClosedScalarType, EdgeId, IntegerSign, IntegerType, MachineId, OperationId,
    ScalarType, ValueId,
};
use target_lowering::test_support::HOST;

#[test]
fn branch_suffix_start_fuses_compare_when_successor_binding_is_unused() {
    let i64_ty = ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap(),
    );
    let bool_type = ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    let v_lhs = ValueId::new(1).unwrap();
    let v_rhs = ValueId::new(2).unwrap();
    let v_cond = ValueId::new(3).unwrap();
    let v_param = ValueId::new(4).unwrap();
    let effect = operation_evidence::provenance::EffectLink {
        input: 0,
        output: 0,
    };
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![],
            result: None,
        },
    )
    .unwrap();
    let make_block =
        |unused_binding_target_used: bool| crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(1).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: v_cond,
                    scalar_type: bool_type,
                    definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    },
                }),
                kind: LegalizedScalarInstructionKind::Compare {
                    predicate: LegalizedScalarComparison::LessOrEqual,
                    operand_type: i64_ty,
                    right_operand_type: i64_ty,
                    left: v_lhs,
                    right: v_rhs,
                },
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond,
                when_true: LegalizedScalarSuccessor {
                    edge: EdgeId::new(1).unwrap(),
                    target: BlockId::new(2).unwrap(),
                    bindings: vec![ValueBinding {
                        parameter: v_param,
                        argument: v_cond,
                        scalar_type: ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    }],
                    structural_bindings: vec![],
                    work: vec![].into(),
                    cleanup_calls: vec![].into(),
                },
                when_false: LegalizedScalarSuccessor {
                    edge: EdgeId::new(2).unwrap(),
                    target: BlockId::new(3).unwrap(),
                    bindings: if unused_binding_target_used {
                        vec![ValueBinding {
                            parameter: v_param,
                            argument: v_lhs,
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Signed, 64).unwrap(),
                            ),
                        }]
                    } else {
                        vec![]
                    },
                    structural_bindings: vec![],
                    work: vec![].into(),
                    cleanup_calls: vec![].into(),
                },
                effect,
                ownership: vec![].into(),
            },
        };
    let block = make_block(false);
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: vec![],
        entry_block: BlockId::new(1).unwrap(),
        structural: None,
        blocks: vec![block.clone()],
    };
    let geometry = NativeGeometry::new(&[], HOST()).unwrap();
    let fixture = crate::test_support::fixture_slab(function.clone());
    let source = NativeFunction::new(&fixture, &geometry);

    // Positive: `v_param` is unused in the join block, so `Compare(LessOrEqual)` fuses into the branch suffix.
    assert_eq!(
        branch_suffix_start(&source, &source.blocks[0], |_| false),
        0
    );

    // Positive (short-circuit): `v_param` is required, and `v_cond` is only forwarded as a
    // `Boolean` binding on `when_true`, so Stage 05 materializes `1` on that edge and fuses `Compare`.
    assert_eq!(
        branch_suffix_start(&source, &source.blocks[0], |value_id| value_id == v_param),
        0
    );

    // Negative: when another block reads `v_cond` directly outside the conditional edge bindings,
    // `Compare` must materialize the boolean value first.
    let mut with_external_use = function.clone();
    with_external_use
        .blocks
        .push(crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(2).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![LegalizedScalarInstruction {
                operation: OperationId::new(2).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: ValueId::new(5).unwrap(),
                    scalar_type: bool_type,
                    definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    },
                }),
                kind: LegalizedScalarInstructionKind::BooleanNot { operand: v_cond },
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(3).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: ValueId::new(5).unwrap(),
                    scalar_type: bool_type,
                },
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }),
        });
    let fixture = crate::test_support::fixture_slab(with_external_use.clone());
    let external_source = NativeFunction::new(&fixture, &geometry);
    let v_ext = ValueId::new(5).unwrap();
    assert_eq!(
        branch_suffix_start(
            &external_source,
            &external_source.blocks[0],
            |value_id| value_id == v_param || value_id == v_ext
        ),
        1
    );
}

#[test]
fn branch_suffix_start_fuses_compare_when_false_branch_boolean_not_is_dead() {
    let i64_ty = ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap(),
    );
    let bool_type = ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    let v_lhs = ValueId::new(1).unwrap();
    let v_rhs = ValueId::new(2).unwrap();
    let v_cond = ValueId::new(3).unwrap();
    let v_not = ValueId::new(4).unwrap();
    let effect = operation_evidence::provenance::EffectLink {
        input: 0,
        output: 0,
    };
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![],
            result: None,
        },
    )
    .unwrap();
    let build = |return_not: bool| {
        let entry = crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(1).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: v_cond,
                    scalar_type: bool_type,
                    definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    },
                }),
                kind: LegalizedScalarInstructionKind::Compare {
                    predicate: LegalizedScalarComparison::LessThan,
                    operand_type: i64_ty,
                    right_operand_type: i64_ty,
                    left: v_lhs,
                    right: v_rhs,
                },
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond,
                when_true: LegalizedScalarSuccessor {
                    target: BlockId::new(2).unwrap(),
                    edge: EdgeId::new(1).unwrap(),
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![].into(),
                    cleanup_calls: vec![].into(),
                },
                when_false: LegalizedScalarSuccessor {
                    target: BlockId::new(3).unwrap(),
                    edge: EdgeId::new(2).unwrap(),
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![].into(),
                    cleanup_calls: vec![].into(),
                },
                effect,
                ownership: vec![].into(),
            },
        };
        let true_block = crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(2).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(3).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: v_lhs,
                    scalar_type: i64_ty,
                },
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }),
        };
        let false_block = crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(3).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![LegalizedScalarInstruction {
                operation: OperationId::new(2).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: v_not,
                    scalar_type: bool_type,
                    definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                        block: BlockId::new(3).unwrap(),
                        node: 0,
                    },
                }),
                kind: LegalizedScalarInstructionKind::BooleanNot { operand: v_cond },
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(4).unwrap(),
                value: if return_not {
                    LegalizedScalarReturnValue::Value {
                        value: v_not,
                        scalar_type: bool_type,
                    }
                } else {
                    LegalizedScalarReturnValue::Value {
                        value: v_rhs,
                        scalar_type: i64_ty,
                    }
                },
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }),
        };
        crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: vec![],
            entry_block: BlockId::new(1).unwrap(),
            structural: None,
            blocks: vec![entry, true_block, false_block],
        }
    };

    let geometry = NativeGeometry::new(&[], HOST()).unwrap();
    // Positive: dead `BooleanNot(v_cond)` in the false block is not required and does not block branch fusion.
    let dead_fn = build(false);
    let dead_req = value_transport::required_values(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(dead_fn.clone()),
        ),
        &[],
        Default::default(),
    );
    assert!(!dead_req.contains(&v_not));
    let fixture = crate::test_support::fixture_slab(dead_fn.clone());
    let dead_src = NativeFunction::new(&fixture, &geometry);
    assert_eq!(
        branch_suffix_start(
            &dead_src,
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(dead_fn.clone())
            )
            .blocks[0],
            |value_id| dead_req.contains(&value_id)
        ),
        0
    );

    // Negative: live `BooleanNot(v_cond)` returned by the false block keeps `v_cond` materialized.
    let live_fn = build(true);
    let live_req = value_transport::required_values(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(live_fn.clone()),
        ),
        &[],
        Default::default(),
    );
    assert!(live_req.contains(&v_not));
    let fixture = crate::test_support::fixture_slab(live_fn.clone());
    let live_src = NativeFunction::new(&fixture, &geometry);
    assert_eq!(
        branch_suffix_start(
            &live_src,
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(live_fn.clone())
            )
            .blocks[0],
            |value_id| live_req.contains(&value_id)
        ),
        1
    );
}

#[test]
fn full_context_privilege_exit_selects_register_block_pointer_and_read_access_on_x86_64() {
    use crate::instruction_selection::selection::construction::scalar_graph::structural::access_lifecycles::tests::with_builder;
    use calling_conventions::{ValueLocation, ValuePlacement, ValueShape};
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, PlaceId, ServiceId, StructuralPlaceKind,
        StructuralTypeId,
    };
    use structural_storage::structural_type_catalog::StructuralTypeCatalog;
    use target::NativeTarget;
    use target_vocabulary::TargetStructuralParameter;
    use terminal_psi::{
        ArrayExtent, PrivilegeExitKind, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u64_closed =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let element_type = StructuralTypeId::new(1).unwrap();
    let registers_type = StructuralTypeId::new(2).unwrap();
    let types = vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: element_type,
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: registers_type,
            identity: TerminalIdentityIndex(2),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::FixedArray {
                element: element_type,
                length: ArrayExtent::Literal(15),
            },
        },
    ];
    let regs_place = PlaceId::new(1).unwrap();
    let edge = EdgeId::new(1).unwrap();
    let make_function = |kind: PrivilegeExitKind, with_regs: bool| {
        let operands: Vec<ValueId> = (1..=kind.input_count() as u64)
            .map(|raw_id| ValueId::new(raw_id).unwrap())
            .collect();
        let block = crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(1).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![],
            terminator: LegalizedScalarTerminator::PrivilegeExit {
                psi_edge: edge,
                machine_control: ServiceId::new(1).unwrap(),
                interrupt_control: ServiceId::new(2).unwrap(),
                kind,
                operands: operands.into(),
                restored_registers: with_regs.then(|| LegalizedPrivilegeExitRegisters {
                    source: regs_place,
                    access: StructuralAccess::SharedBorrow,
                    path: vec![].into(),
                    indices: vec![].into(),
                }),
                work: vec![].into(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: vec![].into(),
            },
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::linux_x64()),
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap();
        let semantic_parameter = StructuralParameterDeclaration {
            place: regs_place,
            position: 0,
            structural_type: registers_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: Vec::new().into(),
        };
        let shape = ValueShape::integer(8, 8);
        let target_parameter = TargetStructuralParameter {
            place: regs_place,
            structural_type: registers_type,
            access: StructuralAccess::SharedBorrow,
            multiplicity: StructuralMultiplicity::Unrestricted,
            projected_qualifications: vec![].into(),
            shape,
            placement: ValuePlacement {
                shape,
                locations: vec![ValueLocation::stack(0, 0, 8, 8)],
            },
        };
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: vec![],
            entry_block: BlockId::new(1).unwrap(),
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: StructuralTypeCatalog::new(types.clone(), vec![]),
                parameters: std::sync::Arc::from([LegalizedCallUnitParameter {
                    semantic: semantic_parameter,
                    target: target_parameter,
                }]),
                structural_places: std::sync::Arc::from([StructuralPlaceDeclaration {
                    id: regs_place,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                }]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![block.clone()],
        };
        (function, block)
    };

    let x64_env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let arm_env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();

    for kind in [
        PrivilegeExitKind::InterruptReturnFullContext,
        PrivilegeExitKind::SystemReturnFullContext,
    ] {
        let (function, _) = make_function(kind, true);
        let geometry = NativeGeometry::new(&types, NativeTarget::linux_x64()).unwrap();
        let fixture = crate::test_support::fixture_slab(function.clone());
        let source = NativeFunction::new(&fixture, &geometry);
        with_builder(NativeTarget::linux_x64(), |builder, _| {
            let mut expected_regs = Vec::new();
            for raw_id in 1..=kind.input_count() as u64 {
                let value_id = ValueId::new(raw_id).unwrap();
                let site = ValueDefinitionSite::FunctionParameter(raw_id as u32);
                let register = builder.register(value_id, site, u64_closed).unwrap();
                builder
                    .definitions
                    .push((value_id, register, site, u64_closed));
                expected_regs.push(register);
            }
            let ptr_val = ValueId::new(99).unwrap();
            let pointer_register = builder
                .register(
                    ptr_val,
                    ValueDefinitionSite::FunctionParameter(0),
                    u64_closed,
                )
                .unwrap();
            builder
                .transport
                .pointers
                .push((regs_place, pointer_register));
            expected_regs.push(pointer_register);

            let selected = super::build(
                &super::BranchPlan::default(),
                0,
                &source,
                &source.blocks[0],
                &[],
                builder,
                &x64_env,
            )
            .unwrap();
            let selected_instructions::SelectedTerminator::PrivilegeExit {
                instruction,
                kind: selected_kind,
                ..
            } = selected
            else {
                panic!("expected SelectedTerminator::PrivilegeExit");
            };
            assert_eq!(selected_kind, kind);
            assert_eq!(
                instruction.kind,
                selected_instructions::SelectedInstructionKind::RegisterAccess {
                    operation: terminal_psi::RegisterOperation::PrivilegeExit(kind),
                }
            );
            let actual_regs: Vec<_> = instruction
                .operands
                .iter()
                .map(|operand| operand.virtual_register)
                .collect();
            assert_eq!(actual_regs.len(), kind.input_count() + 1);
            assert_eq!(
                &actual_regs[..kind.input_count()],
                &expected_regs[..kind.input_count()]
            );
            let registers_pointer_register = *actual_regs.last().unwrap();
            assert!(
                registers_pointer_register == pointer_register
                    || builder.instructions.iter().any(|inst| {
                        inst.kind == selected_instructions::SelectedInstructionKind::CopyI64
                            && inst.operands[0].virtual_register == pointer_register
                            && inst.operands[1].virtual_register == registers_pointer_register
                    })
            );
            assert_eq!(builder.transport.memory.len(), 1);
            assert_eq!(builder.transport.memory[0].place, regs_place);
            assert_eq!(builder.transport.memory[0].byte_count, 120);
            assert_eq!(
                builder.transport.memory[0].role,
                selected_instructions::SelectedMemoryAccessRole::ReadPlace
            );
        });

        // Negative: AArch64 refuses x86-64 full-context privilege exits.
        let arm_geometry = NativeGeometry::new(&types, NativeTarget::linux_arm64()).unwrap();
        let fixture = crate::test_support::fixture_slab(function.clone());
        let arm_source = NativeFunction::new(&fixture, &arm_geometry);
        with_builder(NativeTarget::linux_arm64(), |builder, _| {
            for raw_id in 1..=kind.input_count() as u64 {
                let value_id = ValueId::new(raw_id).unwrap();
                let site = ValueDefinitionSite::FunctionParameter(raw_id as u32);
                let register = builder.register(value_id, site, u64_closed).unwrap();
                builder
                    .definitions
                    .push((value_id, register, site, u64_closed));
            }
            let pointer_register = builder
                .register(
                    ValueId::new(99).unwrap(),
                    ValueDefinitionSite::FunctionParameter(0),
                    u64_closed,
                )
                .unwrap();
            builder
                .transport
                .pointers
                .push((regs_place, pointer_register));
            assert!(
                super::build(
                    &super::BranchPlan::default(),
                    0,
                    &arm_source,
                    &arm_source.blocks[0],
                    &[],
                    builder,
                    &arm_env
                )
                .is_err()
            );
        });
    }

    // Negative: full-context exit missing its register-block borrow is refused.
    let (missing_fn, _) = make_function(PrivilegeExitKind::SystemReturnFullContext, false);
    let geometry = NativeGeometry::new(&types, NativeTarget::linux_x64()).unwrap();
    let fixture = crate::test_support::fixture_slab(missing_fn.clone());
    let source = NativeFunction::new(&fixture, &geometry);
    with_builder(NativeTarget::linux_x64(), |builder, _| {
        for raw_id in 1..=3u64 {
            let value_id = ValueId::new(raw_id).unwrap();
            let site = ValueDefinitionSite::FunctionParameter(raw_id as u32);
            let register = builder.register(value_id, site, u64_closed).unwrap();
            builder
                .definitions
                .push((value_id, register, site, u64_closed));
        }
        assert!(
            super::build(
                &super::BranchPlan::default(),
                0,
                &source,
                &source.blocks[0],
                &[],
                builder,
                &x64_env
            )
            .is_err()
        );
    });
}

#[test]
fn exact_control_hardware_entry_binds_activation_base_frame_and_skips_unused_linear_ack() {
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use calling_conventions::{
        CallSignature, CallingPolicy, ValuePlacement, ValueShape, evaluate_call_plan,
    };
    use legalized_operations::{
        LegalizedCallUnitParameter, LegalizedScalarTerminator, LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use selected_instructions::{FrameStorageSlotId, SelectedInstructionKind};
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, PlaceId, ScalarType, ServiceId,
        StructuralPlaceKind, StructuralTypeId, ValueId,
    };
    use structural_storage::structural_type_catalog::StructuralTypeCatalog;
    use target::NativeTarget;
    use target_vocabulary::TargetStructuralParameter;
    use terminal_psi::{
        ArrayExtent, AssemblyHardwareEntry, PrivilegeExitKind, StructuralAccess,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let element_type = StructuralTypeId::new(1).unwrap();
    let frame5_ty = StructuralTypeId::new(2).unwrap();
    let frame6_ty = StructuralTypeId::new(3).unwrap();
    let ack_type = StructuralTypeId::new(4).unwrap();
    let types = vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: element_type,
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: frame5_ty,
            identity: TerminalIdentityIndex(2),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::FixedArray {
                element: element_type,
                length: ArrayExtent::Literal(5),
            },
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: frame6_ty,
            identity: TerminalIdentityIndex(3),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::FixedArray {
                element: element_type,
                length: ArrayExtent::Literal(6),
            },
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: ack_type,
            identity: TerminalIdentityIndex(4),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Linear,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Opaque,
        },
    ];

    let frame_place = PlaceId::new(1).unwrap();
    let ack_place = PlaceId::new(2).unwrap();
    let make_fn = |frame_ty: StructuralTypeId, frame_bytes: u32, with_ack: bool| {
        let block = crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(1).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![],
            terminator: LegalizedScalarTerminator::PrivilegeExit {
                psi_edge: EdgeId::new(1).unwrap(),
                machine_control: ServiceId::new(1).unwrap(),
                interrupt_control: ServiceId::new(2).unwrap(),
                kind: PrivilegeExitKind::InterruptReturnFullContext,
                operands: (1..=5)
                    .map(|raw_id| ValueId::new(raw_id).unwrap())
                    .collect(),
                restored_registers: Some(legalized_operations::LegalizedPrivilegeExitRegisters {
                    source: frame_place,
                    access: StructuralAccess::SharedBorrow,
                    path: vec![].into(),
                    indices: vec![].into(),
                }),
                work: vec![].into(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: vec![].into(),
            },
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::linux_x64()),
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap();
        let frame_shape = ValueShape::borrowed_reference(frame_bytes, 8);
        let mut parameters = vec![LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place: frame_place,
                position: 0,
                structural_type: frame_ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: vec![].into(),
                projected_qualifications: vec![].into(),
                additional_input_qualifications: Vec::new().into(),
            },
            target: TargetStructuralParameter {
                place: frame_place,
                structural_type: frame_ty,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                projected_qualifications: vec![].into(),
                shape: frame_shape,
                placement: ValuePlacement {
                    shape: frame_shape,
                    locations: vec![],
                },
            },
        }];
        let mut places = vec![StructuralPlaceDeclaration {
            id: frame_place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        }];
        if with_ack {
            let ack_shape = ValueShape::integer(0, 1);
            parameters.push(LegalizedCallUnitParameter {
                semantic: StructuralParameterDeclaration {
                    place: ack_place,
                    position: 1,
                    structural_type: ack_type,
                    multiplicity: StructuralMultiplicity::Linear,
                    access: StructuralAccess::Owned,
                    qualifications: vec![].into(),
                    projected_qualifications: vec![].into(),
                    additional_input_qualifications: Vec::new().into(),
                },
                target: TargetStructuralParameter {
                    place: ack_place,
                    structural_type: ack_type,
                    access: StructuralAccess::Owned,
                    multiplicity: StructuralMultiplicity::Linear,
                    projected_qualifications: vec![].into(),
                    shape: ack_shape,
                    placement: ValuePlacement {
                        shape: ack_shape,
                        locations: vec![],
                    },
                },
            });
            places.push(StructuralPlaceDeclaration {
                id: ack_place,
                kind: StructuralPlaceKind::Parameter { position: 1 },
            });
        }
        crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: vec![],
            entry_block: BlockId::new(1).unwrap(),
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: StructuralTypeCatalog::new(types.clone(), vec![]),
                parameters: parameters.into(),
                structural_places: places.into(),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![block],
        }
    };

    let x64_env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let arm_env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();

    for (entry, frame_ty, bytes, with_ack) in [
        (
            AssemblyHardwareEntry::IdtNoErrorCode,
            frame5_ty,
            40u32,
            true,
        ),
        (AssemblyHardwareEntry::IdtErrorCode, frame6_ty, 48u32, false),
    ] {
        let function = make_fn(frame_ty, bytes, with_ack);
        let geometry = NativeGeometry::new(&types, NativeTarget::linux_x64()).unwrap();
        let fixture = crate::test_support::fixture_slab(function.clone());
        let source = NativeFunction::new(&fixture, &geometry);
        with_builder(NativeTarget::linux_x64(), |builder, _| {
            crate::instruction_selection::selection::structural::entry(
                0,
                &source,
                Some(entry),
                &x64_env,
                builder,
            )
            .unwrap();
            assert!(builder.transport.local_slots.is_empty());
            assert_eq!(builder.transport.pointers.len(), 1);
            assert_eq!(builder.transport.pointers[0].0, frame_place);
            assert_eq!(builder.instructions.len(), 1);
            assert_eq!(
                builder.instructions[0].kind,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::ActivationBase.into(),
                    byte_offset: 0,
                }
            );
        });

        // Negative: ARM64 refuses x86-64 exact-control hardware entries.
        let arm_geometry = NativeGeometry::new(&types, NativeTarget::linux_arm64()).unwrap();
        let fixture = crate::test_support::fixture_slab(function.clone());
        let arm_source = NativeFunction::new(&fixture, &arm_geometry);
        with_builder(NativeTarget::linux_arm64(), |builder, _| {
            assert!(
                crate::instruction_selection::selection::structural::entry(
                    0,
                    &arm_source,
                    Some(entry),
                    &arm_env,
                    builder,
                )
                .is_err()
            );
        });
    }

    // Negative: 6-qword IDT arrival with a 5-qword (40-byte) frame rejects.
    let bad_function = make_fn(frame5_ty, 40, false);
    let geometry = NativeGeometry::new(&types, NativeTarget::linux_x64()).unwrap();
    let fixture = crate::test_support::fixture_slab(bad_function.clone());
    let source = NativeFunction::new(&fixture, &geometry);
    with_builder(NativeTarget::linux_x64(), |builder, _| {
        assert!(
            crate::instruction_selection::selection::structural::entry(
                0,
                &source,
                Some(AssemblyHardwareEntry::IdtErrorCode),
                &x64_env,
                builder,
            )
            .is_err()
        );
    });
}

#[test]
fn branch_suffix_start_with_float_fuses_strict_and_eq_only_on_aarch64() {
    use selected_instructions::IeeeFloatArithmeticOperation as FloatOp;
    use semantic_vocabulary::{
        BoundaryMachineId, IeeeFloatComparisonOperation as Rel, IeeeFloatFormat,
    };
    use target::NativeTarget;
    use target_vocabulary::NearestIeeeFloatArithmeticRealization;

    let v_lhs = ValueId::new(1).unwrap();
    let v_rhs = ValueId::new(2).unwrap();
    let v_cond = ValueId::new(3).unwrap();
    let effect = operation_evidence::provenance::EffectLink {
        input: 0,
        output: 0,
    };
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let block_3 = BlockId::new(3).unwrap();
    let make_block = |cmp: Rel| crate::test_support::fixtures::BlockFixture {
        id: block_1,
        parameters: vec![],
        structural_parameters: Default::default(),
        instructions: vec![LegalizedScalarInstruction {
            operation: OperationId::new(1).unwrap(),
            result: Some(LegalizedValueDefinition {
                value: v_cond,
                definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: block_1,
                    node: 0,
                },
                scalar_type: ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            }),
            kind: LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
                boundary: BoundaryMachineId::new(1).unwrap(),
                realization: NearestIeeeFloatArithmeticRealization {
                    operation: FloatOp::Compare(cmp),
                    format: IeeeFloatFormat::Binary64,
                    x86_scalar_fma: None,
                },
                arguments: vec![v_lhs, v_rhs].into(),
            },
            work: vec![].into(),
            effect,
            ownership: vec![].into(),
        }],
        terminator: LegalizedScalarTerminator::Conditional {
            condition: v_cond,
            when_true: LegalizedScalarSuccessor {
                edge: EdgeId::new(1).unwrap(),
                target: block_2,
                bindings: vec![],
                work: vec![].into(),
                structural_bindings: vec![],
                cleanup_calls: vec![].into(),
            },
            when_false: LegalizedScalarSuccessor {
                edge: EdgeId::new(2).unwrap(),
                target: block_3,
                bindings: vec![],
                work: vec![].into(),
                structural_bindings: vec![],
                cleanup_calls: vec![].into(),
            },
            effect,
            ownership: vec![].into(),
        },
    };
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::macos_arm64()),
        &CallSignature {
            parameters: vec![],
            result: None,
        },
    )
    .unwrap();
    let geometry = NativeGeometry::new(&[], NativeTarget::macos_arm64()).unwrap();
    let run = |cmp: Rel, target: Option<NativeTarget>| {
        let block = make_block(cmp);
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: vec![],
            entry_block: block_1,
            structural: None,
            blocks: vec![block],
        };
        let fixture = crate::test_support::fixture_slab(function.clone());
        let source = NativeFunction::new(&fixture, &geometry);
        super::plan_branch(
            &BooleanGuards::analyze(&source),
            &source,
            &source.blocks[0],
            target,
            |_| true,
            &mut Vec::new(),
        )
        .start
    };
    let arm = Some(NativeTarget::macos_arm64());
    assert_eq!(run(Rel::Less, arm), 0);
    assert_eq!(run(Rel::Greater, arm), 0);
    assert_eq!(run(Rel::LessOrEqual, arm), 0);
    assert_eq!(run(Rel::GreaterOrEqual, arm), 0);
    assert_eq!(run(Rel::Equal, arm), 0);
    assert_eq!(run(Rel::NotEqual, arm), 0);
    let x64 = Some(NativeTarget::windows_x64());
    assert_eq!(run(Rel::Less, x64), 0);
    assert_eq!(run(Rel::Greater, x64), 0);
    assert_eq!(run(Rel::LessOrEqual, x64), 0);
    assert_eq!(run(Rel::GreaterOrEqual, x64), 0);
    // Negative: x86-64 Equal/NotEqual require a parity check for NaN, and disabled target must not fuse.
    assert_eq!(run(Rel::Equal, x64), 1);
    assert_eq!(run(Rel::NotEqual, x64), 1);
    assert_eq!(run(Rel::Less, None), 1);
}

#[test]
fn materialized_branch_compare_reuses_live_flags_on_aarch64_and_x86_64() {
    use super::build;
    use crate::instruction_selection::selection::construction::scalar_graph::arithmetic::{
        boolean_value, integer_arithmetic,
    };
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use selected_instructions::{SelectedInstructionKind, SelectedTerminator};
    use semantic_vocabulary::{ClosedIntegerType, IntegerValue};
    use target::NativeTarget;

    let u64_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let block_3 = BlockId::new(3).unwrap();
    let v_x = ValueId::new(1).unwrap();
    let v_one = ValueId::new(2).unwrap();
    let v_cond = ValueId::new(3).unwrap();
    let effect = EffectLink {
        input: 0,
        output: 0,
    };
    let make_block =
        |predicate: LegalizedScalarComparison| crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions: vec![
                LegalizedScalarInstruction {
                    operation: OperationId::new(1).unwrap(),
                    kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
                    result: Some(LegalizedValueDefinition {
                        value: v_one,
                        definition_site: ValueDefinitionSite::Node {
                            block: block_1,
                            node: 0,
                        },
                        scalar_type: u64_ty,
                    }),
                    work: vec![].into(),
                    effect,
                    ownership: vec![].into(),
                },
                LegalizedScalarInstruction {
                    operation: OperationId::new(2).unwrap(),
                    kind: LegalizedScalarInstructionKind::Compare {
                        predicate,
                        operand_type: u64_ty,
                        right_operand_type: u64_ty,
                        left: v_x,
                        right: v_one,
                    },
                    result: Some(LegalizedValueDefinition {
                        value: v_cond,
                        definition_site: ValueDefinitionSite::Node {
                            block: block_1,
                            node: 1,
                        },
                        scalar_type: ClosedScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    }),
                    work: vec![].into(),
                    effect,
                    ownership: vec![].into(),
                },
            ],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond,
                when_true: LegalizedScalarSuccessor {
                    edge: EdgeId::new(1).unwrap(),
                    target: block_2,
                    bindings: vec![],
                    work: vec![].into(),
                    structural_bindings: vec![],
                    cleanup_calls: vec![].into(),
                },
                when_false: LegalizedScalarSuccessor {
                    edge: EdgeId::new(2).unwrap(),
                    target: block_3,
                    bindings: vec![],
                    work: vec![].into(),
                    structural_bindings: vec![],
                    cleanup_calls: vec![].into(),
                },
                effect,
                ownership: vec![].into(),
            },
        };
    let empty_return = |id: BlockId, edge: u64| crate::test_support::fixtures::BlockFixture {
        id,
        parameters: vec![],
        structural_parameters: Default::default(),
        instructions: vec![],
        terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(edge).unwrap(),
            value: LegalizedScalarReturnValue::Unit,
            work: vec![].into(),
            effect,
            ownership: vec![].into(),
        }),
    };

    let block_le = make_block(LegalizedScalarComparison::LessOrEqual);
    let block_lt = make_block(LegalizedScalarComparison::LessThan);
    let dummy_call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::macos_arm64()),
        &CallSignature {
            parameters: vec![calling_conventions::ValueShape::integer(8, 8)],
            result: None,
        },
    )
    .unwrap();
    let make_dummy_fn = |entry_block: crate::test_support::fixtures::BlockFixture| {
        crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: dummy_call_plan.clone(),
            parameters: vec![],
            entry_block: block_1,
            structural: None,
            blocks: vec![
                entry_block,
                empty_return(block_2, 3),
                empty_return(block_3, 4),
            ],
        }
    };
    let shared = |mut function: crate::test_support::fixtures::FunctionFixture| {
        let LegalizedScalarTerminator::Return(returned) = &mut function.blocks[1].terminator else {
            unreachable!()
        };
        returned.value = LegalizedScalarReturnValue::Value {
            value: v_cond,
            scalar_type: ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        };
        function
    };
    let materialized = |function: crate::test_support::fixtures::FunctionFixture| {
        let slab = crate::test_support::fixture_slab(function);
        let source = legalized_operations::native_geometry::NativeBody::from_slab(&slab);
        super::plan_branch(
            &BooleanGuards::analyze(&source),
            &source,
            &source.blocks[0],
            None,
            |_| true,
            &mut Vec::new(),
        )
        .materialized_compare
    };
    assert_eq!(materialized(make_dummy_fn(block_le.clone())), None);
    assert_eq!(materialized(shared(make_dummy_fn(block_le))), Some(1));
    assert_eq!(materialized(shared(make_dummy_fn(block_lt))), None);

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: vec![calling_conventions::ValueShape::integer(8, 8)],
                result: None,
            },
        )
        .unwrap();
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: vec![legalized_operations::LegalizedScalarParameter {
                value: v_x,
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                scalar_type: u64_ty,
                placement: call_plan.parameters[0].clone(),
            }],
            entry_block: block_1,
            structural: None,
            blocks: vec![
                make_block(LegalizedScalarComparison::LessOrEqual),
                empty_return(block_2, 3),
                empty_return(block_3, 4),
            ],
        };
        let function = shared(function);
        let geometry = NativeGeometry::new(&[], target).unwrap();
        let fixture = crate::test_support::fixture_slab(function.clone());
        let source = NativeFunction::new(&fixture, &geometry);
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        with_builder(target, |builder, _| {
            builder.open_block = Some(super::super::operation_control::OpenBlock {
                id: selected_instructions::SelectedBlockId(0),
                origin: selected_instructions::SelectedBlockOrigin::Source(block_1),
                start: builder.instructions.len(),
            });
            let x_site = ValueDefinitionSite::FunctionParameter(0);
            let x_reg = builder.register(v_x, x_site, u64_ty).unwrap();
            builder.definitions.push((v_x, x_reg, x_site, u64_ty));
            builder.required_values =
                crate::instruction_selection::selection::transport::value_transport::required_values(&source, &[], Default::default());
            let caps = integer_arithmetic::ImmediateCapabilities {
                architecture: target.architecture,
                add_i64_immediate: true,
                subtract_i64_immediate: true,
                compare_i64_immediate: true,
            };
            let branch = super::plan_branch(
                &BooleanGuards::analyze(&source),
                &source,
                &source.blocks[0],
                None,
                |value| builder.required_values.contains(&value),
                &mut Vec::new(),
            );
            let immediate_constants = integer_arithmetic::ImmediateConstants::analyze(
                &source,
                caps,
                &[branch.start, 0, 0],
                &[],
                &builder.required_values,
                None,
            );
            let compare_row = &function.blocks[0].instructions[1];
            let cond_register = boolean_value::emit(
                &crate::instruction_selection::selection::scalar_graph::EmissionRow::fixture(
                    compare_row,
                ),
                &immediate_constants,
                builder,
                branch.materialized_compare == Some(1),
            )
            .unwrap();
            builder.definitions.push((
                v_cond,
                cond_register,
                ValueDefinitionSite::Node {
                    block: block_1,
                    node: 1,
                },
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ));
            let terminator = build(
                &branch,
                0,
                &source,
                &source.blocks[0],
                &[0, 1, 2],
                builder,
                &env,
            )
            .unwrap();
            assert!(
                builder.instructions.iter().any(|inst| matches!(
                                    inst.kind,
                                    SelectedInstructionKind::CompareI64Immediate {
                immediate
                                    } if immediate.into_integer_value() == IntegerValue::Unsigned(2)
                                )),
                "{target:?}: expected CompareI64Immediate(2), got {:?}",
                builder.instructions
            );
            assert!(
                builder.instructions.iter().any(|inst| {
                    inst.kind == SelectedInstructionKind::MaterializeBooleanU64LessThan
                }),
                "{target:?}: expected MaterializeBooleanU64LessThan"
            );
            assert!(
                !builder
                    .instructions
                    .iter()
                    .any(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero),
                "{target:?}: unexpected redundant CompareI64Zero after MaterializeBoolean"
            );
            assert!(
                matches!(
                    terminator,
                    SelectedTerminator::ConditionalBranchU64LessThan { .. }
                ),
                "{target:?}: expected ConditionalBranchU64LessThan, got {terminator:?}"
            );

            // Build the terminator again with the same definition and an NE
            // materialization. Z clear takes the original true edge.
            builder.instructions.pop().unwrap();
            let materialize = builder.instructions.last_mut().unwrap();
            materialize.kind = SelectedInstructionKind::MaterializeBooleanNotEqual;
            let body_len = builder.instructions.len();
            let branch_ne = build(
                &branch,
                0,
                &source,
                &source.blocks[0],
                &[0, 1, 2],
                builder,
                &env,
            )
            .unwrap();
            assert_eq!(builder.instructions.len(), body_len + 1);
            let SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } = branch_ne
            else {
                panic!("expected a nonzero branch for {target:?}");
            };
            assert_eq!(when_nonzero.source_target, block_2);
            assert_eq!(when_zero.source_target, block_3);

            // A preceding block's flags cannot satisfy this branch.
            builder.instructions.pop().unwrap();
            builder.open_block.as_mut().unwrap().start = body_len;
            build(
                &branch,
                0,
                &source,
                &source.blocks[0],
                &[0, 1, 2],
                builder,
                &env,
            )
            .unwrap();
            assert_eq!(
                builder.instructions[body_len].kind,
                SelectedInstructionKind::CompareI64Zero
            );
        });
    }
}

#[test]
fn boolean_constant_equality_fuses_into_branch_for_true_and_false() {
    use super::build;
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use selected_instructions::{SelectedInstructionKind, SelectedTerminator};
    use semantic_vocabulary::IntegerValue;
    use target::NativeTarget;

    let bool_type = ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    let v_b = ValueId::new(1).unwrap();
    let v_const = ValueId::new(2).unwrap();
    let v_eq = ValueId::new(3).unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let block_3 = BlockId::new(3).unwrap();
    let effect = EffectLink {
        input: 0,
        output: 0,
    };
    let empty_return = |id: BlockId, edge: u64| crate::test_support::fixtures::BlockFixture {
        id,
        parameters: vec![],
        structural_parameters: Default::default(),
        instructions: vec![],
        terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(edge).unwrap(),
            value: LegalizedScalarReturnValue::Unit,
            work: vec![].into(),
            effect,
            ownership: vec![].into(),
        }),
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        for (const_val, negate) in [(true, false), (false, false), (true, true), (false, true)] {
            let expect_branch_zero = !const_val ^ negate;
            let mut block = crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Default::default(),
                instructions: vec![
                    LegalizedScalarInstruction {
                        operation: OperationId::new(1).unwrap(),
                        kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(
                            u128::from(const_val),
                        )),
                        result: Some(LegalizedValueDefinition {
                            value: v_const,
                            definition_site: ValueDefinitionSite::Node {
                                block: block_1,
                                node: 0,
                            },
                            scalar_type: bool_type,
                        }),
                        work: vec![].into(),
                        effect,
                        ownership: vec![].into(),
                    },
                    LegalizedScalarInstruction {
                        operation: OperationId::new(2).unwrap(),
                        kind: LegalizedScalarInstructionKind::Compare {
                            predicate: LegalizedScalarComparison::Equal,
                            operand_type: bool_type,
                            right_operand_type: bool_type,
                            left: v_b,
                            right: v_const,
                        },
                        result: Some(LegalizedValueDefinition {
                            value: v_eq,
                            definition_site: ValueDefinitionSite::Node {
                                block: block_1,
                                node: 1,
                            },
                            scalar_type: bool_type,
                        }),
                        work: vec![].into(),
                        effect,
                        ownership: vec![].into(),
                    },
                ],
                terminator: LegalizedScalarTerminator::Conditional {
                    condition: v_eq,
                    when_true: LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: block_2,
                        bindings: Vec::new(),
                        work: Vec::new().into(),
                        structural_bindings: Vec::new(),
                        cleanup_calls: Vec::new().into(),
                    },
                    when_false: LegalizedScalarSuccessor {
                        edge: EdgeId::new(2).unwrap(),
                        target: block_3,
                        bindings: Vec::new(),
                        work: Vec::new().into(),
                        structural_bindings: Vec::new(),
                        cleanup_calls: Vec::new().into(),
                    },
                    effect,
                    ownership: Vec::new().into(),
                },
            };
            if negate {
                let negated = ValueId::new(4).unwrap();
                block.instructions.push(LegalizedScalarInstruction {
                    operation: OperationId::new(3).unwrap(),
                    kind: LegalizedScalarInstructionKind::BooleanNot { operand: v_eq },
                    result: Some(LegalizedValueDefinition {
                        value: negated,
                        definition_site: ValueDefinitionSite::Node {
                            block: block_1,
                            node: 2,
                        },
                        scalar_type: bool_type,
                    }),
                    work: vec![].into(),
                    effect,
                    ownership: vec![].into(),
                });
                let LegalizedScalarTerminator::Conditional { condition, .. } =
                    &mut block.terminator
                else {
                    unreachable!()
                };
                *condition = negated;
            }
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters: vec![calling_conventions::ValueShape::integer(1, 1)],
                    result: None,
                },
            )
            .unwrap();
            let function = crate::test_support::fixtures::FunctionFixture {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan: call_plan.clone(),
                parameters: vec![legalized_operations::LegalizedScalarParameter {
                    value: v_b,
                    definition_site: ValueDefinitionSite::FunctionParameter(0),
                    scalar_type: bool_type,
                    placement: call_plan.parameters[0].clone(),
                }],
                entry_block: block_1,
                structural: None,
                blocks: vec![block, empty_return(block_2, 3), empty_return(block_3, 4)],
            };
            let geometry = NativeGeometry::new(&[], target).unwrap();
            let fixture = crate::test_support::fixture_slab(function.clone());
            let source = NativeFunction::new(&fixture, &geometry);
            let env = register_environment::baseline_target_register_environment(target).unwrap();

            assert_eq!(
                BooleanGuards::analyze(&source).get(fixture.rows(0).at(1)),
                Some(BooleanGuard {
                    operand: v_b,
                    constant: v_const,
                    invert: !const_val,
                    constant_operation: OperationId::new(1).unwrap()
                })
            );
            let mut absorbed = Vec::new();
            let branch = super::plan_branch(
                &BooleanGuards::analyze(&source),
                &source,
                &source.blocks[0],
                None,
                |_| true,
                &mut absorbed,
            );
            assert_eq!(absorbed, vec![OperationId::new(1).unwrap()]);
            // Negative check: when `v_const` is also returned from a successor,
            // it cannot be absorbed as a dead branch-only constant.
            let mut shared_const_fn = function.clone();
            shared_const_fn.blocks[1].terminator =
                LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(3).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_const,
                        scalar_type: bool_type,
                    },
                    work: vec![].into(),
                    effect,
                    ownership: vec![].into(),
                });
            let shared_const_fn_slab = crate::test_support::fixture_slab(shared_const_fn.clone());
            let shared_const_fn_body =
                legalized_operations::native_geometry::NativeBody::from_slab(&shared_const_fn_slab);
            let mut shared_literals = Vec::new();
            super::plan_branch(
                &BooleanGuards::analyze(&shared_const_fn_body),
                &shared_const_fn_body,
                &shared_const_fn_body.blocks[0],
                None,
                |_| true,
                &mut shared_literals,
            );
            assert!(
                shared_literals.is_empty(),
                "shared constant must not be absorbed"
            );

            with_builder(target, |builder, _| {
                let b_site = ValueDefinitionSite::FunctionParameter(0);
                let b_reg = builder.register(v_b, b_site, bool_type).unwrap();
                builder.definitions.push((v_b, b_reg, b_site, bool_type));
                builder.required_values =
                    crate::instruction_selection::selection::transport::value_transport::required_values(&source, &[], Default::default());
                let terminator = build(
                    &branch,
                    0,
                    &source,
                    &source.blocks[0],
                    &[0, 1, 2],
                    builder,
                    &env,
                )
                .unwrap();
                assert!(
                    !builder.instructions.iter().any(|inst| matches!(
                        inst.kind,
                        SelectedInstructionKind::MaterializeI64 { .. }
                            | SelectedInstructionKind::MaterializeBooleanEqual
                    )),
                    "{target:?} ({const_val}): expected no materialized constant or boolean, got {:?}",
                    builder.instructions
                );
                assert_eq!(
                    builder
                        .instructions
                        .iter()
                        .filter(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero)
                        .count(),
                    1,
                    "{target:?} ({const_val}): expected single CompareI64Zero"
                );
                let instruction = match &terminator {
                    SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    | SelectedTerminator::ConditionalBranch { instruction, .. } => instruction,
                    SelectedTerminator::EliminateEmpty { .. }
                    | SelectedTerminator::InvokeNoNormal { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::Crash { .. }
                    | SelectedTerminator::PrivilegeExit { .. }
                    | SelectedTerminator::HostedExitProcess { .. }
                    | SelectedTerminator::Jump { .. }
                    | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                    | SelectedTerminator::Return { .. }
                    | SelectedTerminator::TailCall { .. } => {
                        panic!("unexpected Boolean branch {terminator:?}")
                    }
                };
                let mut operations = vec![OperationId::new(2).unwrap()];
                if negate {
                    operations.push(OperationId::new(3).unwrap());
                }
                assert_eq!(instruction.provenance.operations_slice(), operations);
                assert_eq!(
                    matches!(terminator, SelectedTerminator::ConditionalBranchZero { .. }),
                    expect_branch_zero,
                    "{target:?} ({const_val}): unexpected terminator polarity {terminator:?}"
                );
            });
        }
    }
}

#[test]
fn plan_branch_stops_fusion_when_conditional_edge_cleanup_call_uses_condition() {
    let i64_ty = ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap(),
    );
    let bool_type = ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    let v_lhs = ValueId::new(1).unwrap();
    let v_rhs = ValueId::new(2).unwrap();
    let v_cond = ValueId::new(3).unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![calling_conventions::ValueShape::integer(1, 1)],
            result: None,
        },
    )
    .unwrap();
    let cleanup_call = (
        target_vocabulary::CallSiteOwner::CleanupAction {
            edge: EdgeId::new(1).unwrap(),
            action_ordinal: 0,
        },
        LegalizedScalarCall {
            suspension_crossing: None,
            descriptor_origins: std::sync::Arc::from([]),
            access_bindings: std::sync::Arc::from([]),
            source: target_vocabulary::NativeCallOrigin::Authored,
            target: target_vocabulary::AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
            call_plan: call_plan.clone(),
            arguments: vec![LegalizedScalarArgument::Scalar {
                source: operation_operands::values::AbstractResult {
                    value: v_cond,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                },
                placement: call_plan.parameters[0].clone(),
            }]
            .into(),
            result_placement: None,
            structural_result: None,
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: std::sync::Arc::from([]),
            crash_continuations: std::sync::Arc::from([]),
        },
    );
    let make_func = |cleanup_calls| crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: call_plan.clone(),
        structural: None,
        parameters: Vec::new(),
        entry_block: block_1,
        blocks: vec![
            crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::from([]),
                instructions: vec![LegalizedScalarInstruction {
                    operation: OperationId::new(1).unwrap(),
                    result: Some(LegalizedValueDefinition {
                        value: v_cond,
                        scalar_type: bool_type,
                        definition_site:
                            operation_evidence::provenance::ValueDefinitionSite::Node {
                                block: block_1,
                                node: 0,
                            },
                    }),
                    kind: LegalizedScalarInstructionKind::Compare {
                        predicate: LegalizedScalarComparison::LessThan,
                        operand_type: i64_ty,
                        right_operand_type: i64_ty,
                        left: v_lhs,
                        right: v_rhs,
                    },
                    work: Vec::new().into(),
                    effect: operation_evidence::provenance::EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: Vec::new().into(),
                }],
                terminator: LegalizedScalarTerminator::Conditional {
                    condition: v_cond,
                    when_true: LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: block_2,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls,
                    },
                    when_false: LegalizedScalarSuccessor {
                        edge: EdgeId::new(2).unwrap(),
                        target: block_2,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    effect: operation_evidence::provenance::EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: Vec::new().into(),
                },
            },
            crate::test_support::fixtures::BlockFixture {
                id: block_2,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::from([]),
                instructions: Vec::new(),
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(3).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: operation_evidence::provenance::EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: Vec::new().into(),
                }),
            },
        ],
    };

    let with_cleanup = make_func(vec![cleanup_call].into());
    let with_cleanup_slab = crate::test_support::fixture_slab(with_cleanup.clone());
    let with_cleanup_body =
        legalized_operations::native_geometry::NativeBody::from_slab(&with_cleanup_slab);
    let guards = BooleanGuards::analyze(&with_cleanup_body);
    let plan_with_cleanup = super::plan_branch(
        &guards,
        &with_cleanup_body,
        &with_cleanup_body.blocks[0],
        None,
        |_| true,
        &mut Vec::new(),
    );
    assert_eq!(
        plan_with_cleanup.start, 1,
        "condition consumed by edge cleanup call must remain materialized"
    );

    let without_cleanup = make_func(Vec::new().into());
    let without_cleanup_slab = crate::test_support::fixture_slab(without_cleanup.clone());
    let without_cleanup_body =
        legalized_operations::native_geometry::NativeBody::from_slab(&without_cleanup_slab);
    let plan_without_cleanup = super::plan_branch(
        &guards,
        &without_cleanup_body,
        &without_cleanup_body.blocks[0],
        None,
        |_| true,
        &mut Vec::new(),
    );
    assert_eq!(
        plan_without_cleanup.start, 0,
        "condition without edge cleanup call still fuses into branch suffix"
    );
}
