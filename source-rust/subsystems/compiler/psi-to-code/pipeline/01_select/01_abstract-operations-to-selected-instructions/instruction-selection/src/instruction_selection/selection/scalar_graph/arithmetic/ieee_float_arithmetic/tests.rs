// Unit tests for scalar IEEE-754 float register residency planning and emission.

use super::*;
use crate::instruction_selection::selection::value_transport;
use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
use legalized_operations::*;
use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
use semantic_vocabulary::{
    BlockId, ClosedScalarType, EdgeId, IeeeFloatFormat, MachineId, OperationId, ValueId,
};
use target::NativeTarget;
use target_vocabulary::NearestIeeeFloatArithmeticRealization;

fn f64_ty() -> ClosedScalarType {
    ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64)
}

fn bool_ty() -> ClosedScalarType {
    ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
}

fn def(id: u64, block: u64, node: u32, scalar_type: ClosedScalarType) -> LegalizedValueDefinition {
    LegalizedValueDefinition {
        value: ValueId::new(id).unwrap(),
        scalar_type,
        definition_site: ValueDefinitionSite::Node {
            block: BlockId::new(block).unwrap(),
            node,
        },
    }
}

fn fp_inst(
    operation_id: u64,
    result: LegalizedValueDefinition,
    operation: FloatOp,
    arguments: Vec<ValueId>,
) -> LegalizedScalarInstruction {
    LegalizedScalarInstruction {
        operation: OperationId::new(operation_id).unwrap(),
        result: Some(result),
        kind: LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            realization: NearestIeeeFloatArithmeticRealization {
                operation,
                format: IeeeFloatFormat::Binary64,
                x86_scalar_fma: None,
            },
            arguments: arguments.into(),
        },
        work: vec![].into(),
        effect: EffectLink {
            input: 0,
            output: 0,
        },
        ownership: vec![].into(),
    }
}

#[test]
fn scalar_float_plan_keeps_intra_segment_intermediates_vec_only_on_aarch64_and_x86_64() {
    let v_x = ValueId::new(1).unwrap();
    let v_y = ValueId::new(2).unwrap();
    let v_mul = ValueId::new(3).unwrap();
    let v_add = ValueId::new(4).unwrap();
    let v_cmp = ValueId::new(5).unwrap();
    let block = crate::test_support::fixtures::BlockFixture {
        id: BlockId::new(1).unwrap(),
        parameters: vec![],
        structural_parameters: Vec::new().into(),
        instructions: vec![
            // v_mul = x * x (only consumed by v_add in same segment -> vec-only)
            fp_inst(1, def(3, 1, 0, f64_ty()), FloatOp::Multiply, vec![v_x, v_x]),
            // v_add = v_mul + y (consumed by Return AND v_cmp -> escapes to GPR)
            fp_inst(2, def(4, 1, 1, f64_ty()), FloatOp::Add, vec![v_mul, v_y]),
            // v_cmp = v_add > y (Compare -> outputs GPR Boolean)
            fp_inst(
                3,
                def(5, 1, 2, bool_ty()),
                FloatOp::Compare(Rel::Greater),
                vec![v_add, v_y],
            ),
        ],
        terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(1).unwrap(),
            value: LegalizedScalarReturnValue::Value {
                value: v_add,
                scalar_type: f64_ty(),
            },
            work: vec![].into(),
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: vec![].into(),
        }),
    };
    let arm_target = NativeTarget::macos_arm64();
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(arm_target),
        &CallSignature {
            parameters: vec![],
            result: None,
        },
    )
    .unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: vec![],
        entry_block: BlockId::new(1).unwrap(),
        structural: None,
        blocks: vec![block],
    };
    let required = value_transport::required_values(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        &[],
        Default::default(),
    );

    let arm_env = register_environment::baseline_target_register_environment(arm_target).unwrap();
    let arm_keys = arm_env.selected_keys();
    let arm_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        arm_target,
        &arm_keys,
        arm_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(arm_plan.keys.is_some());
    assert!(arm_plan.is_vec_only(v_mul));
    assert!(!arm_plan.is_vec_only(v_add));
    assert!(!arm_plan.is_vec_only(v_cmp));

    // Baseline x86-64 uses SSE2 ScalarFloat*Reg selection and keeps
    // intra-segment intermediates in XMM registers.
    let x86_target = NativeTarget::linux_x64();
    let x86_env = register_environment::baseline_target_register_environment(x86_target).unwrap();
    let x86_keys = x86_env.selected_keys();
    let x86_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        x86_target,
        &x86_keys,
        x86_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(x86_plan.keys.is_some());
    assert!(x86_plan.keys.unwrap().uses_float64());
    assert!(x86_plan.is_vec_only(v_mul));
    assert!(!x86_plan.is_vec_only(v_add));
    assert!(!x86_plan.is_vec_only(v_cmp));
}

#[test]
fn scalar_float_plan_keeps_entry_param_and_return_vec_only_when_barrier_free() {
    let arm_target = NativeTarget::macos_arm64();
    let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(arm_target),
        &CallSignature {
            parameters: vec![f64_shape],
            result: Some(f64_shape),
        },
    )
    .unwrap();
    let v_param = ValueId::new(1).unwrap();
    let v_cmp = ValueId::new(2).unwrap();
    let v_sum = ValueId::new(3).unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let block_3 = BlockId::new(3).unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: call_plan.clone(),
        parameters: vec![LegalizedScalarParameter {
            value: v_param,
            scalar_type: f64_ty(),
            definition_site: ValueDefinitionSite::FunctionParameter(0),
            placement: call_plan.parameters[0].clone(),
        }],
        entry_block: block_1,
        structural: None,
        blocks: vec![
            crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![fp_inst(
                    1,
                    def(2, 1, 0, bool_ty()),
                    FloatOp::Compare(Rel::Greater),
                    vec![v_param, v_param],
                )],
                terminator: LegalizedScalarTerminator::Conditional {
                    condition: v_cmp,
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
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![].into(),
                },
            },
            crate::test_support::fixtures::BlockFixture {
                id: block_2,
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(3).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_param,
                        scalar_type: f64_ty(),
                    },
                    work: vec![].into(),
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![].into(),
                }),
            },
            crate::test_support::fixtures::BlockFixture {
                id: block_3,
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![fp_inst(
                    2,
                    def(3, 3, 0, f64_ty()),
                    FloatOp::Add,
                    vec![v_param, v_param],
                )],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(4).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_sum,
                        scalar_type: f64_ty(),
                    },
                    work: vec![].into(),
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![].into(),
                }),
            },
        ],
    };
    let required = value_transport::required_values(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        &[],
        Default::default(),
    );
    let arm_env = register_environment::baseline_target_register_environment(arm_target).unwrap();
    let arm_keys = arm_env.selected_keys();
    let plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        arm_target,
        &arm_keys,
        arm_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(plan.is_entry_vec_only(v_param));
    assert!(plan.is_vec_only(v_sum));
    // Disabling entry vector parameters (e.g. hardware entries) keeps v_param in GPR.
    let no_entry_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        arm_target,
        &arm_keys,
        arm_env.constraints(),
        &required,
        &[],
        false,
    );
    assert!(!no_entry_plan.is_entry_vec_only(v_param));
    assert!(no_entry_plan.is_vec_only(v_sum));
}

#[test]
fn scalar_float_plan_rejects_entry_param_used_after_barrier() {
    let arm_target = NativeTarget::macos_arm64();
    let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(arm_target),
        &CallSignature {
            parameters: vec![f64_shape],
            result: Some(f64_shape),
        },
    )
    .unwrap();
    let v_param = ValueId::new(1).unwrap();
    let v_call = ValueId::new(2).unwrap();
    let v_sum = ValueId::new(3).unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let call_instruction = LegalizedScalarInstruction {
        operation: OperationId::new(1).unwrap(),
        result: Some(def(2, 1, 0, f64_ty())),
        kind: LegalizedScalarInstructionKind::Call(std::sync::Arc::new(LegalizedScalarCall {
            suspension_crossing: None,
            source: target_vocabulary::NativeCallOrigin::Authored,
            target: target_vocabulary::AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
            call_plan: call_plan.clone(),
            arguments: vec![LegalizedScalarArgument::Scalar {
                source: operation_operands::values::AbstractResult {
                    value: v_param,
                    scalar_type: f64_ty().as_checking(),
                },
                placement: call_plan.parameters[0].clone(),
            }]
            .into(),
            result_placement: call_plan.result.clone(),
            structural_result: None,
            descriptor_origins: std::sync::Arc::from([]),
            access_bindings: std::sync::Arc::from([]),
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: std::sync::Arc::from([]),
            crash_continuations: std::sync::Arc::from([]),
        })),
        work: vec![].into(),
        effect: EffectLink {
            input: 0,
            output: 0,
        },
        ownership: vec![].into(),
    };
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: call_plan.clone(),
        parameters: vec![LegalizedScalarParameter {
            value: v_param,
            scalar_type: f64_ty(),
            definition_site: ValueDefinitionSite::FunctionParameter(0),
            placement: call_plan.parameters[0].clone(),
        }],
        entry_block: block_1,
        structural: None,
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![
                call_instruction,
                // Using v_param AFTER the call must keep v_param in GPR, while v_call
                // and v_sum (produced after the call) stay vec_only!
                fp_inst(
                    2,
                    def(3, 1, 1, f64_ty()),
                    FloatOp::Add,
                    vec![v_call, v_param],
                ),
            ],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: v_sum,
                    scalar_type: f64_ty(),
                },
                work: vec![].into(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: vec![].into(),
            }),
        }],
    };
    let required = value_transport::required_values(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        &[],
        Default::default(),
    );
    let arm_env = register_environment::baseline_target_register_environment(arm_target).unwrap();
    let arm_keys = arm_env.selected_keys();
    let plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        arm_target,
        &arm_keys,
        arm_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(!plan.is_entry_vec_only(v_param));
    assert!(plan.is_vec_only(v_call));
    assert!(plan.is_vec_only(v_sum));
}

#[test]
fn scalar_float_plan_admits_encodable_float_constants_only_on_aarch64() {
    let arm_target = NativeTarget::macos_arm64();
    let x64_target = NativeTarget::linux_x64();
    let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(arm_target),
        &CallSignature {
            parameters: vec![f64_shape],
            result: Some(f64_shape),
        },
    )
    .unwrap();
    let v_param = ValueId::new(1).unwrap();
    let v_k15 = ValueId::new(2).unwrap();
    let v_k0 = ValueId::new(3).unwrap();
    let v_kbad = ValueId::new(4).unwrap();
    let v_s1 = ValueId::new(5).unwrap();
    let v_s2 = ValueId::new(6).unwrap();
    let v_s3 = ValueId::new(7).unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let const_inst =
        |operation_id: u64, raw_bits: u64, node: u32, bits: u64| LegalizedScalarInstruction {
            operation: OperationId::new(operation_id).unwrap(),
            result: Some(def(raw_bits, 1, node, f64_ty())),
            kind: LegalizedScalarInstructionKind::Constant(
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(bits)),
            ),
            work: vec![].into(),
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: vec![].into(),
        };
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: call_plan.clone(),
        parameters: vec![LegalizedScalarParameter {
            value: v_param,
            scalar_type: f64_ty(),
            definition_site: ValueDefinitionSite::FunctionParameter(0),
            placement: call_plan.parameters[0].clone(),
        }],
        entry_block: block_1,
        structural: None,
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![
                const_inst(1, 2, 0, 1.5_f64.to_bits()),
                const_inst(2, 3, 1, 0.0_f64.to_bits()),
                const_inst(3, 4, 2, (-0.0625_f64).to_bits()),
                fp_inst(
                    4,
                    def(5, 1, 3, f64_ty()),
                    FloatOp::Add,
                    vec![v_param, v_k15],
                ),
                fp_inst(5, def(6, 1, 4, f64_ty()), FloatOp::Add, vec![v_s1, v_k0]),
                fp_inst(6, def(7, 1, 5, f64_ty()), FloatOp::Add, vec![v_s2, v_kbad]),
            ],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: v_s3,
                    scalar_type: f64_ty(),
                },
                work: vec![].into(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: vec![].into(),
            }),
        }],
    };
    let required = value_transport::required_values(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        &[],
        Default::default(),
    );
    let arm_env = register_environment::baseline_target_register_environment(arm_target).unwrap();
    let arm_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        arm_target,
        &arm_env.selected_keys(),
        arm_env.constraints(),
        &required,
        &[],
        true,
    );
    // Positive: `1.5` (`fmov d, #imm8`) and `+0.0` (`movi d, #0`) stay vec_only.
    assert!(arm_plan.is_vec_only(v_k15));
    assert!(arm_plan.is_vec_only(v_k0));
    // Negative: `-0.0625` (exponent 2^-4) is not encodable as `fmov #imm8` and stays GPR.
    assert!(!arm_plan.is_vec_only(v_kbad));

    // On x86-64, `+0.0` (`vpxor xmm, xmm, xmm`) stays vec_only, while `1.5` stays GPR.
    let x64_env = register_environment::baseline_target_register_environment(x64_target).unwrap();
    let x64_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        x64_target,
        &x64_env.selected_keys(),
        x64_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(!x64_plan.is_vec_only(v_k15));
    assert!(x64_plan.is_vec_only(v_k0));
}

#[test]
fn scalar_float_plan_promotes_loop_header_and_cross_call_floats_where_callee_saved() {
    let arm_target = NativeTarget::macos_arm64();
    let x64_target = NativeTarget::linux_x64();
    let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
    let fn_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(arm_target),
        &CallSignature {
            parameters: vec![f64_shape],
            result: Some(f64_shape),
        },
    )
    .unwrap();
    let callee_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(arm_target),
        &CallSignature {
            parameters: vec![f64_shape],
            result: Some(f64_shape),
        },
    )
    .unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let v_entry = ValueId::new(1).unwrap();
    let v_loop = ValueId::new(2).unwrap();
    let v_sum = ValueId::new(3).unwrap();
    let v_called = ValueId::new(4).unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: fn_plan.clone(),
        parameters: vec![LegalizedScalarParameter {
            value: v_entry,
            scalar_type: f64_ty(),
            placement: fn_plan.parameters[0].clone(),
            definition_site: ValueDefinitionSite::FunctionParameter(0),
        }],
        entry_block: block_1,
        structural: None,
        blocks: vec![
            crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![],
                terminator: LegalizedScalarTerminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: block_2,
                        bindings: vec![operation_operands::values::ValueBinding {
                            parameter: v_loop,
                            argument: v_entry,
                            scalar_type: f64_ty().as_checking(),
                        }],
                        structural_bindings: vec![],
                        cleanup_calls: vec![].into(),
                        work: vec![].into(),
                    },
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![].into(),
                },
            },
            crate::test_support::fixtures::BlockFixture {
                id: block_2,
                parameters: vec![LegalizedValueDefinition {
                    value: v_loop,
                    scalar_type: f64_ty(),
                    definition_site: ValueDefinitionSite::BlockParameter {
                        block: block_2,
                        position: 0,
                    },
                }],
                structural_parameters: Vec::new().into(),
                instructions: vec![
                    fp_inst(
                        1,
                        def(3, 2, 0, f64_ty()),
                        FloatOp::Add,
                        vec![v_loop, v_loop],
                    ),
                    LegalizedScalarInstruction {
                        operation: OperationId::new(2).unwrap(),
                        result: Some(def(4, 2, 1, f64_ty())),
                        kind: LegalizedScalarInstructionKind::Call(std::sync::Arc::new(
                            LegalizedScalarCall {
                                suspension_crossing: None,
                                descriptor_origins: std::sync::Arc::from([]),
                                access_bindings: std::sync::Arc::from([]),
                                source: target_vocabulary::NativeCallOrigin::Authored,
                                target: target_vocabulary::AbstractCallTarget::Machine(
                                    MachineId::new(2).unwrap(),
                                ),
                                call_plan: callee_plan.clone(),
                                arguments: vec![LegalizedScalarArgument::Scalar {
                                    source: operation_operands::values::AbstractResult {
                                        value: v_sum,
                                        scalar_type: f64_ty().as_checking(),
                                    },
                                    placement: callee_plan.parameters[0].clone(),
                                }]
                                .into(),
                                result_placement: callee_plan.result.clone(),
                                structural_result: None,
                                claim_transfers: std::sync::Arc::from([]),
                                requirement_obligations: std::sync::Arc::from([]),
                                crash_continuations: std::sync::Arc::from([]),
                            },
                        )),
                        work: vec![].into(),
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: vec![].into(),
                    },
                ],
                terminator: LegalizedScalarTerminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: EdgeId::new(2).unwrap(),
                        target: block_2,
                        bindings: vec![operation_operands::values::ValueBinding {
                            parameter: v_loop,
                            argument: v_called,
                            scalar_type: f64_ty().as_checking(),
                        }],
                        structural_bindings: vec![],
                        cleanup_calls: vec![].into(),
                        work: vec![].into(),
                    },
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![].into(),
                },
            },
        ],
    };
    let required = value_transport::required_values(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        &[],
        Default::default(),
    );
    let arm_env = register_environment::baseline_target_register_environment(arm_target).unwrap();
    let arm_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        arm_target,
        &arm_env.selected_keys(),
        arm_env.constraints(),
        &required,
        &[],
        true,
    );
    // Positive: loop header `v_loop`, entry param `v_entry`, and call result `v_called`
    // feeding `v_loop` over the backedge stay in callee-saved `FLOAT64`.
    assert!(arm_plan.is_float64(v_loop));
    assert!(arm_plan.is_float64(v_entry));
    assert!(arm_plan.is_float64(v_called));
    assert!(arm_plan.is_vec_only(v_sum));

    // Negative: pinned values must not be promoted to `FLOAT64`.
    let pinned_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        arm_target,
        &arm_env.selected_keys(),
        arm_env.constraints(),
        &required,
        &[v_loop],
        true,
    );
    assert!(!pinned_plan.is_float64(v_loop));

    // System V x86-64 has no callee-saved XMM registers, so functions with
    // calls leave `float64_values` empty while keeping intra-segment math
    // in XMM (`v_sum` stays vec-only).
    let x64_env = register_environment::baseline_target_register_environment(x64_target).unwrap();
    let x64_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        x64_target,
        &x64_env.selected_keys(),
        x64_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(x64_plan.is_vec_only(v_sum));
    assert!(!x64_plan.is_float64(v_loop));
    assert!(!x64_plan.is_float64(v_called));

    // Microsoft x64 preserves xmm6..xmm15 across MicrosoftX64 calls, so
    // cross-call loop-carried floats stay in XMM on Windows x86-64 only
    // when calls use MicrosoftX64; SystemVAMD64 calls still clobber all XMMs.
    let win_x64_target = NativeTarget::windows_x64();
    let win_x64_env =
        register_environment::baseline_target_register_environment(win_x64_target).unwrap();
    let mut win_x64_func = function.clone();
    let win_callee_plan = evaluate_call_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: vec![f64_shape],
            result: Some(f64_shape),
        },
    )
    .unwrap();
    for block in &mut win_x64_func.blocks {
        for instruction in &mut block.instructions {
            if let LegalizedScalarInstructionKind::Call(call) = &mut instruction.kind {
                std::sync::Arc::make_mut(call).call_plan = win_callee_plan.clone();
            }
        }
    }
    let win_x64_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(win_x64_func.clone()),
        ),
        win_x64_target,
        &win_x64_env.selected_keys(),
        win_x64_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(win_x64_plan.is_float64(v_loop));
    assert!(win_x64_plan.is_float64(v_called));
    assert!(win_x64_plan.is_vec_only(v_sum));

    let mut win_sysv_func = win_x64_func;
    let sysv_callee_plan = evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: vec![f64_shape],
            result: Some(f64_shape),
        },
    )
    .unwrap();
    for block in &mut win_sysv_func.blocks {
        for instruction in &mut block.instructions {
            if let LegalizedScalarInstructionKind::Call(call) = &mut instruction.kind {
                std::sync::Arc::make_mut(call).call_plan = sysv_callee_plan.clone();
            }
        }
    }
    let win_sysv_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(win_sysv_func.clone()),
        ),
        win_x64_target,
        &win_x64_env.selected_keys(),
        win_x64_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(!win_sysv_plan.is_float64(v_loop));
    assert!(!win_sysv_plan.is_float64(v_called));
    assert!(win_sysv_plan.is_vec_only(v_sum));
}

#[test]
fn csr_backward_fp_use_propagation_handles_chains_cycles_and_unsupported_stops() {
    // Tuple: (has_fp_use, unsupported)
    let mut candidates = vec![
        (false, false),
        (false, false),
        (true, false),
        (false, true),
        (false, false),
    ];
    // Chain 0 -> 1 -> 2 (seeded), cycle 1 -> 0, blocked 4 -> 3 -> 2 (3 is unsupported).
    let binding_edges = [(0, 1), (1, 2), (1, 0), (3, 2), (4, 3)];
    propagate_float64_fp_uses_csr(
        &binding_edges,
        &mut candidates,
        |candidate| candidate.1,
        |candidate| candidate.0,
        |candidate| candidate.0 = true,
    );
    assert!(candidates[0].0);
    assert!(candidates[1].0);
    assert!(candidates[2].0);
    assert!(!candidates[3].0);
    assert!(!candidates[4].0);
}

#[test]
fn csr_backward_fp_use_propagation_handles_multi_fan_in_and_empty_buckets() {
    // Empty buckets (0, 2, 5) interspersed with multi-fan-in buckets (3, 6) and
    // an unsupported node (4) verify in-place CSR cursor restoration.
    let mut candidates = vec![
        (false, false), // 0: empty bucket, reached from 3
        (false, false), // 1: empty bucket, reached from 3
        (false, false), // 2: unreachable isolated
        (false, false), // 3: reached from 6 (fan-in from 0, 1)
        (false, true),  // 4: unsupported barrier
        (false, false), // 5: feeds 4 only -> stays false
        (true, false),  // 6: seeded (fan-in from 3, 4)
    ];
    let binding_edges = [(5, 4), (0, 3), (4, 6), (1, 3), (3, 6)];
    propagate_float64_fp_uses_csr(
        &binding_edges,
        &mut candidates,
        |candidate| candidate.1,
        |candidate| candidate.0,
        |candidate| candidate.0 = true,
    );
    assert!(candidates[0].0);
    assert!(candidates[1].0);
    assert!(!candidates[2].0);
    assert!(candidates[3].0);
    assert!(!candidates[4].0);
    assert!(!candidates[5].0);
    assert!(candidates[6].0);
}

#[test]
fn scalar_float_plan_treats_edge_cleanup_calls_as_barriers_escapes_and_xmm_clobbers() {
    let arm_target = NativeTarget::macos_arm64();
    let x64_target = NativeTarget::linux_x64();
    let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
    let fn_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(arm_target),
        &CallSignature {
            parameters: vec![f64_shape],
            result: Some(f64_shape),
        },
    )
    .unwrap();
    let cleanup_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(arm_target),
        &CallSignature {
            parameters: vec![f64_shape],
            result: None,
        },
    )
    .unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let v_param = ValueId::new(1).unwrap();
    let v_loop = ValueId::new(2).unwrap();
    let v_sum = ValueId::new(3).unwrap();
    let v_after = ValueId::new(4).unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: fn_plan.clone(),
        parameters: vec![LegalizedScalarParameter {
            value: v_param,
            scalar_type: f64_ty(),
            placement: fn_plan.parameters[0].clone(),
            definition_site: ValueDefinitionSite::FunctionParameter(0),
        }],
        entry_block: block_1,
        structural: None,
        blocks: vec![
            crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![fp_inst(
                    1,
                    def(3, 1, 0, f64_ty()),
                    FloatOp::Add,
                    vec![v_param, v_param],
                )],
                terminator: LegalizedScalarTerminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: block_2,
                        bindings: vec![operation_operands::values::ValueBinding {
                            parameter: v_loop,
                            argument: v_param,
                            scalar_type: f64_ty().as_checking(),
                        }],
                        structural_bindings: vec![],
                        cleanup_calls: vec![(
                            target_vocabulary::CallSiteOwner::CleanupAction {
                                edge: EdgeId::new(1).unwrap(),
                                action_ordinal: 0,
                            },
                            LegalizedScalarCall {
                                suspension_crossing: None,
                                descriptor_origins: std::sync::Arc::from([]),
                                access_bindings: std::sync::Arc::from([]),
                                source: target_vocabulary::NativeCallOrigin::Authored,
                                target: target_vocabulary::AbstractCallTarget::Machine(
                                    MachineId::new(2).unwrap(),
                                ),
                                call_plan: cleanup_plan.clone(),
                                arguments: vec![LegalizedScalarArgument::Scalar {
                                    source: operation_operands::values::AbstractResult {
                                        value: v_sum,
                                        scalar_type: f64_ty().as_checking(),
                                    },
                                    placement: cleanup_plan.parameters[0].clone(),
                                }]
                                .into(),
                                result_placement: None,
                                structural_result: None,
                                claim_transfers: std::sync::Arc::from([]),
                                requirement_obligations: std::sync::Arc::from([]),
                                crash_continuations: std::sync::Arc::from([]),
                            },
                        )]
                        .into(),
                        work: vec![].into(),
                    },
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![].into(),
                },
            },
            crate::test_support::fixtures::BlockFixture {
                id: block_2,
                parameters: vec![LegalizedValueDefinition {
                    value: v_loop,
                    scalar_type: f64_ty(),
                    definition_site: ValueDefinitionSite::BlockParameter {
                        block: block_2,
                        position: 0,
                    },
                }],
                structural_parameters: Vec::new().into(),
                instructions: vec![fp_inst(
                    2,
                    def(4, 2, 0, f64_ty()),
                    FloatOp::Add,
                    vec![v_loop, v_param],
                )],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(2).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_after,
                        scalar_type: f64_ty(),
                    },
                    work: vec![].into(),
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![].into(),
                }),
            },
        ],
    };
    let required = value_transport::required_values(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        &[],
        Default::default(),
    );
    let arm_env = register_environment::baseline_target_register_environment(arm_target).unwrap();
    let arm_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        arm_target,
        &arm_env.selected_keys(),
        arm_env.constraints(),
        &required,
        &[],
        true,
    );
    // Edge cleanup call on b1->b2 is a barrier for entry parameter v_param
    // used in b2, and marks v_sum (passed to the cleanup call) as escaping to GPR.
    assert!(!arm_plan.is_entry_vec_only(v_param));
    assert!(!arm_plan.is_vec_only(v_sum));
    assert!(!arm_plan.is_float64(v_sum));

    // On System V x86-64, terminator cleanup calls clobber all XMM registers,
    // so cross-block float64 residency must stay disabled.
    let x64_env = register_environment::baseline_target_register_environment(x64_target).unwrap();
    let x64_plan = ScalarFloatPlan::analyze(
        &legalized_operations::native_geometry::NativeBody::from_slab(
            &crate::test_support::fixture_slab(function.clone()),
        ),
        x64_target,
        &x64_env.selected_keys(),
        x64_env.constraints(),
        &required,
        &[],
        true,
    );
    assert!(!x64_plan.is_float64(v_loop));
}
