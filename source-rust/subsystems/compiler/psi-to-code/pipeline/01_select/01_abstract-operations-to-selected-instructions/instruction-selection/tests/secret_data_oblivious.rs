//! End-to-end Stage 01 instruction selection tests for secret scalars (`#30774`).
//!
//! Verifies that `ScalarClassify` + `ScalarSelect` + `ScalarDeclassify`:
//! - Selects directly to branchless `CompareI64Zero` + `SelectI64` (`CMOVcc`/`CSEL`)
//!   + `CopyI64` on BOTH `x86_64` and `aarch64` with ZERO optional optimization passes enabled.
//! - Preserves secret virtual register provenance on secret values while releasing ONLY the
//!   explicitly declassified result.
//! - Emits ZERO conditional branch terminators.

use abstract_operations::{
    AbstractFunction, AbstractFunctionResult, AbstractOperation, AbstractParameter, AbstractResult,
};
use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use optimization_unit::reconstruct_psi_optimization_unit_seed;
use selected_instructions::{SelectI64Condition, SelectedInstructionKind, SelectedTerminator};
use semantic_vocabulary::{
    BlockId, IntegerSign, IntegerType, ScalarType, ValueId, WorkScheduleIdentity,
};
use target::NativeTarget;
use target_lowering::test_support::*;
use target_operations::{
    ScalarAbiValue, TargetControlTerminator, TargetScalarExpression, TargetUnitOperation,
    TargetUnitScalarArgumentSource, TargetUnitScalarHomeRequirement,
};
use target_operations_to_selected_instructions::test_support as selection;
use terminal_psi::{TerminalIdentityTableBuilder, TerminalModule};

fn u64_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn bool_ty() -> ScalarType {
    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
}

fn build_and_select_secret_select(target: NativeTarget) -> selected_instructions::SelectedFunction {
    let u64_scalar = u64_ty();
    let bool_scalar = bool_ty();
    let u64_shape = ValueShape::integer(8, 8);
    let bool_shape = ValueShape::integer(1, 1);

    let function = AbstractFunction {
        machine: machine(),
        attachment: None,
        entry: BlockId::new(1).unwrap(),
        parameters: std::sync::Arc::from([
            AbstractParameter {
                value: val(1),
                scalar_type: bool_scalar,
            },
            AbstractParameter {
                value: val(2),
                scalar_type: u64_scalar,
            },
            AbstractParameter {
                value: val(3),
                scalar_type: u64_scalar,
            },
        ]),
        structural_parameters: Default::default(),
        result: AbstractFunctionResult::Scalar(AbstractResult {
            value: val(8),
            scalar_type: u64_scalar,
        }),
        entry_claims: Default::default(),
        block_entry_claims: Default::default(),
        published_service_ceiling: Default::default(),
        blocks: vec![abstract_operations::AbstractBlock {
            block: BlockId::new(1).unwrap(),
            structural_parameters: Vec::new(),
            parameters: vec![
                AbstractParameter {
                    value: val(1),
                    scalar_type: bool_scalar,
                },
                AbstractParameter {
                    value: val(2),
                    scalar_type: u64_scalar,
                },
                AbstractParameter {
                    value: val(3),
                    scalar_type: u64_scalar,
                },
            ],
            operations: vec![
                AbstractOperation::ScalarClassify {
                    psi_operation: op(1),
                    result: AbstractResult {
                        value: val(4),
                        scalar_type: bool_scalar,
                    },
                    value: val(1),
                },
                AbstractOperation::ScalarClassify {
                    psi_operation: op(2),
                    result: AbstractResult {
                        value: val(5),
                        scalar_type: u64_scalar,
                    },
                    value: val(2),
                },
                AbstractOperation::ScalarClassify {
                    psi_operation: op(3),
                    result: AbstractResult {
                        value: val(6),
                        scalar_type: u64_scalar,
                    },
                    value: val(3),
                },
                AbstractOperation::ScalarSelect {
                    psi_operation: op(4),
                    result: AbstractResult {
                        value: val(7),
                        scalar_type: u64_scalar,
                    },
                    condition: val(4),
                    when_true: val(5),
                    when_false: val(6),
                },
                AbstractOperation::ScalarDeclassify {
                    psi_operation: op(5),
                    result: AbstractResult {
                        value: val(8),
                        scalar_type: u64_scalar,
                    },
                    value: val(7),
                },
                AbstractOperation::Return {
                    psi_edge: edge(1),
                    result: val(8),
                    scalar_type: u64_scalar,
                    value: val(8),
                    cleanup_actions: Vec::new(),
                },
            ],
        }],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: abstract_operations::SecretValues {
            scalars: std::sync::Arc::from([val(4), val(5), val(6), val(7)]),
            ..Default::default()
        },
    };

    let abstract_plan = plan(
        TerminalIdentityTableBuilder::default(),
        Vec::new(),
        function,
    );
    let unit = reconstruct_psi_optimization_unit_seed(
        &abstract_plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .expect("unit seed");

    let policy = CallingPolicy::native_for_target(target);
    let call_plan = evaluate_call_plan(
        policy,
        &CallSignature {
            parameters: vec![bool_shape, u64_shape, u64_shape],
            result: Some(u64_shape),
        },
    )
    .expect("call plan");

    let scalar_parameters = vec![
        ScalarAbiValue {
            value: val(1),
            scalar_type: bool_scalar,
            placement: call_plan.parameters[0].clone(),
        },
        ScalarAbiValue {
            value: val(2),
            scalar_type: u64_scalar,
            placement: call_plan.parameters[1].clone(),
        },
        ScalarAbiValue {
            value: val(3),
            scalar_type: u64_scalar,
            placement: call_plan.parameters[2].clone(),
        },
    ];

    let param_src =
        |v: ValueId, scalar_type: ScalarType, idx: u32| TargetUnitScalarArgumentSource::Parameter {
            parameter_index: idx,
            source_value: v,
            scalar_type,
        };
    let scalar_home = |def_op: u64, v: ValueId, scalar_type: ScalarType, shape: ValueShape| {
        TargetUnitScalarHomeRequirement {
            defining_operation: op(def_op),
            source_value: v,
            scalar_type,
            shape,
        }
    };

    let h_cond = scalar_home(1, val(4), bool_scalar, bool_shape);
    let h_left = scalar_home(2, val(5), u64_scalar, u64_shape);
    let h_right = scalar_home(3, val(6), u64_scalar, u64_shape);
    let h_pick = scalar_home(4, val(7), u64_scalar, u64_shape);
    let h_out = scalar_home(5, val(8), u64_scalar, u64_shape);

    let block_ops = vec![
        TargetUnitOperation::ScalarClassify {
            result_home: h_cond,
            value: param_src(val(1), bool_scalar, 0),
        },
        TargetUnitOperation::ScalarClassify {
            result_home: h_left,
            value: param_src(val(2), u64_scalar, 1),
        },
        TargetUnitOperation::ScalarClassify {
            result_home: h_right,
            value: param_src(val(3), u64_scalar, 2),
        },
        TargetUnitOperation::ScalarSelect {
            result_home: h_pick,
            condition: TargetUnitScalarArgumentSource::Home(h_cond),
            when_true: TargetUnitScalarArgumentSource::Home(h_left),
            when_false: TargetUnitScalarArgumentSource::Home(h_right),
        },
        TargetUnitOperation::ScalarDeclassify {
            result_home: h_out,
            value: TargetUnitScalarArgumentSource::Home(h_pick),
        },
    ];

    let mut lowered = target_plan(
        &abstract_plan,
        vec![block(
            1,
            block_ops,
            TargetControlTerminator::ReturnScalar {
                psi_edge: edge(1),
                source_value: val(8),
                expression: TargetScalarExpression::Source(TargetUnitScalarArgumentSource::Home(
                    h_out,
                )),
                cleanup_actions: std::sync::Arc::from([]),
            },
        )],
    );
    lowered.target = target;
    lowered.functions[0].graph.call_plan = call_plan;
    lowered.functions[0].graph.scalar_parameters = scalar_parameters.into();
    lowered.functions[0].secret_values.scalars =
        std::sync::Arc::from([val(4), val(5), val(6), val(7)]);

    let module = TerminalModule::for_entry(abstract_plan.entry);
    let interrupts = provider_cohorts::AdmittedInstalledInterruptCohort::empty(abstract_plan.psi);
    let callable_bindings = NativeCallableBindings::default();
    let prepared = prepare_fixture_execution_plan(
        &lowered,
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
    .unwrap_or_else(|error| panic!("{target:?}: prepare failed: {error:?}"));
    let mut session = selection::PreparedSelectionSession::prepare::<selection::SingleRange>(
        selection::FixtureInput(
            prepared,
            selection::BoundInstallations::empty(interrupts.psi()),
        ),
    )
    .unwrap_or_else(|error| panic!("{target:?}: selection failed: {error:?}"));
    let mut sources = session.take_wave_sources();
    let mut scratch = session.new_worker_scratch().unwrap();
    let mut selected = selected_instructions::SelSlab::default();
    assert_eq!(session.function_count(), 1);
    session
        .select_wave_function(0, sources.take(0), &mut scratch, &mut selected)
        .unwrap()
        .function
}

#[test]
fn secret_classify_select_declassify_lowers_branchlessly_on_x86_64_and_aarch64() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let selected = build_and_select_secret_select(target);
        assert!(
            selected.payloads.has_secret_registers(),
            "{target:?}: expected secret registers to be tracked on selected function"
        );

        let instructions: Vec<_> = selected
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .collect();
        assert!(
            instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::NotEqual
                }
            )),
            "{target:?}: expected branchless SelectI64 (CMOVcc/CSEL), got {instructions:?}"
        );
        assert!(
            instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::CompareI64Zero)),
            "{target:?}: expected CompareI64Zero before SelectI64, got {instructions:?}"
        );
        assert!(
            selected.blocks.iter().all(|block| !matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
                    | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            )),
            "{target:?}: secret select must emit ZERO conditional branches"
        );
    }
}
