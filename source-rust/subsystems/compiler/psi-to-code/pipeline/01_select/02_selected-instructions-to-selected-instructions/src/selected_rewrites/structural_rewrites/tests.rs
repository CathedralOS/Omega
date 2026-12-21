// Integration tests for whole-program structural rewrites: catalog ordering, inlining
// evidence, loop-carried vector promotion, escape safety, and AVX2 byte-loop gating.

use super::*;
use crate::selected_rewrites::call_inlining::tests::{CallerAndCallee, caller_and_callee};
use register_environment::baseline_target_register_environment;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
    SelectedTerminator, VirtualRegister,
};
use target::NativeTarget;

fn selections(optimizations: &[Optimization]) -> OptimizationSelections {
    OptimizationSelections::new(optimizations.iter().copied()).unwrap()
}

fn program(target: NativeTarget, functions: Vec<SelectedFunction>) -> SelectedProgram {
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = target;
    plan.entry = functions[0].machine;
    plan.contracts = Arc::new(crate::machine_fixture::program_contracts(
        target,
        plan.entry,
        functions.iter().map(|function| function.machine).collect(),
        calling_conventions::CallingPolicy::native_for_target(target),
    ));
    plan.functions = functions.into();
    SelectedProgram {
        work_schedule: plan.work_schedule,
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
    }
}

fn custody(
    environment: &ValidatedTargetRegisterEnvironment,
    program: &SelectedProgram,
) -> StagedOptimizedCustodyCore {
    StagedOptimizedCustodyCore {
        psi: program.plan.psi,
        target: program.plan.target,
        entry: program.plan.entry,
        selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3; 32]),
        budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
        optimization_unit: program.optimization_unit,
        work_schedule: program.work_schedule,
        register_environment: environment.identity(),
    }
}

/// The fixture caller calls its callee once; the plan is sorted by machine.
fn caller_and_callee_program() -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let CallerAndCallee { caller, callee, .. } = caller_and_callee(&environment);
    let program = program(NativeTarget::windows_x64(), vec![caller, callee]);
    (environment, program)
}

fn calls(plan: &SelectedInstructionPlan, position: usize) -> usize {
    call_targets(&plan.functions[position]).count()
}

#[test]
fn a_build_that_selects_neither_rewrite_runs_neither() {
    let (environment, program) = caller_and_callee_program();
    for selected in [
        selections(&[]),
        selections(&[Optimization::SelectedIncomingU12ExactAddImmediate]),
        selections(&[Optimization::SelectedSameBlockCopyI64Removal]),
    ] {
        assert!(selected_structural_rewrites(&selected).is_empty());
        assert!(
            run_structural_rewrites(
                &program,
                custody(&environment, &program),
                &environment,
                &selected
            )
            .unwrap()
            .is_none()
        );
    }
    assert_eq!(calls(&program.plan, 0), 1);
}

#[test]
fn selected_inlining_removes_the_call_and_passes_its_validator() {
    let (environment, program) = caller_and_callee_program();
    let selected = selections(&[Optimization::SelectedAcyclicCallInlining]);
    let run = run_structural_rewrites(
        &program,
        custody(&environment, &program),
        &environment,
        &selected,
    )
    .unwrap()
    .unwrap();
    assert_eq!(run.steps.len(), 1);
    assert!(Arc::ptr_eq(&run.steps[0].input, &program.plan));
    assert_eq!(calls(run.output(), 0), 0);
    assert_eq!(calls(run.output(), 1), 0);
    let rewritten = run.output_program(&program);
    assert!(Arc::ptr_eq(&rewritten.plan, run.output()));
    assert_eq!(rewritten.optimization_unit, program.optimization_unit);
    assert_eq!(validate_structural_rewrites(&run), Ok(()));
}

#[test]
fn inlining_requires_exact_evidence_for_the_authored_call() {
    let (environment, program) = caller_and_callee_program();
    let input = &program.plan;
    let run = run_structural_rewrites(
        &program,
        custody(&environment, &program),
        &environment,
        &selections(&[Optimization::SelectedAcyclicCallInlining]),
    )
    .unwrap()
    .unwrap();
    let output = run.output();
    let CallSiteOwner::Operation(call_operation) = input.functions[0].calls[0].owner else {
        panic!("the fixture must have an authored operation");
    };
    let record = InlinedCalleeRecord {
        caller: input.functions[0].machine,
        callee: input.functions[1].machine,
        call_operation,
    };
    assert_eq!(output.contracts.inlined_callees(), &[record]);
    let rewrite = StructuralRewrite::AcyclicCallInlining;
    let refused = Err(StructuralRewriteValidationError::ProgramChanged {
        optimization: Optimization::SelectedAcyclicCallInlining,
    });
    let mut altered = output.as_ref().clone();
    altered.contracts = Arc::clone(&input.contracts);
    assert_eq!(
        rewrite.check_postconditions(input, &altered, vec![record]),
        refused
    );

    // Even a repeatable record must identify the right input operation.
    let forged = InlinedCalleeRecord {
        call_operation: semantic_vocabulary::OperationId::new(u64::MAX).unwrap(),
        ..record
    };
    altered.contracts = Arc::new(input.contracts.with_inlined_callees(vec![forged]));
    assert_eq!(
        rewrite.check_postconditions(input, &altered, vec![forged]),
        refused
    );
}

#[test]
fn reduction_rules_compose_in_catalog_order_and_obey_the_pass_budget() {
    use Optimization::{
        SelectedPressureAwareScheduling as Schedule, SelectedReductionReassociation as Regroup,
    };
    for target in [NativeTarget::windows_x64(), NativeTarget::macos_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let delayed = crate::pressure_order::tests::example(target, [0, 3, 1, 2]);
        let input = program(target, vec![delayed]);
        let mut evidence = custody(&environment, &input);
        let combined = selections(&[Schedule, Regroup]);
        let limited = run_structural_rewrites(&input, evidence, &environment, &combined)
            .unwrap()
            .unwrap();
        assert_eq!(limited.output(), &input.plan);
        evidence.budget_per_pass =
            optimization_core::OptimizationWorkBudget::new(1000, 10, 1000, 10, 1).unwrap();
        let run = |selected: &OptimizationSelections| {
            let result = run_structural_rewrites(&input, evidence, &environment, selected)
                .unwrap()
                .unwrap();
            validate_structural_rewrites(&result).unwrap();
            result
        };
        let ready = run(&selections(&[Schedule]));
        assert_eq!(ready.output(), &input.plan);
        let algebra = run(&selections(&[Regroup]));
        assert_ne!(algebra.output(), &input.plan);
        let both = run(&combined);
        assert_eq!(both.steps.len(), 2);
        assert_eq!(&both.steps[0].output, algebra.output());
        assert_ne!(both.output(), algebra.output());
        assert_eq!(calls(both.output(), 0), 4);
    }
}

#[test]
fn both_rewrites_run_in_catalog_order_and_validate() {
    let (environment, program) = caller_and_callee_program();
    let selected = selections(&[
        Optimization::SelectedPackedVectorPromotion,
        Optimization::SelectedAcyclicCallInlining,
    ]);
    let run = run_structural_rewrites(
        &program,
        custody(&environment, &program),
        &environment,
        &selected,
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        run.steps
            .iter()
            .map(|step| step.rewrite)
            .collect::<Vec<_>>(),
        [
            StructuralRewrite::AcyclicCallInlining,
            StructuralRewrite::PackedVectorPromotion
        ]
    );
    assert!(Arc::ptr_eq(&run.steps[0].output, &run.steps[1].input));
    assert_eq!(validate_structural_rewrites(&run), Ok(()));
}

#[test]
fn promotion_is_supported_on_x86_and_aarch64() {
    let x86 = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    assert!(StructuralRewrite::PackedVectorPromotion.supports(&x86));
    for target in [
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_arm64(),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        assert!(StructuralRewrite::PackedVectorPromotion.supports(&environment));
        assert!(StructuralRewrite::AcyclicCallInlining.supports(&environment));
    }
}

#[test]
fn a_tampered_or_mismatched_run_is_refused() {
    let (environment, program) = caller_and_callee_program();
    let selected = selections(&[Optimization::SelectedAcyclicCallInlining]);
    let run = run_structural_rewrites(
        &program,
        custody(&environment, &program),
        &environment,
        &selected,
    )
    .unwrap()
    .unwrap();

    // The build's selection must name exactly the run's steps.
    let mut unselected = run.clone();
    unselected.selections = selections(&[]);
    assert_eq!(
        validate_structural_rewrites(&unselected),
        Err(StructuralRewriteValidationError::SelectionMismatch)
    );

    // An output the producer does not reproduce is refused.
    let mut unreproduced = run.clone();
    unreproduced.steps[0].output = Arc::clone(&program.plan);
    assert_eq!(
        validate_structural_rewrites(&unreproduced),
        Err(StructuralRewriteValidationError::Nondeterministic {
            optimization: Optimization::SelectedAcyclicCallInlining
        })
    );

    // A step that does not start where the previous one ended is refused.
    let both = selections(&[
        Optimization::SelectedAcyclicCallInlining,
        Optimization::SelectedPackedVectorPromotion,
    ]);
    let mut detached = run_structural_rewrites(
        &program,
        custody(&environment, &program),
        &environment,
        &both,
    )
    .unwrap()
    .unwrap();
    detached.steps[1].input = Arc::clone(&program.plan);
    assert_eq!(
        validate_structural_rewrites(&detached),
        Err(StructuralRewriteValidationError::OtherProgram)
    );
}

#[test]
fn each_rewrite_checks_its_own_postconditions() {
    let (_, program) = caller_and_callee_program();
    let input = &*program.plan;
    for rewrite in [
        StructuralRewrite::AcyclicCallInlining,
        StructuralRewrite::PackedVectorPromotion,
    ] {
        assert_eq!(
            rewrite.check_postconditions(input, input, Vec::new()),
            Ok(())
        );
    }
    let callee_machine = input.functions[1].machine;

    // The callee calls nothing, so it may not start calling its caller.
    let mut new_call = input.clone();
    let mut call = input.functions[0].blocks[0].instructions[0].clone();
    call.kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(input.functions[0].machine),
    };
    call.id = SelectedInstructionId(3);
    call.operands = Vec::new();
    new_call.functions[1].blocks[1].instructions.push(call);
    assert_eq!(
        StructuralRewrite::AcyclicCallInlining.check_postconditions(input, &new_call, Vec::new()),
        Err(StructuralRewriteValidationError::PostconditionFailed {
            optimization: Optimization::SelectedAcyclicCallInlining,
            machine: callee_machine,
        })
    );

    // Promotion keeps the function's entry block and call roster unchanged.
    let mut changed_call = input.clone();
    changed_call.functions[0].blocks[0].instructions[0].kind =
        SelectedInstructionKind::CallScalar {
            target: SelectedCallTarget::Machine(input.functions[0].machine),
        };
    assert_eq!(
        StructuralRewrite::PackedVectorPromotion.check_postconditions(
            input,
            &changed_call,
            Vec::new()
        ),
        Err(StructuralRewriteValidationError::PostconditionFailed {
            optimization: Optimization::SelectedPackedVectorPromotion,
            machine: input.functions[0].machine,
        })
    );

    // Every rewrite leaves references that resolve.
    let mut dangling = input.clone();
    dangling.functions[1].blocks[0].instructions[0].operands[0].virtual_register =
        VirtualRegisterId(99);
    assert_eq!(
        StructuralRewrite::AcyclicCallInlining.check_postconditions(input, &dangling, Vec::new()),
        Err(StructuralRewriteValidationError::MalformedOutput {
            optimization: Optimization::SelectedAcyclicCallInlining,
            machine: callee_machine,
            reason: "an operand names a missing register",
        })
    );

    // Neither rewrite may change the program's entry.
    let mut other_entry = input.clone();
    other_entry.entry = callee_machine;
    assert_eq!(
        StructuralRewrite::PackedVectorPromotion.check_postconditions(
            input,
            &other_entry,
            Vec::new()
        ),
        Err(StructuralRewriteValidationError::ProgramChanged {
            optimization: Optimization::SelectedPackedVectorPromotion
        })
    );
}

#[test]
fn structural_rewrites_inlines_multi_level_callee_with_edge_transfer_and_block_params_deterministically()
 {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedTerminator,
    };
    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let CallerAndCallee {
        caller, mut callee, ..
    } = caller_and_callee(&environment);
    let callee_b0 = semantic_vocabulary::BlockId::new(1).unwrap();
    let callee_b1 = semantic_vocabulary::BlockId::new(2).unwrap();
    let edge_e = semantic_vocabulary::EdgeId::new(250).unwrap();
    let edge_b = semantic_vocabulary::EdgeId::new(251).unwrap();
    let i64_type = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64)
            .unwrap(),
    );
    let param_reg = VirtualRegisterId(2);
    let param_val = semantic_vocabulary::ValueId::new(40).unwrap();
    Arc::make_mut(&mut callee.contracts).virtual_registers.push(
        selected_instructions::VirtualRegister {
            id: param_reg,
            scalar_type: i64_type,
            class: gp_class,
            origin: selected_instructions::VirtualRegisterOrigin::BlockParameter {
                source_value: param_val,
                block: SelectedBlockId(2),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    );
    let SelectedTerminator::Return {
        mut instruction,
        psi_return_edge,
    } = callee.blocks[1].terminator.clone()
    else {
        unreachable!()
    };
    instruction.operands[0].virtual_register = param_reg;
    callee.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(callee_b0),
            instructions: vec![callee.blocks[0].instructions[0].clone()],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: Some(edge_e),
                    block: SelectedBlockId(1),
                    source_target: callee_b1,
                    bindings: Vec::new(),
                    structural_bindings: vec![selected_instructions::SelectedStructuralBinding {
                        semantic: operation_operands::values::AbstractStructuralBinding {
                            parameter: semantic_vocabulary::PlaceId::new(1).unwrap(),
                            argument: terminal_psi::StructuralArgument::whole(
                                semantic_vocabulary::PlaceId::new(2).unwrap(),
                                terminal_psi::StructuralAccess::SharedBorrow,
                            ),
                        },
                        transport: selected_instructions::SelectedStructuralTransport::Unused,
                        source_indices: Vec::new(),
                    }],
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: edge_e,
                target: callee_b1,
            },
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation,
                    psi_edge: Some(edge_b),
                    block: SelectedBlockId(2),
                    source_target: callee_b1,
                    bindings: vec![selected_instructions::SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            parameter: param_val,
                            argument: semantic_vocabulary::ValueId::new(10).unwrap(),
                            scalar_type: i64_type,
                        },
                        transport: selected_instructions::SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(0),
                            parameter: param_reg,
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(callee_b1),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction,
                psi_return_edge,
            },
        },
    ]
    .into();

    let prog = program(NativeTarget::windows_x64(), vec![caller, callee]);
    let selected = selections(&[Optimization::SelectedAcyclicCallInlining]);
    let run = run_structural_rewrites(&prog, custody(&environment, &prog), &environment, &selected)
        .unwrap()
        .unwrap();
    validate_structural_rewrites(&run).unwrap();
    assert_eq!(calls(run.output(), 0), 0);
    assert!(run.output().functions[0].ids_are_positions());
}

fn validate_promotion_run(
    env: &ValidatedTargetRegisterEnvironment,
    target: NativeTarget,
    functions: Vec<SelectedFunction>,
) -> SelectedProgram {
    let prog = program(target, functions);
    let selected = selections(&[Optimization::SelectedPackedVectorPromotion]);
    let run = run_structural_rewrites(&prog, custody(env, &prog), env, &selected)
        .unwrap()
        .unwrap();
    validate_structural_rewrites(&run).unwrap();
    let rewritten = run.output_program(&prog);
    let live = selected_instruction_analyses::liveness::analyze_liveness(&rewritten).unwrap();
    selected_instruction_analyses::live_ranges::analyze_live_ranges(&rewritten, &live).unwrap();
    rewritten
}

fn make_scratch(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    inst: SelectedInstructionId,
    operand: u16,
) -> selected_instructions::VirtualRegister {
    selected_instructions::VirtualRegister {
        id,
        scalar_type: semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64)
                .unwrap(),
        ),
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: inst,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    }
}

fn entry_param(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    source_value: u64,
    parameter_index: usize,
) -> selected_instructions::VirtualRegister {
    selected_instructions::VirtualRegister {
        id,
        scalar_type: semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64)
                .unwrap(),
        ),
        class,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: semantic_vocabulary::ValueId::new(source_value).unwrap(),
            parameter_index,
        },
        definition_site: None,
        entry_fixed_view: None,
    }
}

fn build_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    row: &register_model::RegisterInstructionConstraint,
    regs: &[VirtualRegisterId],
) -> SelectedInstruction {
    selected_instruction_analyses::rewriting::instruction(id, kind, row, regs)
}

fn sem_succ(
    psi_edge: u64,
    target_block: SelectedBlockId,
    source_block: u64,
    bindings: Vec<selected_instructions::SelectedValueBinding>,
) -> selected_instructions::SelectedSuccessor {
    selected_instructions::SelectedSuccessor {
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        psi_edge: Some(semantic_vocabulary::EdgeId::new(psi_edge).unwrap()),
        block: target_block,
        source_target: semantic_vocabulary::BlockId::new(source_block).unwrap(),
        bindings,
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    }
}

fn build_loop_function(
    env: &ValidatedTargetRegisterEnvironment,
    slot_bytes: u32,
    swap_halves_in_body: bool,
) -> SelectedFunction {
    let keys = env.selected_keys();
    let fa_row = env.constraint(keys.frame_address.unwrap()).unwrap();
    let store64_row = env.constraint(keys.store64.unwrap()).unwrap();
    let load64_row = env.constraint(keys.load64.unwrap()).unwrap();
    let store_row = env.constraint(keys.store.unwrap()).unwrap();
    let add_row = env.constraint(keys.packed_add_i16x8.unwrap()).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
    let cbr_row = env.constraint(keys.conditional_branch).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot = selected_instructions::LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let cond = VirtualRegisterId(2);
    let c0 = VirtualRegisterId(3);
    let lp0 = VirtualRegisterId(4);
    let lp1 = VirtualRegisterId(5);
    let r0 = VirtualRegisterId(6);
    let r1 = VirtualRegisterId(7);

    let mut vregs = vec![
        entry_param(ext_in, gpr, 1, 0),
        entry_param(ext_out, gpr, 2, 1),
        entry_param(cond, gpr, 3, 2),
        make_scratch(c0, gpr, SelectedInstructionId(0), 0),
        make_scratch(lp0, gpr, SelectedInstructionId(1), 0),
    ];

    let mut b0_insts = vec![
        build_inst(
            SelectedInstructionId(0),
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            },
            mat_row,
            &[c0],
        ),
        build_inst(
            SelectedInstructionId(1),
            SelectedInstructionKind::FrameAddress {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_row,
            &[lp0],
        ),
    ];
    let mut next_id = 2u32;
    let words = slot_bytes / 8;
    for w in 0..words {
        b0_insts.push(build_inst(
            SelectedInstructionId(next_id),
            SelectedInstructionKind::Store64 {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: w * 8,
            },
            store64_row,
            &[c0],
        ));
        next_id += 1;
    }

    let term_jump_hdr = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::Jump,
        jump_row,
        &[],
    );
    next_id += 1;

    let cmp_inst = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::CompareI64Zero,
        cmp0_row,
        &[cond],
    );
    next_id += 1;
    let cbr_inst = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::ConditionalBranchNonZero,
        cbr_row,
        &[],
    );
    next_id += 1;

    let mut next_vid = 8u32;
    let mut b2_insts = Vec::new();
    if swap_halves_in_body {
        assert_eq!(slot_bytes, 32);
        let lp_hi = VirtualRegisterId(next_vid);
        next_vid += 1;
        let fa_hi_id = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_scratch(lp_hi, gpr, fa_hi_id, 0));
        b2_insts.push(build_inst(
            fa_hi_id,
            SelectedInstructionKind::FrameAddress {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 16,
            },
            fa_row,
            &[lp_hi],
        ));
        // Add ext_in into chunk 0 [0..16] and chunk 1 [16..32], then swap chunk 0 <-> chunk 1.
        b2_insts.push(build_inst(
            SelectedInstructionId(next_id),
            SelectedInstructionKind::PackedAddI16x8,
            add_row,
            &[lp0, ext_in, lp0],
        ));
        next_id += 1;
        b2_insts.push(build_inst(
            SelectedInstructionId(next_id),
            SelectedInstructionKind::PackedAddI16x8,
            add_row,
            &[lp_hi, ext_in, lp_hi],
        ));
        next_id += 1;
        let mut a_words = Vec::new();
        let mut b_words = Vec::new();
        for w in 0..2u32 {
            let va = VirtualRegisterId(next_vid);
            next_vid += 1;
            let lid = SelectedInstructionId(next_id);
            next_id += 1;
            vregs.push(make_scratch(va, gpr, lid, 1));
            b2_insts.push(build_inst(
                lid,
                SelectedInstructionKind::Load64 { byte_offset: w * 8 },
                load64_row,
                &[lp0, va],
            ));
            a_words.push(va);
        }
        for w in 0..2u32 {
            let vb = VirtualRegisterId(next_vid);
            next_vid += 1;
            let lid = SelectedInstructionId(next_id);
            next_id += 1;
            vregs.push(make_scratch(vb, gpr, lid, 1));
            b2_insts.push(build_inst(
                lid,
                SelectedInstructionKind::Load64 { byte_offset: w * 8 },
                load64_row,
                &[lp_hi, vb],
            ));
            b_words.push(vb);
        }
        for (w, &vb) in b_words.iter().enumerate() {
            b2_insts.push(build_inst(
                SelectedInstructionId(next_id),
                SelectedInstructionKind::Store {
                    byte_offset: (w as u32) * 8,
                    byte_size: 8,
                },
                store_row,
                &[lp0, vb],
            ));
            next_id += 1;
        }
        for (w, &va) in a_words.iter().enumerate() {
            b2_insts.push(build_inst(
                SelectedInstructionId(next_id),
                SelectedInstructionKind::Store {
                    byte_offset: (w as u32) * 8,
                    byte_size: 8,
                },
                store_row,
                &[lp_hi, va],
            ));
            next_id += 1;
        }
    } else {
        b2_insts.push(build_inst(
            SelectedInstructionId(next_id),
            SelectedInstructionKind::PackedAddI16x8,
            add_row,
            &[lp0, ext_in, lp0],
        ));
        next_id += 1;
    }

    let term_jump_back = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::Jump,
        jump_row,
        &[],
    );
    next_id += 1;

    let fa1_id = SelectedInstructionId(next_id);
    next_id += 1;
    let l0_id = SelectedInstructionId(next_id);
    next_id += 1;
    let l1_id = SelectedInstructionId(next_id);
    next_id += 1;
    vregs.push(make_scratch(lp1, gpr, fa1_id, 0));
    vregs.push(make_scratch(r0, gpr, l0_id, 1));
    vregs.push(make_scratch(r1, gpr, l1_id, 1));
    let b3_insts = vec![
        build_inst(
            fa1_id,
            SelectedInstructionKind::FrameAddress {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_row,
            &[lp1],
        ),
        build_inst(
            l0_id,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_row,
            &[lp1, r0],
        ),
        build_inst(
            l1_id,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            load64_row,
            &[lp1, r1],
        ),
        build_inst(
            SelectedInstructionId(next_id),
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_row,
            &[ext_out, r0],
        ),
        build_inst(
            SelectedInstructionId(next_id + 1),
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            store_row,
            &[ext_out, r1],
        ),
    ];
    next_id += 2;
    let ret_inst = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::ReturnScalar,
        ret_row,
        &[cond],
    );

    SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: slot_bytes,
                alignment: 16,
            }],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: b0_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: term_jump_hdr,
                    successor: sem_succ(1, SelectedBlockId(1), 2, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![cmp_inst],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: cbr_inst,
                    when_nonzero: sem_succ(2, SelectedBlockId(2), 3, Vec::new()),
                    when_zero: sem_succ(3, SelectedBlockId(3), 4, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: b2_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: term_jump_back,
                    successor: sem_succ(4, SelectedBlockId(1), 2, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: b3_insts,
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst,
                    psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                },
            },
        ]
        .into(),
    }
}

#[test]
fn promotes_loop_carried_lanes_slot_via_block_parameters_on_aarch64_and_x86_64() {
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let func = build_loop_function(&env, 16, false);
        let rewritten = validate_promotion_run(&env, target, vec![func]);
        let out = &rewritten.plan.functions[0];

        let vec_params: Vec<_> = out
            .virtual_registers
            .iter()
            .filter(|r| {
                matches!(r.origin, VirtualRegisterOrigin::BlockParameter { .. })
                    && r.scalar_type
                        == semantic_vocabulary::ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                128,
                            )
                            .unwrap(),
                        )
            })
            .collect();
        assert!(
            !vec_params.is_empty(),
            "expected VECTOR128 BlockParameters for {target:?}"
        );

        let all_kinds: Vec<_> = out
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter().map(|i| i.kind))
            .collect();
        assert!(
            all_kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg),
            "target={target:?}, kinds={all_kinds:?}"
        );
        // Body (block 2) should have zero Store64/Load64/PackedStore128 stack traffic.
        let body_kinds: Vec<_> = out.blocks[2].instructions.iter().map(|i| i.kind).collect();
        assert!(
            !body_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Store64 { .. }
                    | SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
            )),
            "expected zero stack round-trips in loop body on {target:?}, body={body_kinds:?}"
        );
    }
}

#[test]
fn handles_loop_swap_and_critical_branch_interference_safely() {
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let func = build_loop_function(&env, 32, true);
        let rewritten = validate_promotion_run(&env, target, vec![func]);
        let out = &rewritten.plan.functions[0];
        let body_kinds: Vec<_> = out.blocks[2].instructions.iter().map(|i| i.kind).collect();
        // Both vector additions stay in registers with zero stack traffic; `aegraph`
        // may fold the swap's `PackedCopy128Reg` directly into the `PackedAddI16x8Reg`
        // destination registers on the backedge.
        assert_eq!(
            body_kinds
                .iter()
                .filter(|k| **k == SelectedInstructionKind::PackedAddI16x8Reg)
                .count(),
            2,
            "expected two register-promoted PackedAddI16x8Reg ops on loop swap on {target:?}, body={body_kinds:?}"
        );
        assert!(
            !body_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Store64 { .. }
                    | SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
            )),
            "expected zero stack round-trips on loop swap on {target:?}, body={body_kinds:?}"
        );

        // Synthetic target lacking `packed_copy_128_reg` falls back cleanly to local slot.
        let mut no_copy_keys = env.selected_keys();
        no_copy_keys.packed_copy_128_reg = None;
        let fallback_env = env.with_selected_keys_for_test(no_copy_keys);
        let fallback_func = build_loop_function(&fallback_env, 32, true);
        let fallback_out = validate_promotion_run(&fallback_env, target, vec![fallback_func]);
        assert!(
            !fallback_out.plan.functions[0]
                .virtual_registers
                .iter()
                .any(|r| {
                    matches!(r.origin, VirtualRegisterOrigin::BlockParameter { .. })
                        && r.scalar_type
                            == semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    128,
                                )
                                .unwrap(),
                            )
                })
        );
    }
}

#[test]
fn flushes_vector_slot_around_calls_in_multi_block_cfg() {
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let CallerAndCallee {
            mut caller, callee, ..
        } = caller_and_callee(&env);
        let fa_row = env.constraint(keys.frame_address.unwrap()).unwrap();
        let store64_row = env.constraint(keys.store64.unwrap()).unwrap();
        let add_row = env.constraint(keys.packed_add_i16x8.unwrap()).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let cbr_row = env.constraint(keys.conditional_branch).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let gpr = fa_row.operands[0].class;

        let slot = selected_instructions::LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let call_inst = caller.blocks[0]
            .instructions
            .iter()
            .find(|i| matches!(i.kind, SelectedInstructionKind::CallScalar { .. }))
            .unwrap()
            .clone();
        let caller_call_contract = caller.calls[0].clone();
        let mut next_vid = caller
            .virtual_registers
            .iter()
            .map(|r| r.id.0)
            .max()
            .unwrap_or(0)
            + 1;
        let ext_in = VirtualRegisterId(next_vid);
        next_vid += 1;
        let cond = VirtualRegisterId(next_vid);
        next_vid += 1;
        let c0 = VirtualRegisterId(next_vid);
        next_vid += 1;
        let lp = VirtualRegisterId(next_vid);

        let mut vregs = caller.virtual_registers.clone();
        vregs.push(entry_param(ext_in, gpr, 50, 1));
        vregs.push(entry_param(cond, gpr, 51, 2));
        let mut next_iid = 500u32;
        let mat_id = SelectedInstructionId(next_iid);
        next_iid += 1;
        let fa_id = SelectedInstructionId(next_iid);
        next_iid += 1;
        vregs.push(make_scratch(c0, gpr, mat_id, 0));
        vregs.push(make_scratch(lp, gpr, fa_id, 0));

        let init_insts = vec![
            build_inst(
                mat_id,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(0),
                },
                mat_row,
                &[c0],
            ),
            build_inst(
                fa_id,
                SelectedInstructionKind::FrameAddress {
                    slot: selected_instructions::FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                fa_row,
                &[lp],
            ),
            build_inst(
                SelectedInstructionId(next_iid),
                SelectedInstructionKind::Store64 {
                    slot: selected_instructions::FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                store64_row,
                &[c0],
            ),
            build_inst(
                SelectedInstructionId(next_iid + 1),
                SelectedInstructionKind::Store64 {
                    slot: selected_instructions::FrameStorageSlotId::Local(slot),
                    byte_offset: 8,
                },
                store64_row,
                &[c0],
            ),
        ];
        next_iid += 2;
        let j0 = build_inst(
            SelectedInstructionId(next_iid),
            SelectedInstructionKind::Jump,
            jump_row,
            &[],
        );
        next_iid += 1;
        let cmp_i = build_inst(
            SelectedInstructionId(next_iid),
            SelectedInstructionKind::CompareI64Zero,
            cmp0_row,
            &[cond],
        );
        next_iid += 1;
        let cbr_i = build_inst(
            SelectedInstructionId(next_iid),
            SelectedInstructionKind::ConditionalBranchNonZero,
            cbr_row,
            &[],
        );
        next_iid += 1;
        let mut body_insts = vec![build_inst(
            SelectedInstructionId(next_iid),
            SelectedInstructionKind::PackedAddI16x8,
            add_row,
            &[lp, ext_in, lp],
        )];
        next_iid += 1;
        for i in &caller.blocks[0].instructions {
            if i.id != call_inst.id {
                body_insts.push(i.clone());
            }
        }
        body_insts.push(call_inst.clone());
        let j1 = build_inst(
            SelectedInstructionId(next_iid),
            SelectedInstructionKind::Jump,
            jump_row,
            &[],
        );
        next_iid += 1;
        let ret_i = build_inst(
            SelectedInstructionId(next_iid),
            SelectedInstructionKind::ReturnScalar,
            ret_row,
            &[cond],
        );

        caller.contracts = Arc::new(SelectedFunctionContracts {
            local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            calls: vec![caller_call_contract],
            virtual_registers: vregs,
            ..(*caller.contracts).clone()
        });
        caller.entry_block = SelectedBlockId(0);
        caller.blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: init_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: j0,
                    successor: sem_succ(1, SelectedBlockId(1), 2, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![cmp_i],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: cbr_i,
                    when_nonzero: sem_succ(2, SelectedBlockId(2), 3, Vec::new()),
                    when_zero: sem_succ(3, SelectedBlockId(3), 4, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: body_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: j1,
                    successor: sem_succ(4, SelectedBlockId(1), 2, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: ret_i,
                    psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                },
            },
        ]
        .into();

        let rewritten = validate_promotion_run(&env, target, vec![caller, callee]);
        let out = &rewritten.plan.functions[0];
        // Loop header must NOT receive a VECTOR128 BlockParameter across the call-containing cycle.
        assert!(!out.virtual_registers.iter().any(|r| {
            matches!(r.origin, VirtualRegisterOrigin::BlockParameter { .. })
                && r.scalar_type
                    == semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            128,
                        )
                        .unwrap(),
                    )
        }));
    }
}

#[test]
fn negative_escape_preserves_slot_when_address_reaches_call_or_unknown_read() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let fa_row = env.constraint(keys.frame_address.unwrap()).unwrap();
    let store64_row = env.constraint(keys.store64.unwrap()).unwrap();
    let add_row = env.constraint(keys.packed_add_i16x8.unwrap()).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot = selected_instructions::LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let ext_in = VirtualRegisterId(0);
    let c0 = VirtualRegisterId(1);
    let lp = VirtualRegisterId(2);
    let p_arg = VirtualRegisterId(3);
    let v_arg = semantic_vocabulary::ValueId::new(10).unwrap();
    let v_par = semantic_vocabulary::ValueId::new(11).unwrap();
    let gpr_ty = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64)
            .unwrap(),
    );

    let vregs = vec![
        entry_param(ext_in, gpr, 1, 0),
        make_scratch(c0, gpr, SelectedInstructionId(0), 0),
        VirtualRegister {
            id: lp,
            scalar_type: gpr_ty,
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: v_arg,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: p_arg,
            scalar_type: gpr_ty,
            class: gpr,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: v_par,
                block: SelectedBlockId(1),
                parameter_index: 0,
            },
            definition_site: Some(
                operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                    block: semantic_vocabulary::BlockId::new(2).unwrap(),
                    position: 0,
                },
            ),
            entry_fixed_view: None,
        },
    ];

    let b0_insts = vec![
        build_inst(
            SelectedInstructionId(0),
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            },
            mat_row,
            &[c0],
        ),
        build_inst(
            SelectedInstructionId(1),
            SelectedInstructionKind::FrameAddress {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_row,
            &[lp],
        ),
        build_inst(
            SelectedInstructionId(2),
            SelectedInstructionKind::Store64 {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            store64_row,
            &[c0],
        ),
        build_inst(
            SelectedInstructionId(3),
            SelectedInstructionKind::Store64 {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 8,
            },
            store64_row,
            &[c0],
        ),
        build_inst(
            SelectedInstructionId(4),
            SelectedInstructionKind::PackedAddI16x8,
            add_row,
            &[lp, ext_in, lp],
        ),
    ];

    let escape_binding = selected_instructions::SelectedValueBinding {
        semantic: operation_operands::values::ValueBinding {
            argument: v_arg,
            parameter: v_par,
            scalar_type: gpr_ty,
        },
        transport: selected_instructions::SelectedValueTransport::Registers {
            argument: lp,
            parameter: p_arg,
        },
    };
    let func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: b0_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: build_inst(
                        SelectedInstructionId(5),
                        SelectedInstructionKind::Jump,
                        jump_row,
                        &[],
                    ),
                    successor: sem_succ(1, SelectedBlockId(1), 2, vec![escape_binding]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: build_inst(
                        SelectedInstructionId(6),
                        SelectedInstructionKind::ReturnScalar,
                        ret_row,
                        &[p_arg],
                    ),
                    psi_return_edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
                },
            },
        ]
        .into(),
    };
    let rewritten = validate_promotion_run(&env, NativeTarget::linux_arm64(), vec![func]);
    let b0_kinds: Vec<_> = rewritten.plan.functions[0].blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    // Escaped slot stays coherent in memory: retains local_storage_slots, Store64,
    // and commits PackedStore128 instead of keeping deferred/BlockParameter state.
    assert_eq!(rewritten.plan.functions[0].local_storage_slots.len(), 1);
    assert!(
        b0_kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 }
                | SelectedInstructionKind::PackedStore128Frame { byte_offset: 0, .. }
        )),
        "kinds={b0_kinds:?}"
    );
    assert!(
        b0_kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::Store64 { .. }))
            .count()
            == 2,
        "kinds={b0_kinds:?}"
    );
}

#[test]
fn baseline_simd_skips_non_simd_programs_with_empty_selections() {
    let (environment, mut prog) = caller_and_callee_program();
    let before = Arc::clone(&prog.plan);
    crate::selected_rewrites::call_inlining::normalize_baseline_simd(
        &mut prog,
        &environment,
        &selections(&[]),
    )
    .unwrap();
    assert!(Arc::ptr_eq(&before, &prog.plan));
    assert_eq!(calls(&prog.plan, 0), 1);
}

#[test]
fn baseline_simd_skips_empty_selections_and_promotes_when_selected() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let add_row = environment
        .constraint(keys.packed_add_i16x8.unwrap())
        .unwrap();
    let fa_row = environment.constraint(keys.frame_address.unwrap()).unwrap();
    let gp_class = fa_row.operands[0].class;

    let CallerAndCallee {
        caller, mut callee, ..
    } = caller_and_callee(&environment);
    let slot = selected_instructions::LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_ptr = VirtualRegisterId(callee.virtual_registers.len() as u32);
    let fa_id = SelectedInstructionId(10);
    let packed_id = SelectedInstructionId(11);
    let packed_out_id = SelectedInstructionId(12);
    let arg_reg = VirtualRegisterId(0);

    let callee_contracts = Arc::make_mut(&mut callee.contracts);
    callee_contracts
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
        });
    let u64_type = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    callee_contracts.virtual_registers.push(VirtualRegister {
        id: slot_ptr,
        scalar_type: u64_type,
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: fa_id,
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    callee.blocks[0].instructions.extend([
        build_inst(
            fa_id,
            SelectedInstructionKind::FrameAddress {
                slot: selected_instructions::FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_row,
            &[slot_ptr],
        ),
        build_inst(
            packed_id,
            SelectedInstructionKind::PackedAddI16x8,
            add_row,
            &[arg_reg, arg_reg, slot_ptr],
        ),
        build_inst(
            packed_out_id,
            SelectedInstructionKind::PackedAddI16x8,
            add_row,
            &[slot_ptr, arg_reg, arg_reg],
        ),
    ]);
    selected_instructions::compaction::renumber_function(&mut callee);

    let mut prog = program(NativeTarget::linux_x64(), vec![caller, callee]);
    let raw_functions: Vec<SelectedFunction> = prog.plan.functions.iter().cloned().collect();
    let before_empty = Arc::clone(&prog.plan);
    crate::selected_rewrites::call_inlining::normalize_baseline_simd(
        &mut prog,
        &environment,
        &selections(&[]),
    )
    .unwrap();
    assert!(
        Arc::ptr_eq(&before_empty, &prog.plan),
        "empty selection must leave packed SIMD programs literally untouched"
    );
    assert_eq!(
        calls(&prog.plan, 0),
        1,
        "empty selection must not inline leaf SIMD callee"
    );
    assert!(
        run_structural_rewrites(
            &prog,
            custody(&environment, &prog),
            &environment,
            &selections(&[]),
        )
        .unwrap()
        .is_none(),
        "empty selection must still produce no StructuralRewriteRun"
    );

    // Selecting optimization flags on the unnormalized program still passes replay validation cleanly,
    // and standalone `SelectedAcyclicCallInlining` (without `SelectedPackedVectorPromotion`) still
    // promotes inlined leaf SIMD ops into 128-bit vector registers instead of leaving them in memory.
    for opt in [
        Optimization::SelectedAcyclicCallInlining,
        Optimization::SelectedPackedVectorPromotion,
    ] {
        let mut p = program(NativeTarget::linux_x64(), raw_functions.clone());
        let sel = selections(&[opt]);
        crate::selected_rewrites::call_inlining::normalize_baseline_simd(
            &mut p,
            &environment,
            &sel,
        )
        .unwrap();
        let run = run_structural_rewrites(&p, custody(&environment, &p), &environment, &sel)
            .unwrap()
            .unwrap();
        assert_eq!(validate_structural_rewrites(&run), Ok(()));
        assert_eq!(
            calls(run.output(), 0),
            0,
            "{opt:?}: expected leaf SIMD callee inlined"
        );
        let out_kinds: Vec<_> = run.output().functions[0]
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter().map(|i| i.kind))
            .collect();
        assert!(
            out_kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg),
            "{opt:?}: expected promoted PackedAddI16x8Reg in caller, got {out_kinds:?}"
        );
        assert!(
            !out_kinds.contains(&SelectedInstructionKind::PackedAddI16x8),
            "{opt:?}: unexpected unpromoted PackedAddI16x8 in caller, got {out_kinds:?}"
        );
    }

    // Selecting both `SelectedAcyclicCallInlining` and `SelectedPackedVectorPromotion` defers both
    // leaf inlining and vector promotion to `run_structural_rewrites`.
    {
        let mut both = program(NativeTarget::linux_x64(), raw_functions.clone());
        let before_both = Arc::clone(&both.plan);
        let sel = selections(&[
            Optimization::SelectedAcyclicCallInlining,
            Optimization::SelectedPackedVectorPromotion,
        ]);
        crate::selected_rewrites::call_inlining::normalize_baseline_simd(
            &mut both,
            &environment,
            &sel,
        )
        .unwrap();
        assert!(
            Arc::ptr_eq(&before_both, &both.plan),
            "baseline SIMD must defer when both inlining and vector promotion are selected"
        );
        let run = run_structural_rewrites(&both, custody(&environment, &both), &environment, &sel)
            .unwrap()
            .unwrap();
        assert_eq!(validate_structural_rewrites(&run), Ok(()));
    }

    // When the entry contract forbids opportunistic vector registers (for
    // example an interrupt handler that does not save/restore XMM), neither
    // baseline SIMD normalization nor SelectedPackedVectorPromotion may
    // promote instructions, and replay validation stays deterministic.
    let mut restricted = program(NativeTarget::linux_x64(), raw_functions);
    let restricted_plan = Arc::make_mut(&mut restricted.plan);
    restricted_plan.contracts = Arc::new(
        (*restricted_plan.contracts)
            .clone()
            .with_opportunistic_vector_registers(false),
    );
    let before_restricted = Arc::clone(&restricted.plan);
    crate::selected_rewrites::call_inlining::normalize_baseline_simd(
        &mut restricted,
        &environment,
        &selections(&[]),
    )
    .unwrap();
    assert!(Arc::ptr_eq(&before_restricted, &restricted.plan));
    let promo_sel = selections(&[Optimization::SelectedPackedVectorPromotion]);
    let run = run_structural_rewrites(
        &restricted,
        custody(&environment, &restricted),
        &environment,
        &promo_sel,
    )
    .unwrap()
    .unwrap();
    assert_eq!(**run.output(), *before_restricted);
    assert_eq!(validate_structural_rewrites(&run), Ok(()));
}

#[test]
fn byte_loops_require_avx2_deployment_and_opportunistic_vector_promotion() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let copy_row = environment.constraint(keys.copy_bytes.unwrap()).unwrap();
    let zero_row = environment.constraint(keys.zero_bytes.unwrap()).unwrap();
    let gpr_class = zero_row.operands[0].class;

    let CallerAndCallee { mut callee, .. } = caller_and_callee(&environment);
    let base_vreg = callee.virtual_registers.len() as u32;
    let src = VirtualRegisterId(0);
    let dst = VirtualRegisterId(0);
    let count = VirtualRegisterId(0);
    let cursor = VirtualRegisterId(base_vreg);
    let tmp = VirtualRegisterId(base_vreg + 1);
    let zero_id = SelectedInstructionId(10);
    let copy_id = SelectedInstructionId(11);
    let u64_type = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let callee_contracts = Arc::make_mut(&mut callee.contracts);
    for (id, inst, operand) in [(cursor, zero_id, 2), (tmp, copy_id, 4)] {
        callee_contracts.virtual_registers.push(VirtualRegister {
            id,
            scalar_type: u64_type,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }
    callee.blocks[0].instructions.extend([
        build_inst(
            zero_id,
            SelectedInstructionKind::ZeroBytes,
            zero_row,
            &[dst, count, cursor],
        ),
        build_inst(
            copy_id,
            SelectedInstructionKind::CopyBytes,
            copy_row,
            &[src, dst, count, cursor, tmp],
        ),
    ]);
    selected_instructions::compaction::renumber_function(&mut callee);

    let deployment = |feature, allow_vectors| {
        let mut hosted = program(NativeTarget::linux_x64(), vec![callee.clone()]);
        let plan = Arc::make_mut(&mut hosted.plan);
        plan.contracts = Arc::new(
            (*plan.contracts)
                .clone()
                .with_x86_deployment_features(target::X86FeatureSet::from_feature(feature))
                .with_opportunistic_vector_registers(allow_vectors),
        );
        hosted
    };
    let hosted = deployment(target::X86TargetFeature::Avx2, true);
    let promo_sel = selections(&[Optimization::SelectedPackedVectorPromotion]);
    let run = run_structural_rewrites(
        &hosted,
        custody(&environment, &hosted),
        &environment,
        &promo_sel,
    )
    .unwrap()
    .unwrap();
    let hosted_kinds: Vec<_> = run.output().functions[0].blocks[0]
        .instructions
        .iter()
        .map(|inst| inst.kind)
        .collect();
    assert!(hosted_kinds.contains(&SelectedInstructionKind::VectorZeroBytes));
    assert!(hosted_kinds.contains(&SelectedInstructionKind::VectorCopyBytes));
    assert!(hosted_kinds.contains(&SelectedInstructionKind::VZeroUpper));
    assert!(!hosted_kinds.contains(&SelectedInstructionKind::ZeroBytes));
    assert!(!hosted_kinds.contains(&SelectedInstructionKind::CopyBytes));
    for inst in &run.output().functions[0].blocks[0].instructions {
        if matches!(
            inst.kind,
            SelectedInstructionKind::VectorZeroBytes | SelectedInstructionKind::VectorCopyBytes
        ) {
            let row = environment.constraint(inst.constraint).unwrap();
            assert_eq!(inst.implicit_uses, row.implicit_uses);
            assert_eq!(inst.implicit_defs, row.implicit_defs);
            assert_eq!(inst.clobbers, row.clobbers);
        }
    }
    assert_eq!(validate_structural_rewrites(&run), Ok(()));

    // SSE-only deployments and AVX2 entries without vector permission
    // must both keep scalar byte loops and avoid VZEROUPPER.
    for restricted in [
        deployment(target::X86TargetFeature::Sse4_1, true),
        deployment(target::X86TargetFeature::Avx2, false),
    ] {
        let restricted_run = run_structural_rewrites(
            &restricted,
            custody(&environment, &restricted),
            &environment,
            &promo_sel,
        )
        .unwrap()
        .unwrap();
        let restricted_kinds: Vec<_> = restricted_run.output().functions[0].blocks[0]
            .instructions
            .iter()
            .map(|inst| inst.kind)
            .collect();
        assert!(restricted_kinds.contains(&SelectedInstructionKind::ZeroBytes));
        assert!(restricted_kinds.contains(&SelectedInstructionKind::CopyBytes));
        assert!(!restricted_kinds.contains(&SelectedInstructionKind::VectorZeroBytes));
        assert!(!restricted_kinds.contains(&SelectedInstructionKind::VectorCopyBytes));
        assert!(!restricted_kinds.contains(&SelectedInstructionKind::VZeroUpper));
        assert_eq!(validate_structural_rewrites(&restricted_run), Ok(()));
    }

    // Disabling SelectedPackedVectorPromotion leaves both loops scalar.
    assert!(
        run_structural_rewrites(
            &hosted,
            custody(&environment, &hosted),
            &environment,
            &selections(&[]),
        )
        .unwrap()
        .is_none()
    );
}

#[test]
fn fully_inlined_bodies_stay_published_for_external_entries_and_boundary_owners() {
    use target_vocabulary::{
        LegalizedFunctionAbi, NativeExecutionFacts, NativeExecutionRoots,
        NativeFunctionPublication, NativePublicationFacts,
    };
    let (environment, mut program) = caller_and_callee_program();
    let selected = selections(&[Optimization::SelectedAcyclicCallInlining]);
    let custody = custody(&environment, &program);
    let entry = program.plan.entry;
    let helper = program.plan.functions[1].machine;
    let call_plan = program.plan.functions[0].calls[0].call.call_plan.clone();
    let abis = [entry, helper].map(|machine| LegalizedFunctionAbi {
        ordinary_entry: None,
        machine,
        call_plan: call_plan.clone(),
        entry_scalar_codecs: Vec::new(),
        scalar_parameters: Vec::new(),
        structural_parameters: Vec::new(),
        scalar: None,
        mixed_structural_scalar: None,
        assembly_return: None,
        assembly_register_versions: Vec::new(),
        assembly_hardware_entry: None,
    });
    let publication = [entry, helper].map(|machine| NativeFunctionPublication {
        machine,
        operation_count: 0,
        sites: Vec::new(),
        call_targets: Vec::new(),
        byte_literals: Vec::new(),
    });
    let summary = Arc::new(
        target_vocabulary::execution_facts::ReachableCallableInvocations {
            roots: vec![entry],
            reached_machines: vec![entry, helper],
            invocations: Vec::new(),
            inputs: Vec::new(),
        },
    );
    let execution = NativeExecutionFacts::seal(
        NativeExecutionRoots {
            psi: custody.psi,
            optimization_unit: custody.optimization_unit,
            work_schedule: custody.work_schedule,
            selection: custody.selection,
            budget_per_pass: custody.budget_per_pass,
            entry,
        },
        Arc::clone(&summary),
        Vec::new(),
    )
    .unwrap();
    for (exclusions, boundary_owners, retained) in [
        (vec![], vec![], false),
        (vec![helper], vec![], true),
        (vec![], vec![helper], true),
    ] {
        let contracts = selected_instructions::SelectedProgramContracts::new(
            Default::default(),
            None,
            Arc::from(abis.clone()),
            NativePublicationFacts::seal_with_boundary_owners(
                publication.clone().into(),
                Default::default(),
                boundary_owners,
            )
            .unwrap(),
            Some(execution.clone()),
        )
        .unwrap();
        Arc::make_mut(&mut program.plan).contracts = Arc::new(
            contracts
                .clone()
                .with_entry_exclusions(exclusions, &summary),
        );
        let run = run_structural_rewrites(&program, custody, &environment, &selected)
            .unwrap()
            .unwrap();
        assert_eq!(validate_structural_rewrites(&run), Ok(()));
        let output = run.output();
        assert_eq!(calls(output, 0), 0);
        assert!(output.function(entry).is_some());
        assert_eq!(output.function(helper).is_some(), retained);
        assert!(output.contracts.function_abi(helper).is_some());
        assert_eq!(output.contracts.publication(), contracts.publication());
    }
}

#[test]
fn pressure_rule_uses_the_function_budget_without_calls() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let function = crate::pressure_order::tests::load_fold();
    let input = program(environment.target(), vec![function]);
    let mut evidence = custody(&environment, &input);
    evidence.budget_per_pass =
        optimization_core::OptimizationWorkBudget::new(65536, 8, 65536, 4, 1).unwrap();
    let selection = selections(&[Optimization::SelectedPressureAwareScheduling]);
    let result = run_structural_rewrites(&input, evidence, &environment, &selection)
        .unwrap()
        .unwrap();
    let rows = &result.output().functions[0].blocks[0].instructions;
    assert!(
        rows.iter()
            .position(|row| row.kind == SelectedInstructionKind::WrappingAddI64)
            .unwrap()
            < 14
    );
}

#[test]
fn graph_search_preserves_function_order_and_scalar_cleanup_shares_canonical_bodies() {
    let (environment, program) = caller_and_callee_program();
    let selected = selections(&[
        Optimization::SelectedScalarCleanup,
        Optimization::SelectedBoundedExactExtraction,
        Optimization::SelectedPlacementRevisiting,
    ]);
    let run_with = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let run = run_structural_rewrites(
                    &program,
                    custody(&environment, &program),
                    &environment,
                    &selected,
                )
                .unwrap()
                .unwrap();
                let cleanup = &run.steps[0];
                assert_eq!(cleanup.rewrite, StructuralRewrite::ScalarCleanup);
                for index in 0..program.plan.functions.len() {
                    assert!(
                        cleanup
                            .output
                            .functions
                            .shares_function_storage(&cleanup.input.functions, index,)
                    );
                }
                assert_eq!(validate_structural_rewrites(&run), Ok(()));
                Arc::clone(run.output())
            })
    };
    assert_eq!(run_with(1), run_with(2));
}

#[test]
fn successive_machines_use_their_own_cfg_and_entry_proofs() {
    use target::{X86FeatureSet, X86TargetFeature};
    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let mut function = build_loop_function(&environment, 16, false);
    let contracts = crate::machine_fixture::machine_contracts(
        environment.target(),
        function.machine,
        calling_conventions::CallingPolicy::MicrosoftX64,
    );
    let mut machines = MachineContexts::new(&contracts, &environment);
    let feature = X86TargetFeature::Avx2;
    let guarded = X86FeatureSet::from_feature(feature);
    let body = SelectedBlockId(2);
    let initial = machines.for_function(&function, guarded).unwrap();
    assert!(initial.x86_features_at_block(body).contains(feature));
    // Bypass the loop body without changing its ID or the entry features.
    let SelectedTerminator::ConditionalBranch {
        when_nonzero,
        when_zero,
        ..
    } = &mut function.blocks[1].terminator
    else {
        unreachable!()
    };
    *when_nonzero = when_zero.clone();
    let revised = machines.for_function(&function, guarded).unwrap();
    assert!(!revised.x86_features_at_block(body).contains(feature));
    assert!(
        revised
            .x86_features_at_block(function.entry_block)
            .contains(feature)
    );
    let ordinary = machines
        .for_function(&function, X86FeatureSet::EMPTY)
        .unwrap();
    assert!(
        !ordinary
            .x86_features_at_block(function.entry_block)
            .contains(feature)
    );
    Arc::make_mut(&mut function.contracts).machine = MachineId::new(2).unwrap();
    assert!(
        machines
            .for_function(&function, X86FeatureSet::EMPTY)
            .is_none()
    );
}

fn benchmark_machine(
    environment: &ValidatedTargetRegisterEnvironment,
    number: u64,
    graph: bool,
) -> SelectedFunction {
    let swap = number.is_multiple_of(3);
    let mut function = build_loop_function(environment, if swap { 32 } else { 16 }, swap);
    let contracts = Arc::make_mut(&mut function.contracts);
    contracts.machine = MachineId::new(number).unwrap();
    let row = environment
        .constraint(environment.selected_keys().add_i64)
        .unwrap();
    let exit = &mut function.blocks[3];
    let SelectedTerminator::Return { instruction, .. } = &mut exit.terminator else {
        unreachable!()
    };
    let mut value = if graph {
        // Both sums leave this region. Folding the two offsets
        // into the same base can require saving that base during placement.
        let keys = environment.selected_keys();
        let mut add_offset = |source, offset| {
            let result = VirtualRegisterId(contracts.virtual_registers.len() as u32);
            contracts.virtual_registers.push(make_scratch(
                result,
                row.operands[2].class,
                instruction.id,
                1,
            ));
            exit.instructions.push(build_inst(
                instruction.id,
                SelectedInstructionKind::WrappingAddI64Immediate { offset },
                environment.constraint(keys.add_i64_immediate).unwrap(),
                &[source, result],
            ));
            instruction.id.0 += 1;
            result
        };
        let first = add_offset(VirtualRegisterId(2), 1);
        let second = add_offset(first, 19);
        exit.instructions.push(build_inst(
            instruction.id,
            SelectedInstructionKind::Store {
                byte_offset: 16,
                byte_size: 8,
            },
            environment.constraint(keys.store.unwrap()).unwrap(),
            &[VirtualRegisterId(1), first],
        ));
        instruction.id.0 += 1;
        second
    } else {
        VirtualRegisterId(2)
    };
    let length = if !graph {
        number % 24
    } else if number.is_multiple_of(32) {
        512
    } else {
        32 + number % 48
    };
    // A shift feeds two adds. Plain chains exercise fixed graphs too.
    let mut shared = value;
    let reuse_shift = graph && number % 4 != 3;
    for index in 0..length {
        let result = VirtualRegisterId(contracts.virtual_registers.len() as u32);
        let shift = reuse_shift && index % 6 == 1;
        contracts.virtual_registers.push(make_scratch(
            result,
            row.operands[2].class,
            instruction.id,
            if shift { 1 } else { 2 },
        ));
        let input = VirtualRegisterId(6 + (index % 2) as u32);
        let operation = if shift {
            shared = result;
            build_inst(
                instruction.id,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                environment
                    .constraint(environment.selected_keys().extend_integer_word)
                    .unwrap(),
                &[value, result],
            )
        } else {
            let right = if reuse_shift && index % 6 == 4 {
                shared
            } else {
                input
            };
            build_inst(
                instruction.id,
                SelectedInstructionKind::WrappingAddI64,
                row,
                &[value, right, result],
            )
        };
        exit.instructions.push(operation);
        instruction.id.0 += 1;
        value = result;
    }
    *instruction = build_inst(
        instruction.id,
        SelectedInstructionKind::ReturnScalar,
        environment
            .constraint(environment.selected_keys().return_i64)
            .unwrap(),
        &[value],
    );
    function
}

#[test]
fn cold_selected_rewrites() {
    measure_selected_rewrites(false, "OMEGA_SELECTED_BENCH_OUTPUT");
}

#[test]
fn cold_graph_rewrites() {
    measure_selected_rewrites(true, "OMEGA_GRAPH_BENCH_OUTPUT");
}

fn measure_selected_rewrites(graph: bool, output_variable: &str) {
    use std::time::Instant;
    // Set the corresponding output path for repetitions and cross-revision comparison.
    let dump = std::env::var_os(output_variable);
    let (functions_per_run, parallel_workers, repetitions) = match (dump.is_some(), graph) {
        (false, false) => (24, 2, 1),
        (false, true) => (32, 2, 1),
        (true, false) => (768, 16, 6),
        (true, true) => (224, 16, 3),
    };
    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let selected = selections(&[
        Optimization::SelectedScalarCleanup,
        Optimization::SelectedAcyclicCallInlining,
        Optimization::SelectedPackedVectorPromotion,
        Optimization::SelectedLoopOptimization,
        Optimization::SelectedBoundedExactExtraction,
        Optimization::SelectedPlacementRevisiting,
        Optimization::SelectedReductionReassociation,
        Optimization::SelectedPressureAwareScheduling,
    ]);
    let mut reference = None;
    let mut reference_events = None;
    let mut reference_bytes = None;
    for workers in [1, parallel_workers] {
        let mut samples = Vec::new();
        let mut instructions = 0usize;
        for trial in 0..=repetitions {
            let functions = (1..=functions_per_run)
                .map(|number| benchmark_machine(&environment, number, graph))
                .collect();
            let mut input = program(environment.target(), functions);
            instructions = input
                .plan
                .functions
                .iter()
                .flat_map(|function| function.blocks.iter())
                .map(|block| block.instructions.len() + 1)
                .sum();
            let mut evidence = custody(&environment, &input);
            evidence.budget_per_pass =
                optimization_core::OptimizationWorkBudget::new(65536, 256, 65536, 64, 1).unwrap();
            let (time, output, counts) = worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let events = (trial == repetitions)
                        .then(|| worker_budget::begin_event_report().unwrap());
                    let start = Instant::now();
                    crate::selected_rewrites::call_inlining::normalize_baseline_simd(
                        &mut input,
                        &environment,
                        &selected,
                    )
                    .unwrap();
                    crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
                        &mut input,
                        &environment,
                        &selected,
                    )
                    .unwrap();
                    let output = super::super::run_structural_rewrites(
                        &input,
                        evidence,
                        &environment,
                        &selected,
                    )
                    .unwrap()
                    .unwrap();
                    if graph {
                        selected_instructions::verify_selected_plan_invariants(&output).unwrap();
                    }
                    let elapsed = start.elapsed();
                    (elapsed, output, events.map(|report| report.counts()))
                });
            if let Some(events) = counts {
                eprintln!("workers={workers} stats={time:?} events={}", events.len());
                assert!(!events.is_empty());
                if graph {
                    let keys: Vec<_> = events.clone().into_keys().collect();
                    for label in [
                        "exact attempt",
                        "exact certified",
                        "exact no_choice",
                        "graph exact=true revisit=true",
                        "revisit attempt",
                    ] {
                        let machines = keys
                            .iter()
                            .filter(|(_, event)| event.starts_with(label))
                            .count();
                        eprintln!("{label} machines={machines}");
                        assert!(machines > 0, "missing graph work: {label}");
                    }
                }
                if let Some(expected) = &reference_events {
                    assert_eq!(expected, &events);
                }
                reference_events = Some(events);
            } else {
                samples.push(time.as_secs_f64() * 1000.0);
            }
            if let Some(path) = &dump {
                let bytes = format!("{:?}", output.functions);
                if let Some(expected) = &reference_bytes {
                    assert!(expected == &bytes);
                } else {
                    std::fs::write(path, &bytes).unwrap();
                    reference_bytes = Some(bytes);
                }
            }
            if let Some(expected) = &reference {
                assert!(expected == &output);
            } else {
                reference = Some(output);
            }
        }
        samples.sort_by(f64::total_cmp);
        eprintln!(
            "workers={workers} min={:.3} avg={:.3} max={:.3} instructions={instructions} best_instr_per_second={:.0}",
            samples[0],
            samples.iter().sum::<f64>() / samples.len() as f64,
            samples.last().unwrap(),
            instructions as f64 * 1000.0 / samples[0]
        );
    }
}
