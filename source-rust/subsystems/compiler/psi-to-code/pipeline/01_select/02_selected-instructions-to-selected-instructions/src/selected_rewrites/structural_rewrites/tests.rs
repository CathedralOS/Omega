// Integration tests for whole-program structural rewrites: catalog ordering, inlining
// evidence, loop-carried vector promotion, escape safety, and AVX2 byte-loop gating.

use super::*;
use crate::selected_rewrites::test_support::{CallerAndCallee, caller_and_callee};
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
        Optimization::SelectedScalarCleanup,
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
            StructuralRewrite::ScalarCleanup,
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
    }
}

#[test]
fn a_tampered_or_mismatched_run_is_refused() {
    let (environment, program) = caller_and_callee_program();
    let selected = selections(&[Optimization::SelectedPackedVectorPromotion]);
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
    let mut tampered = (*run.steps[0].output).clone();
    tampered.functions[0].blocks[0].instructions.clear();
    unreproduced.steps[0].output = Arc::new(tampered);
    assert_eq!(
        validate_structural_rewrites(&unreproduced),
        Err(StructuralRewriteValidationError::Nondeterministic {
            optimization: Optimization::SelectedPackedVectorPromotion
        })
    );

    // A step that does not start where the previous one ended is refused.
    let both = selections(&[
        Optimization::SelectedScalarCleanup,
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
    let mut other_input = (*program.plan).clone();
    other_input.entry = MachineId::new(99).unwrap();
    detached.steps[1].input = Arc::new(other_input);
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
        StructuralRewrite::ScalarCleanup,
        StructuralRewrite::PackedVectorPromotion,
    ] {
        assert_eq!(
            rewrite.check_postconditions(input, input, Vec::new()),
            Ok(())
        );
    }
    let callee_machine = input.functions[1].machine;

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
        StructuralRewrite::PackedVectorPromotion.check_postconditions(input, &dangling, Vec::new()),
        Err(StructuralRewriteValidationError::MalformedOutput {
            optimization: Optimization::SelectedPackedVectorPromotion,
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

fn make_scratch(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    instruction: SelectedInstructionId,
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
            instruction,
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
    registers: &[VirtualRegisterId],
) -> SelectedInstruction {
    selected_instruction_analyses::rewriting::instruction(id, kind, row, registers)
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
    let virtual_register_1 = VirtualRegisterId(7);

    let mut virtual_registers = vec![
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
    let mut next_vid = 8u32;
    let words = slot_bytes / 8;
    for w in 0..words {
        let store_id = SelectedInstructionId(next_id);
        next_id += 1;
        if store64_row.operands.len() == 2 {
            let scratch = VirtualRegisterId(next_vid);
            next_vid += 1;
            virtual_registers.push(make_scratch(
                scratch,
                store64_row.operands[1].class,
                store_id,
                1,
            ));
            b0_insts.push(build_inst(
                store_id,
                SelectedInstructionKind::Store64 {
                    slot: selected_instructions::FrameStorageSlotId::Local(slot),
                    byte_offset: w * 8,
                },
                store64_row,
                &[c0, scratch],
            ));
        } else {
            b0_insts.push(build_inst(
                store_id,
                SelectedInstructionKind::Store64 {
                    slot: selected_instructions::FrameStorageSlotId::Local(slot),
                    byte_offset: w * 8,
                },
                store64_row,
                &[c0],
            ));
        }
    }

    let term_jump_hdr = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::Jump,
        jump_row,
        &[],
    );
    next_id += 1;

    let comparison_instruction = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::CompareI64Zero,
        cmp0_row,
        &[cond],
    );
    next_id += 1;
    let cbr_instruction = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::ConditionalBranchNonZero,
        cbr_row,
        &[],
    );
    next_id += 1;

    let mut b2_insts = Vec::new();
    if swap_halves_in_body {
        assert_eq!(slot_bytes, 32);
        let lp_hi = VirtualRegisterId(next_vid);
        next_vid += 1;
        let fa_hi_id = SelectedInstructionId(next_id);
        next_id += 1;
        virtual_registers.push(make_scratch(lp_hi, gpr, fa_hi_id, 0));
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
            virtual_registers.push(make_scratch(va, gpr, lid, 1));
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
            virtual_registers.push(make_scratch(vb, gpr, lid, 1));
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
    virtual_registers.push(make_scratch(lp1, gpr, fa1_id, 0));
    virtual_registers.push(make_scratch(r0, gpr, l0_id, 1));
    virtual_registers.push(make_scratch(virtual_register_1, gpr, l1_id, 1));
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
            &[lp1, virtual_register_1],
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
            &[ext_out, virtual_register_1],
        ),
    ];
    next_id += 2;
    let return_instruction = build_inst(
        SelectedInstructionId(next_id),
        SelectedInstructionKind::ReturnScalar,
        ret_row,
        &[cond],
    );

    virtual_registers.sort_by_key(|vreg| vreg.id);

    SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: slot_bytes,
                alignment: 16,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers,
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
                instructions: vec![comparison_instruction],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: cbr_instruction,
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
                    instruction: return_instruction,
                    psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                },
            },
        ]
        .into(),
    }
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
    let source_register = VirtualRegisterId(0);
    let destination_register = VirtualRegisterId(0);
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
            &[destination_register, count, cursor],
        ),
        build_inst(
            copy_id,
            SelectedInstructionKind::CopyBytes,
            copy_row,
            &[source_register, destination_register, count, cursor, tmp],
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
