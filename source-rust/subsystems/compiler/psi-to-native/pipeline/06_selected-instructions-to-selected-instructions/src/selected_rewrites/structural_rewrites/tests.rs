use super::*;
use crate::selected_rewrites::call_inlining::tests::{CallerAndCallee, caller_and_callee};
use register_environment::baseline_target_register_environment;
use target::NativeTarget;

fn selections(optimizations: &[Optimization]) -> OptimizationSelections {
    OptimizationSelections::new(optimizations.iter().copied()).unwrap()
}

fn program(target: NativeTarget, functions: Vec<SelectedFunction>) -> SelectedProgram {
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = target;
    plan.entry = functions[0].machine;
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
        selections(&[Optimization::SelectedSameBlockCopyI64RemovalV1]),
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
    let selected = selections(&[Optimization::SelectedAcyclicCallInliningV1]);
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
fn both_rewrites_run_in_catalog_order_and_validate() {
    let (environment, program) = caller_and_callee_program();
    let selected = selections(&[
        Optimization::SelectedPackedVectorPromotionV1,
        Optimization::SelectedAcyclicCallInliningV1,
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
fn promotion_is_refused_by_name_on_aarch64() {
    let x86 = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    assert!(StructuralRewrite::PackedVectorPromotion.supports(&x86));
    let selected = selections(&[Optimization::SelectedPackedVectorPromotionV1]);
    let (_, program) = caller_and_callee_program();
    for target in [
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_arm64(),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        assert!(!StructuralRewrite::PackedVectorPromotion.supports(&environment));
        assert!(StructuralRewrite::AcyclicCallInlining.supports(&environment));
        assert_eq!(
            run_structural_rewrites(
                &program,
                custody(&environment, &program),
                &environment,
                &selected
            )
            .unwrap_err(),
            StructuralRewriteError::UnsupportedTarget {
                optimization: Optimization::SelectedPackedVectorPromotionV1
            }
        );
    }
}

#[test]
fn a_tampered_or_mismatched_run_is_refused() {
    let (environment, program) = caller_and_callee_program();
    let selected = selections(&[Optimization::SelectedAcyclicCallInliningV1]);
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
            optimization: Optimization::SelectedAcyclicCallInliningV1
        })
    );

    // A step that does not start where the previous one ended is refused.
    let both = selections(&[
        Optimization::SelectedAcyclicCallInliningV1,
        Optimization::SelectedPackedVectorPromotionV1,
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
        assert_eq!(rewrite.check_postconditions(input, input), Ok(()));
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
        StructuralRewrite::AcyclicCallInlining.check_postconditions(input, &new_call),
        Err(StructuralRewriteValidationError::PostconditionFailed {
            optimization: Optimization::SelectedAcyclicCallInliningV1,
            machine: callee_machine,
        })
    );

    // Promotion stays inside blocks, so it may not drop one.
    let mut merged = input.clone();
    let mut blocks: Vec<_> = input.functions[1].blocks.iter().cloned().collect();
    blocks.truncate(1);
    blocks[0].terminator = input.functions[1].blocks[1].terminator.clone();
    merged.functions[1].blocks = blocks.into();
    assert_eq!(
        StructuralRewrite::PackedVectorPromotion.check_postconditions(input, &merged),
        Err(StructuralRewriteValidationError::PostconditionFailed {
            optimization: Optimization::SelectedPackedVectorPromotionV1,
            machine: callee_machine,
        })
    );

    // Every rewrite leaves references that resolve.
    let mut dangling = input.clone();
    dangling.functions[1].blocks[0].instructions[0].operands[0].virtual_register =
        VirtualRegisterId(99);
    assert_eq!(
        StructuralRewrite::AcyclicCallInlining.check_postconditions(input, &dangling),
        Err(StructuralRewriteValidationError::MalformedOutput {
            optimization: Optimization::SelectedAcyclicCallInliningV1,
            machine: callee_machine,
            reason: "an operand names a missing register",
        })
    );

    // Neither rewrite may change the program's entry.
    let mut other_entry = input.clone();
    other_entry.entry = callee_machine;
    assert_eq!(
        StructuralRewrite::PackedVectorPromotion.check_postconditions(input, &other_entry),
        Err(StructuralRewriteValidationError::ProgramChanged {
            optimization: Optimization::SelectedPackedVectorPromotionV1
        })
    );
}
