//! Source validity is decided before the rewrite. The artifact binds the
//! selected pass and the evidence to the actual rechecked program.
use ::optimization::{PsiOptimization, PsiOptimizationSelections};
use terminal_psi::OperationKind;

fn publish(
    source: &str,
    selections: PsiOptimizationSelections,
) -> Result<crate::RoutePublication, Vec<diagnostics::Diagnostic>> {
    let typed = crate::tests::boundary_calls::typed(source);
    let entry = typed.machines().at(0).symbol;
    let prepared = crate::prepare_fixture(typed);
    let input = crate::lowering::lower(crate::lowering::CompilationLowering {
        owner: prepared,
        compilation: crate::lowering::Compilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            calling: None,
            providers: None,
            supplies: &[],
        },
        publication: terminal_codec::TerminalPublication::Portable,
    })?;
    let (judgment, _) = crate::judge_publication(input, selections, Default::default())?;
    let (_, program, _) = judgment.into_source_and_program();
    Ok(program.publish().unwrap())
}

#[test]
fn selected_constants_bind_the_rechecked_code_and_its_own_seals() {
    let source = "machine entry() -> bool {
        let known: bool = false;
        !known
    }";
    let selection =
        PsiOptimizationSelections::new([PsiOptimization::SparseConditionalConstantPropagation])
            .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();
    let negations = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
            .count()
    };
    assert_eq!(negations(&original.artifact), 1);
    assert_eq!(negations(&selected.artifact), 0);
    let record = selected.artifact.optimization();
    assert_eq!(record.selections(), &selection);
    assert_eq!(record.input_semantic(), original.artifact.view().identity());
    assert_eq!(
        record.output_semantic(),
        selected.artifact.view().identity()
    );
    assert_ne!(record.input_semantic(), record.output_semantic());
    assert_eq!(selected.seals.module, record.output_semantic());
}

#[test]
fn selection_cannot_hide_invalid_source_or_claim_an_unimplemented_pass() {
    let unsupported =
        PsiOptimizationSelections::new([PsiOptimization::StateSpecialization]).unwrap();
    let refusal = |source, selections| {
        publish(source, selections)
            .err()
            .unwrap()
            .into_iter()
            .map(|row| row.message)
            .collect::<Vec<_>>()
    };
    let invalid = "machine entry(value: u64) -> u64 { value + 1u64 }";
    let original = refusal(invalid, Default::default());
    assert_eq!(refusal(invalid, unsupported.clone()), original);
    assert_eq!(
        refusal("machine entry() {}", unsupported),
        [
            "not supported yet: source Psi optimization `StateSpecialization` has no implemented pass"
        ],
    );
}

#[test]
fn boolean_operands_cannot_reach_integer_ordering_in_the_optimizer() {
    let typed = crate::tests::boundary_calls::typed(
        "machine entry(left: bool, right: bool) -> bool { left == right }",
    );
    let entry = typed.machines().at(0).symbol;
    let mut lowered = crate::lowering::elaborate_for(
        &typed,
        crate::lowering::Compilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            calling: None,
            providers: None,
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    let operation = lowered
        .module
        .machines
        .iter_mut()
        .flat_map(|m| &mut m.blocks)
        .flat_map(|b| &mut b.operations)
        .find(|op| matches!(op.kind, OperationKind::BooleanEqual { .. }))
        .unwrap();
    let OperationKind::BooleanEqual { left, right } = operation.kind else {
        unreachable!()
    };
    operation.kind = OperationKind::IntegerLessThan { left, right };
    let crate::tests::RouteVerdict::FallBack(refusal) = crate::tests::judge(Ok(lowered)).unwrap()
    else {
        panic!("the original judgment must refuse integer ordering on Boolean operands");
    };
    assert!(
        refusal
            .detail
            .contains("OperandShapeMismatch(IntegerLessThan)"),
        "{refusal:?}"
    );
}

#[test]
fn six_core_psi_passes_execute_and_recheck_together() {
    let source = "use {omega}/language/core/numeric_policy/numeric_policy.omg;
        machine entry(x: u64 in |numeric_policy|::Wrapping) -> u64 in |numeric_policy|::Wrapping {
        let same: bool = x == x;
        let dead: u64 in |numeric_policy|::Wrapping = x + 1u64;
        let a: u64 in |numeric_policy|::Wrapping = x * x;
        let b: u64 in |numeric_policy|::Wrapping = x * x;
        transition same {
            true -> done(a + b),
            false -> done(dead)
        }
        machine done(result: u64 in |numeric_policy|::Wrapping) -> u64 in |numeric_policy|::Wrapping { result }
    }";
    let all_six = PsiOptimizationSelections::new([
        PsiOptimization::ControlFlowCleanup,
        PsiOptimization::SparseConditionalConstantPropagation,
        PsiOptimization::CopyPropagation,
        PsiOptimization::GlobalValueNumbering,
        PsiOptimization::DeadPureScalarElimination,
        PsiOptimization::ProofCheckElision,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, all_six.clone()).unwrap();
    let record = selected.artifact.optimization();
    assert_eq!(record.selections(), &all_six);
    assert_eq!(record.input_semantic(), original.artifact.view().identity());
    assert_eq!(
        record.output_semantic(),
        selected.artifact.view().identity()
    );
    assert_eq!(selected.seals.module, record.output_semantic());
}

#[test]
fn dead_pure_scalar_elimination_collapses_unused_comparison() {
    let source = "machine entry(x: u64) -> u64 {
        let unused: bool = x == 1u64;
        x
    }";
    let selection =
        PsiOptimizationSelections::new([PsiOptimization::DeadPureScalarElimination]).unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();
    let eqs = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| matches!(operation.kind, OperationKind::IntegerEqual { .. }))
            .count()
    };
    assert_eq!(eqs(&original.artifact), 1);
    assert_eq!(eqs(&selected.artifact), 0);
    let record = selected.artifact.optimization();
    assert_eq!(record.selections(), &selection);
    assert_ne!(record.input_semantic(), record.output_semantic());
}

#[test]
fn proof_check_elision_folds_self_equality_to_true() {
    let source = "machine entry(x: i32) -> bool { x == x }";
    let selection = PsiOptimizationSelections::new([PsiOptimization::ProofCheckElision]).unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();
    let eqs = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| matches!(operation.kind, OperationKind::IntegerEqual { .. }))
            .count()
    };
    assert_eq!(eqs(&original.artifact), 1);
    assert_eq!(eqs(&selected.artifact), 0);
    let record = selected.artifact.optimization();
    assert_eq!(record.selections(), &selection);
    assert_ne!(record.input_semantic(), record.output_semantic());
}

#[test]
fn collection_contract_actuals_remain_protected_under_all_six_psi_passes() {
    let source =
        "machine read_twice(buf: @[u8], i: u64) -> u8 requires i < 1000u64, i + 1u64 < buf.length {
        let j: u64 = i + 1u64;
        let k: u64 = i + 1u64;
        let a: u8 = buf[j];
        let b: u8 = buf[k];
        match a == b {
            true -> a,
            false -> b
        }
    }";
    let all_six = PsiOptimizationSelections::new([
        PsiOptimization::ControlFlowCleanup,
        PsiOptimization::SparseConditionalConstantPropagation,
        PsiOptimization::CopyPropagation,
        PsiOptimization::GlobalValueNumbering,
        PsiOptimization::DeadPureScalarElimination,
        PsiOptimization::ProofCheckElision,
    ])
    .unwrap();
    let selected = publish(source, all_six.clone()).unwrap();
    assert_eq!(selected.artifact.optimization().selections(), &all_six);
}
