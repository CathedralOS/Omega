//! Source validity is decided before the rewrite. The artifact binds the
//! selected pass and the evidence to the actual rechecked program.
use ::optimization::{PsiOptimization, PsiOptimizationSelections};
use terminal_psi::OperationKind;

fn publish(
    source: &str,
    selections: PsiOptimizationSelections,
) -> Result<crate::RoutePublication, Vec<diagnostics::Diagnostic>> {
    publish_typed(crate::tests::boundary_calls::typed(source), selections)
}

fn publish_typed(
    typed: crate::source_state::TypedTrees,
    selections: PsiOptimizationSelections,
) -> Result<crate::RoutePublication, Vec<diagnostics::Diagnostic>> {
    let entry = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "entry")
        .unwrap_or_else(|| typed.machines().at(0))
        .symbol;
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
    let refusal = |source, selections| publish(source, selections).err().unwrap();
    let invalid = "machine entry(value: u64) -> u64 { value + 1u64 }";
    let original = refusal(invalid, Default::default());
    for pass in [
        PsiOptimization::StateSpecialization,
        PsiOptimization::RepresentationSpecialization,
    ] {
        let selection = PsiOptimizationSelections::new([pass]).unwrap();
        assert_eq!(refusal(invalid, selection.clone()), original);

        let findings = refusal("machine entry() {}", selection);
        let [diagnostic] = findings.as_slice() else {
            panic!("expected one selection diagnostic, got {findings:?}");
        };
        assert_eq!(
            diagnostic.refusal_kind,
            Some(diagnostics::CheckingRefusalKind::UnsupportedOptimizationPass.into())
        );
        assert_eq!(
            diagnostic.message,
            format!(
                "the Build selected Psi optimization `{}`, which this compiler does not implement",
                pass.name()
            )
        );
    }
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
    let Err(refusal) = crate::tests::judge(Ok(lowered)) else {
        panic!("the original judgment must refuse integer ordering on Boolean operands");
    };
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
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

#[test]
fn ranked_scc_observations_remain_protected_under_all_psi_passes() {
    let source = "machine scan_increasing(limit: u32) -> u32
    requires limit <= 32u32
    {
        transition { _ -> head(0u32, limit) }
        machine head(i: u32, limit: u32) -> u32
        requires limit <= 32u32 && i <= limit
        terminates by i -> |nat|::Nat::IncreasingTo(limit)
        {
            transition i < limit {
                true -> step(i, limit),
                false -> i
            }
        }
        machine step(i: u32, limit: u32) -> u32
        requires limit <= 32u32 && i < limit
        terminates by i -> |nat|::Nat::IncreasingTo(limit)
        {
            transition { _ -> head(i + 1u32, limit) }
        }
    }
    machine scan_distance(cursor: u32, limit: u32) -> u32
    requires cursor <= limit && limit <= 32u32
    terminates by (cursor, limit) -> |nat|::Nat::BoundedDistance
    {
        transition cursor < limit {
            true -> scan_distance(cursor + 1u32, limit),
            false -> cursor
        }
    }
    machine entry(limit: u32) -> u32
    requires limit <= 32u32
    {
        let a: u32 = scan_increasing(limit);
        let b: u32 = scan_distance(0u32, limit);
        match a == b {
            true -> a,
            false -> b
        }
    }";
    let all_seven = PsiOptimizationSelections::new([
        PsiOptimization::ControlFlowCleanup,
        PsiOptimization::SparseConditionalConstantPropagation,
        PsiOptimization::CopyPropagation,
        PsiOptimization::GlobalValueNumbering,
        PsiOptimization::DeadPureScalarElimination,
        PsiOptimization::ProofCheckElision,
        PsiOptimization::LoopInvariantScalarMotion,
    ])
    .unwrap();
    let typed = super::rankings::typed_with_ranking_catalog(source);
    let selected = publish_typed(typed, all_seven.clone()).unwrap();
    assert_eq!(selected.artifact.optimization().selections(), &all_seven);
}

#[test]
fn loop_invariant_scalar_motion_hoists_pure_scalar_to_preheader() {
    let source = "machine entry(n: u64, base: u64) -> u64 terminates? {
        transition { _ -> step(0u64, n, base, 0u64) }
        machine step(i: u64, n: u64, base: u64, acc: u64) -> u64 terminates? {
            transition i < n {
                true -> body(i, n, base, acc),
                false -> done(acc)
            }
        }
        machine body(i: u64, n: u64, base: u64, acc: u64) -> u64 terminates? requires i < n {
            let masked: u64 = base & 255u64;
            let invariant: u64 = masked ^ 17u64;
            let next_acc: u64 = acc ^ invariant;
            transition { _ -> step(i + 1u64, n, base, next_acc) }
        }
        machine done(result: u64) -> u64 { result }
    }";
    let selection =
        PsiOptimizationSelections::new([PsiOptimization::LoopInvariantScalarMotion]).unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count_in_entry = |artifact: &terminal_codec::CanonicalTerminalArtifact,
                          predicate: fn(&OperationKind) -> bool| {
        let machine = &artifact.view().module().machines[1];
        machine
            .blocks
            .iter()
            .find(|block| block.id == machine.entry)
            .unwrap()
            .operations
            .iter()
            .filter(|operation| predicate(&operation.kind))
            .count()
    };
    let count_total = |artifact: &terminal_codec::CanonicalTerminalArtifact,
                       predicate: fn(&OperationKind) -> bool| {
        artifact.view().module().machines[1]
            .operations()
            .filter(|operation| predicate(&operation.kind))
            .count()
    };
    let is_and = |kind: &OperationKind| matches!(kind, OperationKind::IntegerBitwiseAnd { .. });
    let is_xor = |kind: &OperationKind| matches!(kind, OperationKind::IntegerBitwiseXor { .. });

    assert_eq!(count_total(&original.artifact, is_and), 1);
    assert_eq!(count_in_entry(&original.artifact, is_and), 0);
    assert_eq!(count_total(&original.artifact, is_xor), 2);
    assert_eq!(count_in_entry(&original.artifact, is_xor), 0);

    // Both `base & 255` and `masked ^ 17` hoist into the loop machine's
    // preheader (`entry` block); the loop-variant `acc ^ invariant` stays
    // inside the loop.
    assert_eq!(count_total(&selected.artifact, is_and), 1);
    assert_eq!(count_in_entry(&selected.artifact, is_and), 1);
    assert_eq!(count_total(&selected.artifact, is_xor), 2);
    assert_eq!(count_in_entry(&selected.artifact, is_xor), 1);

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
fn loop_invariant_scalar_motion_leaves_variant_and_obligated_ops_in_loop() {
    let source = "machine entry(n: u64, base: u64) -> u64 terminates? requires base < 100u64 {
        transition { _ -> step(0u64, n, base, 0u64) }
        machine step(i: u64, n: u64, base: u64, acc: u64) -> u64 terminates? requires base < 100u64 {
            transition i < n {
                true -> body(i, n, base, acc),
                false -> done(acc)
            }
        }
        machine body(i: u64, n: u64, base: u64, acc: u64) -> u64 terminates? requires i < n && base < 100u64 {
            let checked_invariant: u64 = base + 1u64;
            let variant: u64 = acc ^ i;
            let _unused: bool = checked_invariant == 0u64;
            transition { _ -> step(i + 1u64, n, base, variant) }
        }
        machine done(result: u64) -> u64 { result }
    }";
    let selection =
        PsiOptimizationSelections::new([PsiOptimization::LoopInvariantScalarMotion]).unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let entry_ops = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        let machine = &artifact.view().module().machines[1];
        machine
            .blocks
            .iter()
            .find(|block| block.id == machine.entry)
            .unwrap()
            .operations
            .iter()
            .filter(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::ExactIntegerAdd { .. } | OperationKind::IntegerBitwiseXor { .. }
                )
            })
            .count()
    };

    assert_eq!(entry_ops(&original.artifact), 0);
    assert_eq!(entry_ops(&selected.artifact), 0);
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}
