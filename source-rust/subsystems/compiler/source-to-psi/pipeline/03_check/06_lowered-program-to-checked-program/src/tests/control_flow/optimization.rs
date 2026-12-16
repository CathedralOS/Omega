//! Source validity is decided before the rewrite. The artifact binds the
//! selected pass and the evidence to the actual rechecked program.
use optimization::{PsiOptimization, PsiOptimizationSelections};
use terminal_check_tables::compilation::CompilationForPublication;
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
    let input = lower_typed(typed)?;
    let (judgment, _) = crate::judge_publication(input, selections, Default::default())?;
    let (_, program, _) = judgment.into_source_and_program();
    Ok(program.publish().unwrap())
}

fn lower_typed(
    typed: crate::source_state::TypedTrees,
) -> Result<impl CompilationForPublication, Vec<diagnostics::Diagnostic>> {
    let entry = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "entry")
        .unwrap_or_else(|| typed.machines().at(0))
        .symbol;
    let prepared = crate::prepare_fixture(typed);
    crate::lowering::lower(crate::lowering::CompilationLowering {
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
    })
}

#[test]
fn selected_callable_identity_survives_early_table_release() {
    let check = |source: &str, check_only: bool| {
        let input = lower_typed(crate::tests::boundary_calls::typed(source)).unwrap();
        if check_only {
            crate::judge_publication_check_only(
                input.into_program_and_source().0,
                Default::default(),
            )
            .map(|_| ())
        } else {
            crate::judge_publication_with_retry_info_eager_advisories(
                input,
                Default::default(),
                Default::default(),
            )
            .map(|_| ())
            .map_err(|failure| failure.diagnostics)
        }
    };
    let allowed = "data Callback = machine() -> u64 reaches none;
        machine entry(first: Callback, second: Callback) -> u64 invokes first {
            first()
        }";
    let wrong_ceiling = allowed.replace("invokes first", "invokes second");
    let wrong_operand = allowed.replace("first()", "second()");
    for check_only in [true, false] {
        check(allowed, check_only).unwrap();
        for forbidden in [&wrong_ceiling, &wrong_operand] {
            let errors = check(forbidden, check_only).unwrap_err();
            assert!(
                !errors.is_empty()
                    && errors.iter().all(|error| error.refusal_kind
                        == Some(
                            diagnostics::CheckingRefusalKind::ExceededSynchronousInvocation.into()
                        )),
                "{errors:?}"
            );
        }
    }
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
fn specialization_retains_invalid_source_and_records_an_identity_run() {
    let invalid = "machine entry(value: u64) -> u64 { value + 1u64 }";
    let original = publish(invalid, Default::default()).err().unwrap();
    for pass in [
        PsiOptimization::StateSpecialization,
        PsiOptimization::RepresentationSpecialization,
    ] {
        let selection = PsiOptimizationSelections::new([pass]).unwrap();
        assert_eq!(publish(invalid, selection.clone()).err().unwrap(), original);

        let selected = publish("machine entry() {}", selection.clone()).unwrap();
        let record = selected.artifact.optimization();
        assert_eq!(record.selections(), &selection);
        assert_eq!(record.input_semantic(), record.output_semantic());
        assert_eq!(record.output_semantic(), selected.seals.module);
    }
}

fn check_specialization(source: &str, pass: PsiOptimization, expected: Option<bool>) {
    let original = publish(source, Default::default()).unwrap();
    let selection = PsiOptimizationSelections::new([pass]).unwrap();
    let selected = publish(source, selection.clone()).unwrap();
    let record = selected.artifact.optimization();
    assert_eq!(record.selections(), &selection);
    assert_eq!(record.input_semantic(), original.seals.module);
    assert_eq!(record.output_semantic(), selected.seals.module);
    let before = original.artifact.view().module();
    let after = selected.artifact.view().module();
    let mut comparisons = 0;
    assert_eq!(before.machines.len(), after.machines.len());
    for (input, output) in before.machines.iter().zip(&after.machines) {
        let mut reference = input.clone();
        for operation in reference
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
        {
            if matches!(
                operation.kind,
                OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
            ) {
                comparisons += 1;
                if let Some(value) = expected {
                    operation.kind = OperationKind::BooleanConstant { value };
                }
            }
        }
        assert_eq!(&reference, output);
    }
    assert_eq!(comparisons, 1);
}

#[test]
fn state_specialization_needs_agreement_on_every_arrival() {
    // A named transition outside the current component is a call. A callee's
    // public entry can also receive other inputs, so keep its comparison.
    let source = "machine entry(choice: bool) -> bool {
        transition choice {
            true -> compare(10u64),
            _ -> compare(11u64)
        }
        machine compare(value: u64) -> bool { value < 12u64 }
    }";
    check_specialization(source, PsiOptimization::StateSpecialization, None);
    let source = "machine entry(choice: bool) -> bool {
        let value: u64 = match choice { true -> 10u64, false -> 11u64 };
        value < 12u64
    }";
    let pass = PsiOptimization::StateSpecialization;
    check_specialization(source, pass, Some(true));
    check_specialization(&source.replace("11u64", "12u64"), pass, None);
    check_specialization(&source.replace("12u64", "10u64"), pass, Some(false));
    let unknown = source.replace("choice: bool", "choice: bool, input: u64");
    check_specialization(&unknown.replace("10u64", "input"), pass, None);
    check_specialization(&unknown.replace("11u64", "input"), pass, None);
    check_specialization(source, PsiOptimization::RepresentationSpecialization, None);
}

#[test]
fn representation_specialization_uses_the_original_carrier_for_a_total_widening() {
    let source = "machine entry(value: u8) -> bool { (value as u64) < 256u64 }";
    let pass = PsiOptimization::RepresentationSpecialization;
    check_specialization(source, pass, Some(true));
    check_specialization(&source.replace("256u64", "255u64"), pass, None);
    check_specialization(&source.replace("<", "=="), pass, Some(false));
    check_specialization(
        "machine entry(value: i8) -> bool { 0i64 <= (value as i64) }",
        pass,
        None,
    );
    check_specialization(
        "machine entry(value: u8) -> bool { 0i64 <= (value as i64) }",
        pass,
        Some(true),
    );
    check_specialization(
        "machine entry(value: u8) -> bool { value <= 255u8 }",
        pass,
        Some(true),
    );
    check_specialization(source, PsiOptimization::StateSpecialization, None);
}

#[test]
fn selected_specializations_preserve_both_paths_and_every_byte_input() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
        TerminalScalarValue,
    };
    let source = "machine entry(choice: bool, input: u8) -> bool {
        let value: u64 = match choice { true -> 10u64, false -> 11u64 };
        let known: bool = value < 12u64;
        let bounded: bool = (input as u64) < 256u64;
        let dynamic: bool = input < 255u8;
        (known == bounded) == dynamic
    }";
    let both = PsiOptimizationSelections::new([
        PsiOptimization::StateSpecialization,
        PsiOptimization::RepresentationSpecialization,
    ])
    .unwrap();
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    for (selection, remaining) in [(PsiOptimizationSelections::default(), 3), (both, 1)] {
        let published = publish(source, selection).unwrap();
        let view = published.artifact.view();
        let comparisons = view
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| matches!(operation.kind, OperationKind::IntegerLessThan { .. }))
            .count();
        assert_eq!(comparisons, remaining);
        let program = TerminalProgram::borrow(view).unwrap();
        for choice in [true, false] {
            for byte in u8::MIN..=u8::MAX {
                let arguments = [
                    TerminalScalarValue::Boolean(choice),
                    TerminalScalarValue::Integer {
                        scalar_type,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    },
                ];
                let mut instance = program
                    .instantiate(TerminalInstantiation {
                        scalar_arguments: &arguments,
                        ..Default::default()
                    })
                    .unwrap();
                let outcome = instance
                    .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
                    .unwrap();
                assert!(
                    matches!(outcome, TerminalExecutionStatus::Complete(
                    TerminalExecutionResult::Scalar(TerminalScalarValue::Boolean(result))
                ) if result == (byte < 255)),
                    "choice={choice}, byte={byte}, outcome={outcome:?}"
                );
            }
        }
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
    let source = "use {omega}/language/core/numeric/numeric_policy.omg;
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
    let all_passes = PsiOptimizationSelections::new(PsiOptimization::ALL).unwrap();
    let typed = super::rankings::typed_with_ranking_catalog(source);
    let selected = publish_typed(typed, all_passes.clone()).unwrap();
    assert_eq!(selected.artifact.optimization().selections(), &all_passes);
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

#[test]
fn sccp_folds_pure_integer_bitwise_wrapping_and_bit_ops() {
    let source = "use {omega}/language/core/numeric/integer.omg as integer;
        use {omega}/language/core/numeric/numeric_policy.omg;
        machine entry() -> u64 {
            let a: u64 = 0x0102030405060708u64;
            let sw: u64 = |integer|::swap_bytes_u64(a);
            let tz: u64 = |integer|::trailing_zeros_u64(0x100u64);
            let lz: u64 = |integer|::leading_zeros_u64(0u64);
            let w: u64 = ((10u64 +% 20u64) *% 3u64) -% 5u64;
            let m: u64 = (~0u64) & 0xffu64;
            (sw ^ tz ^ lz ^ w ^ m) | 1u64
        }";
    let selection =
        PsiOptimizationSelections::new([PsiOptimization::SparseConditionalConstantPropagation])
            .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let remaining_pure_ops = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::IntegerBitOp { .. }
                        | OperationKind::IntegerBitwiseNot { .. }
                        | OperationKind::IntegerBitwiseAnd { .. }
                        | OperationKind::IntegerBitwiseOr { .. }
                        | OperationKind::IntegerBitwiseXor { .. }
                        | OperationKind::WrappingIntegerAdd { .. }
                        | OperationKind::WrappingIntegerSubtract { .. }
                        | OperationKind::WrappingIntegerMultiply { .. }
                )
            })
            .map(|operation| format!("{:?}", operation.kind))
            .collect::<Vec<_>>()
    };

    assert!(remaining_pure_ops(&original.artifact).len() >= 11);
    let remaining = remaining_pure_ops(&selected.artifact);
    assert!(remaining.is_empty(), "remaining pure ops: {remaining:?}");
    let expected =
        (0x0102_0304_0506_0708_u64.swap_bytes() ^ 8_u64 ^ 64_u64 ^ 85_u64 ^ 0xff_u64) | 1_u64;
    let has_expected_const = selected
        .artifact
        .view()
        .module()
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .any(|operation| {
            matches!(
                operation.kind,
                OperationKind::IntegerConstant {
                    value: semantic_vocabulary::IntegerValue::Unsigned(v),
                } if v == u128::from(expected)
            )
        });
    assert!(
        has_expected_const,
        "expected SCCP to fold final value to {expected:#x}"
    );
    let record = selected.artifact.optimization();
    assert_eq!(record.selections(), &selection);
    assert_ne!(record.input_semantic(), record.output_semantic());
    assert_eq!(selected.seals.module, record.output_semantic());
}

#[test]
fn copy_propagation_cancels_involutions_and_preserves_non_involutions() {
    let source = "use {omega}/language/core/numeric/integer.omg as integer;
        use {omega}/language/core/numeric/numeric_policy.omg;
        machine entry(b: bool, x: u64) -> u64 {
            let nb: bool = !b;
            let nnb: bool = !nb;
            let nx: u64 = ~x;
            let nnx: u64 = ~nx;
            let sw1: u64 = |integer|::swap_bytes_u64(x);
            let sw2: u64 = |integer|::swap_bytes_u64(sw1);
            let idem: u64 = (nnx & nnx) | (sw2 | sw2);
            // Negative twin: trailing_zeros is NOT an involution!
            let tz1: u64 = |integer|::trailing_zeros_u64(x);
            let tz2: u64 = |integer|::trailing_zeros_u64(tz1);
            match nnb {
                true -> idem ^ tz2,
                false -> idem
            }
        }";
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::CopyPropagation,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count = |artifact: &terminal_codec::CanonicalTerminalArtifact,
                 pred: fn(&OperationKind) -> bool| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| pred(&operation.kind))
            .count()
    };

    let is_bool_not = |k: &OperationKind| matches!(k, OperationKind::BooleanNot { .. });
    let is_bit_not = |k: &OperationKind| matches!(k, OperationKind::IntegerBitwiseNot { .. });
    let is_swap = |k: &OperationKind| {
        matches!(
            k,
            OperationKind::IntegerBitOp {
                operation: semantic_vocabulary::ScalarBitOperation::SwapBytes,
                ..
            }
        )
    };
    let is_tz = |k: &OperationKind| {
        matches!(
            k,
            OperationKind::IntegerBitOp {
                operation: semantic_vocabulary::ScalarBitOperation::TrailingZeros,
                ..
            }
        )
    };
    let is_and = |k: &OperationKind| matches!(k, OperationKind::IntegerBitwiseAnd { .. });

    assert_eq!(count(&original.artifact, is_bool_not), 2);
    assert_eq!(count(&original.artifact, is_bit_not), 2);
    assert_eq!(count(&original.artifact, is_swap), 2);
    assert_eq!(count(&original.artifact, is_tz), 2);
    assert_eq!(count(&original.artifact, is_and), 1);

    // Involutions (`!!b`, `~~x`, `swap_bytes(swap_bytes(x))`) and `nnx & nnx`
    // forward to `b` / `x` and are removed by dead pure elimination.
    assert_eq!(count(&selected.artifact, is_bool_not), 0);
    assert_eq!(count(&selected.artifact, is_bit_not), 0);
    assert_eq!(count(&selected.artifact, is_swap), 0);
    assert_eq!(count(&selected.artifact, is_and), 0);
    // Negative twin: `trailing_zeros(trailing_zeros(x))` must NOT cancel.
    assert_eq!(count(&selected.artifact, is_tz), 2);
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn copy_propagation_and_elision_simplify_algebraic_identities_and_absorbers() {
    let source = "machine entry(x: u64) -> u64 {
        let a: u64 = x +% 0u64;
        let b: u64 = a -% 0u64;
        let c: u64 = b *% 1u64;
        let d: u64 = (c | 0u64) ^ 0u64;
        let e: u64 = d & 0xffffffffffffffffu64;
        let z1: u64 = x & 0u64;
        let z2: u64 = x *% 0u64;
        let all1: u64 = x | 0xffffffffffffffffu64;
        // Negative twin: `0u64 -% x` is NOT an identity!
        let neg: u64 = 0u64 -% x;
        (e +% z1 +% z2 +% neg) ^ all1
    }";
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::ProofCheckElision,
        PsiOptimization::CopyPropagation,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count = |artifact: &terminal_codec::CanonicalTerminalArtifact,
                 pred: fn(&OperationKind) -> bool| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| pred(&operation.kind))
            .count()
    };

    let is_mul = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerMultiply { .. });
    let is_and = |k: &OperationKind| matches!(k, OperationKind::IntegerBitwiseAnd { .. });
    let is_or = |k: &OperationKind| matches!(k, OperationKind::IntegerBitwiseOr { .. });
    let is_sub = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerSubtract { .. });

    assert_eq!(count(&original.artifact, is_mul), 2);
    assert_eq!(count(&original.artifact, is_and), 2);
    assert_eq!(count(&original.artifact, is_or), 2);
    assert_eq!(count(&original.artifact, is_sub), 2);

    // `*% 1`, `*% 0`, `& ~0`, `& 0`, `| 0`, `| ~0`, and `a -% 0` all collapse.
    assert_eq!(count(&selected.artifact, is_mul), 0);
    assert_eq!(count(&selected.artifact, is_and), 0);
    assert_eq!(count(&selected.artifact, is_or), 0);
    // Negative twin: `0u64 -% x` must remain (only `a -% 0u64` collapses).
    assert_eq!(count(&selected.artifact, is_sub), 1);
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn proof_check_elision_rewrites_negated_integer_ordering_and_preserves_equality() {
    let source = "machine entry(a: u64, b: u64, c: i64, d: i64) -> bool {
        let p: bool = !(a < b);
        let q: bool = !(c <= d);
        // Negative twin: `!(a == b)` has no IntegerNotEqual op and keeps BooleanNot.
        let r: bool = !(a == b);
        (p == q) == r
    }";
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::ProofCheckElision,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count_nots = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
            .count()
    };

    // Original has 3 BooleanNot ops: `!(a < b)`, `!(c <= d)`, and `!(a == b)`.
    assert_eq!(count_nots(&original.artifact), 3);
    // After elision, both integer order negations flip to swapped `<=`/`<`; `!(a == b)` stays.
    assert_eq!(count_nots(&selected.artifact), 1);

    let machine = &selected.artifact.view().module().machines[0];
    let a = machine.parameters[0].id;
    let b = machine.parameters[1].id;
    let c = machine.parameters[2].id;
    let d = machine.parameters[3].id;
    assert!(machine.operations().any(|op| matches!(
        op.kind,
        OperationKind::IntegerLessOrEqual { left, right } if left == b && right == a
    )));
    assert!(machine.operations().any(|op| matches!(
        op.kind,
        OperationKind::IntegerLessThan { left, right } if left == d && right == c
    )));
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn control_flow_cleanup_swaps_negated_conditional_and_preserves_proofs() {
    let source = "machine entry(a: u64, b: u64, flag: bool) -> u64 {
        let not_eq: bool = !(a == b);
        match not_eq {
            true -> match !!flag {
                true -> a +% 1u64,
                _ -> b +% 2u64
            },
            // Proof obligation in the false arm: `a == b` implies `a - b` cannot underflow.
            _ -> a - b
        }
    }";
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::ControlFlowCleanup,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count_nots = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
            .count()
    };

    // Original has 3 BooleanNot ops: `!(a == b)` and `!!flag`.
    assert_eq!(count_nots(&original.artifact), 3);
    // Swapping conditional arms removes all 3 BooleanNot ops while post-opt recheck proves `a - b`.
    assert_eq!(count_nots(&selected.artifact), 0);

    // Negative twin: when the negated boolean is also returned, BooleanNot stays alive.
    let shared_source = "machine entry(a: u64, b: u64) -> bool {
        let not_eq: bool = !(a == b);
        match not_eq {
            true -> not_eq,
            _ -> false
        }
    }";
    let shared_selected = publish(shared_source, selection.clone()).unwrap();
    assert_eq!(count_nots(&shared_selected.artifact), 1);
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn copy_propagation_simplifies_boolean_true_equality_only() {
    let source = "machine entry(a: bool, b: bool) -> bool {
        let t: bool = true;
        let x: bool = a == t;
        let y: bool = true == b;
        // Negative twin: `b == false` is negation, not identity, so it must not collapse to `b`.
        let z: bool = b == false;
        (x == y) == z
    }";
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::CopyPropagation,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count_bool_eq = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| matches!(operation.kind, OperationKind::BooleanEqual { .. }))
            .count()
    };

    // Original has 5 BooleanEqual ops: `a == t`, `true == b`, `b == false`, `x == y`, `.. == z`.
    assert_eq!(count_bool_eq(&original.artifact), 5);
    // `a == t` and `true == b` both forward directly to `a` and `b`; `b == false`, `a == b`, and `.. == z` remain.
    assert_eq!(count_bool_eq(&selected.artifact), 3);

    let machine = &selected.artifact.view().module().machines[0];
    let a = machine.parameters[0].id;
    let b = machine.parameters[1].id;
    assert!(machine.operations().any(|op| matches!(
        op.kind,
        OperationKind::BooleanEqual { left, right } if left == a && right == b
    )));
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn control_flow_cleanup_preserves_canonical_rank_edge_order_when_swapping_negated_branch() {
    let source = "machine scan(acc: u64, flag: bool, fuel: u64) -> u64 terminates by fuel {
        transition fuel > 0u64 {
            true -> match !flag {
                true -> scan(acc +% 1u64, false, fuel - 1u64),
                false -> scan(acc +% 2u64, true, fuel - 1u64)
            },
            false -> acc
        }
    }";
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::ControlFlowCleanup,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count_negated_conditionals = |artifact: &terminal_codec::CanonicalTerminalArtifact| {
        let machine = &artifact.view().module().machines[0];
        machine
            .blocks
            .iter()
            .filter(|block| {
                matches!(
                    block.terminator,
                    terminal_psi::Terminator::Conditional { condition, .. }
                        if machine.operations().any(|op| {
                            op.result.scalar().is_some_and(|r| r.id == condition)
                                && matches!(
                                    op.kind,
                                    OperationKind::BooleanNot { .. }
                                        | OperationKind::BooleanEqual { .. }
                                )
                        })
                )
            })
            .count()
    };

    assert_eq!(count_negated_conditionals(&original.artifact), 1);
    assert_eq!(count_negated_conditionals(&selected.artifact), 0);
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn copy_propagation_and_elision_simplify_boolean_false_eq_and_zero_shifts() {
    let source = "machine entry(a: u64, b: u64, flag: bool, shift: u64) -> u64 {
        let f1: bool = !(flag == false);
        let f2: bool = (!flag) == false;
        let f3: bool = (flag == false) == false;
        let ord_eq_false: bool = (a < b) == false;
        let z_shl: u64 = 0u64 <<% shift;
        let z_shr: u64 = 0u64 >>% shift;
        // Negative twin: `shift <<% 1u64` and `1u64 <<% shift` must NOT collapse to 0.
        let kept_shl: u64 = 1u64 <<% shift;
        let base: u64 = z_shl +% z_shr +% kept_shl;
        match f1 == f2 && f3 == ord_eq_false {
            true -> base +% 1u64,
            false -> base
        }
    }";
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::ProofCheckElision,
        PsiOptimization::CopyPropagation,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count = |artifact: &terminal_codec::CanonicalTerminalArtifact,
                 pred: fn(&OperationKind) -> bool| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| pred(&operation.kind))
            .count()
    };

    let is_shl = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerShiftLeft { .. });
    let is_shr = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerShiftRight { .. });
    let is_not = |k: &OperationKind| matches!(k, OperationKind::BooleanNot { .. });

    assert_eq!(count(&original.artifact, is_shl), 2);
    assert_eq!(count(&original.artifact, is_shr), 1);
    assert_eq!(count(&original.artifact, is_not), 2);

    // `0u64 <<% shift` and `0u64 >>% shift` collapse to 0; `1u64 <<% shift` stays.
    assert_eq!(count(&selected.artifact, is_shl), 1);
    assert_eq!(count(&selected.artifact, is_shr), 0);
    // `!(flag == false)`, `(!flag) == false`, `(flag == false) == false`, and `(a < b) == false`
    // all simplify without any surviving `BooleanNot` ops.
    assert_eq!(count(&selected.artifact, is_not), 0);

    let machine = &selected.artifact.view().module().machines[0];
    let a = machine.parameters[0].id;
    let b = machine.parameters[1].id;
    assert!(machine.operations().any(|op| matches!(
        op.kind,
        OperationKind::IntegerLessOrEqual { left, right } if left == b && right == a
    )));
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn global_value_numbering_deduplicates_across_dominated_blocks_without_leaking_to_siblings() {
    let source = "machine entry(x: u64, y: u64, flag: bool) -> u64 {
        let dom_xor: u64 = x ^ 17u64;
        let dom_and: u64 = dom_xor & 255u64;
        match flag {
            true -> {
                // Recomputed in dominated arm with fresh literal constants and chained op:
                let dup_xor: u64 = 17u64 ^ x;
                let dup_and: u64 = dup_xor & 255u64;
                let sib_true: u64 = y ^ 99u64;
                dom_and +% dup_and +% sib_true
            },
            false -> {
                // Sibling arm must NOT reuse `sib_true` from the `true` arm,
                // but MUST still reuse `dom_and` from the dominating entry block.
                let dup_xor2: u64 = x ^ 17u64;
                let dup_and2: u64 = dup_xor2 & 255u64;
                let sib_false: u64 = y ^ 99u64;
                dup_and2 +% sib_false
            }
        }
    }";
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::GlobalValueNumbering,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count = |artifact: &terminal_codec::CanonicalTerminalArtifact,
                 pred: fn(&OperationKind) -> bool| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| pred(&operation.kind))
            .count()
    };

    let is_xor = |k: &OperationKind| matches!(k, OperationKind::IntegerBitwiseXor { .. });
    let is_and = |k: &OperationKind| matches!(k, OperationKind::IntegerBitwiseAnd { .. });

    // Original has 5 xors (`dom_xor`, `dup_xor`, `sib_true`, `dup_xor2`, `sib_false`)
    // and 3 ands (`dom_and`, `dup_and`, `dup_and2`).
    assert_eq!(count(&original.artifact, is_xor), 5);
    assert_eq!(count(&original.artifact, is_and), 3);

    // Dominator-tree GVN collapses `dup_xor`/`dup_xor2` and chained `dup_and`/`dup_and2`
    // in a single pass while preserving both sibling `y ^ 99u64` ops (3 xors, 1 and).
    assert_eq!(count(&selected.artifact, is_xor), 3);
    assert_eq!(count(&selected.artifact, is_and), 1);
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn control_flow_cleanup_preserves_short_circuit_negated_join_facts() {
    let source = "
        data ParsedFloat [copy] { ok: bool; bits: u64; }
        machine parse_float(x: u64, want_f64: bool) -> ParsedFloat {
            ParsedFloat { ok: want_f64, bits: x }
        }
        machine emit(x: u64) -> u64 { x }
        machine short_circuit_or(i: u64, expected_ty: u16) -> u64 {
            let want_f64: bool = expected_ty != 1u16;
            let pf: ParsedFloat = parse_float(i, want_f64);
            transition {
                !pf.ok || i >= 4095u64 -> emit(0u64),
                expected_ty == 0u16 -> emit(1u64),
                _ -> emit(i + 1u64)
            }
        }
        data Decl [copy] {
            parent_decl: u64;
            kind: u64;
            flags: u64;
            body_start: u64;
            body_len: u64;
        }
        data Arena { decls: [Decl; 4]; }
        machine need_bounds(limit: u64, arena: @mutable Arena, base: u64, blen: u64) -> bool
        requires base < 1000000000u64, blen < 1000000000u64, base + blen <= limit
        {
            true
        }
        machine short_circuit_and(limit: u64, arena: @mutable Arena, did: u64, covered: @mutable [u8; 4])
        requires did < 4u64
        {
            let d: Decl = arena.decls[did];
            let par_cov: bool = d.parent_decl > 0u64 && d.parent_decl < 4u64 && covered[d.parent_decl] != 0u8;
            let has_b: bool = !par_cov && d.kind == 1u64
                && (d.flags & 1u64) != 0u64
                && d.body_len > 0u64
                && d.body_start < 1000000000u64
                && d.body_len < 1000000000u64
                && d.body_start + d.body_len <= limit;
            let full_cov: bool = match par_cov {
                true -> true,
                _ -> match has_b {
                    true -> need_bounds(limit, arena, d.body_start, d.body_len),
                    _ -> false
                }
            };
            match full_cov {
                true -> { covered[did] = 1u8; },
                _ -> {}
            };
        }
        machine entry() -> u64 {
            mutable arena: Arena;
            mutable covered: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
            short_circuit_and(100u64, @mutable arena, 0u64, @mutable covered);
            short_circuit_or(10u64, 1u16)
        }
    ";
    let selection = PsiOptimizationSelections::new(PsiOptimization::ALL).unwrap();
    let selected = publish(source, selection.clone())
        .expect("short-circuit negated joins must recheck cleanly after Psi optimization");
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn sccp_folds_absorbing_constants_and_reflexive_ops_without_folding_signed_saturation() {
    let source = "machine entry(x: u64, shift: u64, u: u8, s: i8) -> u64 {
        let z_and: u64 = x & 0u64;
        let all_or: u64 = x | 0xffffffffffffffffu64;
        let z_xor: u64 = x ^ x;
        let z_sub: u64 = x -% x;
        let z_mul: u64 = x *% 0u64;
        let z_shl: u64 = 0u64 <<% shift;
        let z_shr: u64 = 0u64 >>% shift;
        let u_sat_max: u8 = u +| 255u8;
        let u_sat_zero: u8 = 0u8 -| u;
        // Negative twins: signed saturation must NOT fold (127i8 +| -1i8 = 126, 0i8 -| -5i8 = 5).
        let s_sat_add: i8 = s +| 127i8;
        let s_sat_sub: i8 = 0i8 -| s;
        let kept_signed: bool = s_sat_add == s_sat_sub;
        let branch_val: u64 = match x == x {
            true -> match x < x {
                true -> 999u64,
                false -> match x <= x {
                    true -> 7u64,
                    false -> 888u64
                }
            },
            false -> 777u64
        };
        let u_sum: u64 = match u_sat_max == 255u8 && u_sat_zero == 0u8 {
            true -> 1u64,
            false -> 2u64
        };
        let base: u64 = z_and +% z_xor +% z_sub +% z_mul +% z_shl +% z_shr +% branch_val +% u_sum;
        match kept_signed {
            true -> base ^ all_or,
            false -> base
        }
    }";
    let selection =
        PsiOptimizationSelections::new([PsiOptimization::SparseConditionalConstantPropagation])
            .unwrap();
    let original = publish(source, Default::default()).unwrap();
    let selected = publish(source, selection.clone()).unwrap();

    let count = |artifact: &terminal_codec::CanonicalTerminalArtifact,
                 pred: fn(&OperationKind) -> bool| {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| pred(&operation.kind))
            .count()
    };

    let is_and = |k: &OperationKind| matches!(k, OperationKind::IntegerBitwiseAnd { .. });
    let is_or = |k: &OperationKind| matches!(k, OperationKind::IntegerBitwiseOr { .. });
    let is_add = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerAdd { .. });
    let is_sub = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerSubtract { .. });
    let is_mul = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerMultiply { .. });
    let is_shl = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerShiftLeft { .. });
    let is_shr = |k: &OperationKind| matches!(k, OperationKind::WrappingIntegerShiftRight { .. });
    let is_lt = |k: &OperationKind| matches!(k, OperationKind::IntegerLessThan { .. });
    let is_le = |k: &OperationKind| matches!(k, OperationKind::IntegerLessOrEqual { .. });
    let is_sat_add = |k: &OperationKind| matches!(k, OperationKind::SaturatingIntegerAdd { .. });
    let is_sat_sub =
        |k: &OperationKind| matches!(k, OperationKind::SaturatingIntegerSubtract { .. });
    let is_const_8 = |k: &OperationKind| {
        matches!(
            k,
            OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(8),
            }
        )
    };

    assert_eq!(count(&original.artifact, is_and), 1);
    assert_eq!(count(&original.artifact, is_or), 1);
    assert_eq!(count(&original.artifact, is_add), 7);
    assert_eq!(count(&original.artifact, is_sub), 1);
    assert_eq!(count(&original.artifact, is_mul), 1);
    assert_eq!(count(&original.artifact, is_shl), 1);
    assert_eq!(count(&original.artifact, is_shr), 1);
    assert_eq!(count(&original.artifact, is_lt), 1);
    assert_eq!(count(&original.artifact, is_le), 1);
    assert_eq!(count(&original.artifact, is_sat_add), 2);
    assert_eq!(count(&original.artifact, is_sat_sub), 2);
    assert_eq!(count(&original.artifact, is_const_8), 0);

    // Every absorbing op, reflexive comparison, and the entire joined sum (`base == 8u64`)
    // folds directly inside a single SCCP pass.
    assert_eq!(count(&selected.artifact, is_and), 0);
    assert_eq!(count(&selected.artifact, is_or), 0);
    assert_eq!(count(&selected.artifact, is_add), 0);
    assert_eq!(count(&selected.artifact, is_sub), 0);
    assert_eq!(count(&selected.artifact, is_mul), 0);
    assert_eq!(count(&selected.artifact, is_shl), 0);
    assert_eq!(count(&selected.artifact, is_shr), 0);
    assert_eq!(count(&selected.artifact, is_lt), 0);
    assert_eq!(count(&selected.artifact, is_le), 0);
    assert!(count(&selected.artifact, is_const_8) >= 1);
    // Negative twins: only unsigned saturating add/sub fold; signed remain intact.
    assert_eq!(count(&selected.artifact, is_sat_add), 1);
    assert_eq!(count(&selected.artifact, is_sat_sub), 1);
    assert_eq!(selected.artifact.optimization().selections(), &selection);
}

#[test]
fn optimization_keeps_power_of_two_multiply_traps_even_for_dead_results() {
    use terminal_psi::TrappingIntegerOperation;
    let selection = PsiOptimizationSelections::new([
        PsiOptimization::SparseConditionalConstantPropagation,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .unwrap();
    for returned in ["product", "input"] {
        let source = format!(
            "machine entry(input: u64) -> u64 crashes? Trap {{
            let product: u64 = input *! 8u64;
            {returned}
        }}"
        );
        for passes in [Default::default(), selection.clone()] {
            let published = publish(&source, passes).unwrap();
            let traps = published
                .artifact
                .view()
                .module()
                .machines
                .iter()
                .flat_map(|machine| machine.operations())
                .filter(|operation| {
                    matches!(
                        operation.kind,
                        OperationKind::TrappingInteger {
                            operation: TrappingIntegerOperation::Multiply { .. }
                        }
                    )
                })
                .count();
            assert_eq!(traps, 1, "{source}");
        }
    }
}

#[test]
fn copy_propagation_reads_the_mutated_place_after_an_indirect_call() {
    use semantic_vocabulary::IntegerValue;
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
        TerminalScalarValue,
    };
    let source = "data Change = machine(value: @mutable u64) reaches none;
        machine assign(value: @mutable u64) reaches none { $value = 42; }
        machine keep(value: @mutable u64) reaches none {}
        machine apply(change: Change, original: u64) -> u64 reaches none terminates? {
            mutable cell: u64 = original;
            change(@mutable cell);
            cell
        }
        machine entry(write: bool) -> u64 reaches none terminates? {
            let change: Change = match write { true -> assign, false -> keep };
            apply(change, 7)
        }";
    let selection = PsiOptimizationSelections::new([PsiOptimization::CopyPropagation]).unwrap();
    for passes in [Default::default(), selection] {
        let published = publish(source, passes).unwrap();
        let view = published.artifact.view();
        assert!(
            view.module()
                .machines
                .iter()
                .flat_map(|machine| machine.operations())
                .any(|operation| matches!(operation.kind, OperationKind::CallMachine { .. }))
        );
        let program = TerminalProgram::borrow(view).unwrap();
        for (write, expected) in [(true, 42), (false, 7)] {
            let arguments = [TerminalScalarValue::Boolean(write)];
            let mut instance = program
                .instantiate(TerminalInstantiation {
                    scalar_arguments: &arguments,
                    ..Default::default()
                })
                .unwrap();
            let outcome = instance
                .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
                .unwrap();
            assert!(
                matches!(outcome, TerminalExecutionStatus::Complete(
                TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(value), ..
                })
            ) if value == expected),
                "write={write}, outcome={outcome:?}"
            );
        }
    }
}
