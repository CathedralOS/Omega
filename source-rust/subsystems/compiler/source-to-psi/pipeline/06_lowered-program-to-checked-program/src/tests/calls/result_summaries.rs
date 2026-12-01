use crate::tests::*;

/// Machine 2 as written, with a consumer that requires `x <= limit` and an
/// entry that passes what machine 2 returns for its own formal to it.
fn through(helper: Machine, limit: u128, entry_requires: Vec<Proposition>) -> Vec<Machine> {
    let consumer = Machine {
        requires: vec![at_most(1, limit)],
        ..machine(vec![u32_type()], vec![returns(slot(0, u32_type()))])
    };
    let entry = Machine {
        requires: entry_requires,
        ..machine(
            vec![u32_type()],
            vec![returns(call(3, vec![call(2, vec![slot(0, u32_type())])]))],
        )
    };
    vec![entry, helper, consumer]
}

fn identity(requires: Vec<Proposition>) -> Machine {
    Machine {
        requires,
        ..machine(vec![u32_type()], vec![returns(slot(0, u32_type()))])
    }
}

fn with_local_results(machines: Vec<Machine>, local: &[u64]) -> crate::lowering::Elaboration {
    let mut elaboration = lower(machines).unwrap();
    elaboration.local_results = local.iter().copied().map(id).collect();
    elaboration
}

fn accepted(machines: Vec<Machine>, local: &[u64]) -> crate::AcceptedClosure {
    match judge(Ok(with_local_results(machines, local))).unwrap() {
        RouteVerdict::Accepted(accepted) => *accepted,
        verdict => panic!("the program must be accepted: {verdict:?}"),
    }
}

/// A private helper returns its bounded input and writes no `ensures`. Its
/// caller may pass the result where that bound is required, and every
/// certificate involved, the summary's own included, is the kernel's.
#[test]
fn a_caller_uses_what_a_private_helper_returns() {
    let accepted = accepted(
        through(identity(vec![at_most(1, 10)]), 10, vec![at_most(1, 5)]),
        &[2],
    );
    let helper = &accepted.elaboration.module.machines[1];
    assert_eq!(helper.contract.ensures.len(), 1);
    assert!(!verdicts(&accepted.elaboration, &accepted.discharge, 2, guarantee).is_empty());
    assert!(!verdicts(&accepted.elaboration, &accepted.discharge, 2, published).is_empty());
    for (machine, result) in accepted.discharge.machines.iter() {
        for (obligation, verdict) in result.verdicts.iter() {
            if let Ok(Discharged::Certificate(evidence)) = verdict {
                assert_kernel_accepted(&accepted.elaboration, machine.get(), obligation, evidence);
            }
        }
    }
}

/// The same program when the helper is not one whose body its callers may
/// read (a public machine, a requirement): only its written
/// contract crosses, and that says nothing of the result.
#[test]
fn a_boundary_machine_keeps_its_written_contract() {
    let machines = through(identity(vec![at_most(1, 10)]), 10, vec![at_most(1, 5)]);
    let unproved = rejected(machines);
    assert!(
        unproved
            .iter()
            .any(|row| row.machine == id(1) && requirement(&row.kind))
    );
}

/// A summary states what the body returns and no more: an unbounded input
/// returned as it is does not meet a bound, summarized or not.
#[test]
fn a_summary_does_not_bound_an_unbounded_result() {
    let RouteVerdict::Rejected { unproved, .. } = judge(Ok(with_local_results(
        through(identity(Vec::new()), 10, Vec::new()),
        &[2],
    )))
    .unwrap() else {
        panic!("nothing bounds the value passed on")
    };
    assert!(
        unproved
            .iter()
            .any(|row| row.machine == id(1) && requirement(&row.kind))
    );
}

/// Two normal returns: the input when it is at most 60, and 40 otherwise.
/// The summary is what both establish, a result of at most 60, and is no
/// alternative per return.
#[test]
fn returns_that_differ_are_summarized_by_what_all_establish() {
    let helper = machine(
        vec![u32_type()],
        vec![
            guarded(
                compare(Strict::LessOrEqual, slot(0, u32_type()), unsigned(60)),
                slot(0, u32_type()),
            ),
            returns(unsigned(40)),
        ],
    );
    let accepted = accepted(through(helper, 60, Vec::new()), &[2]);
    let summary = &accepted.elaboration.module.machines[1].contract.ensures[0];
    assert!(matches!(&summary.proposition, Proposition::LessOrEqual(..)));
    assert_eq!(
        verdicts(&accepted.elaboration, &accepted.discharge, 2, guarantee).len(),
        2
    );
}

/// A result that is computed, not copied, has no equation to cross with:
/// what crosses is the bound its definition gives it.
#[test]
fn a_computed_result_crosses_as_its_bounds() {
    let successor = || Machine {
        requires: vec![at_most(1, 10)],
        ..machine(
            vec![u32_type()],
            vec![returns(strict(
                Strict::Add,
                slot(0, u32_type()),
                unsigned(1),
            ))],
        )
    };
    accepted(through(successor(), 11, vec![at_most(1, 10)]), &[2]);
    // One less than what the body can return is not established.
    let RouteVerdict::Rejected { unproved, .. } = judge(Ok(with_local_results(
        through(successor(), 10, vec![at_most(1, 10)]),
        &[2],
    )))
    .unwrap() else {
        panic!("the successor of 10 is 11")
    };
    assert!(
        unproved
            .iter()
            .any(|row| row.machine == id(1) && requirement(&row.kind))
    );
}

/// A helper's summary uses the summary of the helper it calls.
#[test]
fn summaries_compose_callees_first() {
    let forward = Machine {
        requires: vec![at_most(1, 10)],
        ..machine(
            vec![u32_type()],
            vec![returns(call(4, vec![slot(0, u32_type())]))],
        )
    };
    let mut machines = through(forward, 10, vec![at_most(1, 5)]);
    machines.push(identity(vec![at_most(1, 10)]));
    let accepted = accepted(machines, &[2, 4]);
    for helper in [1, 3] {
        assert_eq!(
            accepted.elaboration.module.machines[helper]
                .contract
                .ensures
                .len(),
            1
        );
    }
}

/// The forwarder can learn its bound only after its callee publishes. Compare
/// a single pass so the second result pass cannot hide a stale first result.
#[test]
fn parallel_result_searches_see_the_same_published_clauses_as_serial_searches() {
    let infer = |workers| {
        let forward = Machine {
            requires: vec![at_most(1, 10)],
            ..machine(
                vec![u32_type()],
                vec![returns(call(4, vec![slot(0, u32_type())]))],
            )
        };
        let mut machines = through(forward, 11, vec![at_most(1, 10)]);
        machines.push(Machine {
            requires: vec![at_most(1, 10)],
            ..machine(
                vec![u32_type()],
                vec![returns(strict(
                    Strict::Add,
                    slot(0, u32_type()),
                    unsigned(1),
                ))],
            )
        });
        let mut program = with_local_results(machines, &[3, 2, 4]);
        let mut activity = crate::ProofSearchActivity::default();
        let mut unreached = crate::Unreached::new(&program);
        let inhabitation = crate::prepare_inhabitation(&program.module, id(1)).unwrap();
        let mut scope = crate::prepare_replay(&mut program, &mut activity).unwrap();
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| scope.infer_results(&mut unreached, &inhabitation, &mut activity))
            .unwrap();
        assert!(!program.module.machines[1].contract.ensures.is_empty());
        program.module
    };
    assert_eq!(infer(4), infer(1));
}

/// A private generic helper's checked result reaches its package's callers
/// whether or not that package is the compilation's subject: importing a
/// package does not change which calls are inside its verification unit
/// (state_contracts.md, "Local call summaries"). A public helper publishes
/// only its written contract, and a helper that can return `true` has no
/// `result == false` summary to give.
#[test]
fn private_generic_results_stay_inside_the_verification_unit() {
    let source = r#"
machine same<T>(left: @T, right: @T) -> bool { false }
machine compare<T>(left: @T, right: @T) -> bool { same::<T>(left, right) }
machine hold(direct: bool) -> bool requires direct == false { true }
machine entry() -> bool {
    let left: u64 = 1;
    let right: u64 = 1;
    let direct: bool = compare::<u64>(@left, @right);
    hold(direct)
}
"#;
    for (public, subject, false_result) in [
        (false, true, true),
        (true, true, true),
        (false, false, true),
        (false, true, false),
    ] {
        let source = if public {
            source.replace("machine same<", "public machine same<")
        } else {
            source.to_owned()
        };
        let source = if false_result {
            source
        } else {
            source.replace("{ false }", "{ true }")
        };
        let typed = crate::preparation::prepare_typed_trees(
            crate::tests::boundary_calls::typed(&source),
            &[],
            &[],
        )
        .expect("the complete source preparation must retain its generic applications");
        let entry = crate::tests::boundary_calls::entry(typed.trees());
        let subjects = if subject { &[None][..] } else { &[][..] };
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects,
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to Psi")
        .program;
        let mut verdicts = crate::judge_compilation(prepared).into_iter();
        let primary = verdicts.next().unwrap().unwrap();
        if !public && false_result {
            let RouteVerdict::Accepted(accepted) = primary else {
                panic!("the caller must get the checked private result: {primary:?}");
            };
            let false_results = accepted
                .elaboration
                .module
                .machines
                .iter()
                .filter(|machine| {
                    let terminal_psi::TerminalMachineResult::Scalar(result) = &machine.result
                    else {
                        return false;
                    };
                    if result.scalar_type != ScalarType::Boolean {
                        return false;
                    }
                    machine.contract.ensures.iter().any(|clause| {
                        clause.proposition
                            == Proposition::Equal(
                                ScalarTerm::value(result.id, ScalarType::Boolean),
                                ScalarTerm::Boolean(false),
                            )
                    })
                })
                .count();
            assert_eq!(
                false_results, 2,
                "both private calls need their own summary"
            );
            accepted.publish_invocation().unwrap();
        } else {
            let missing_requirement = match &primary {
                RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved) => {
                    unproved.iter().any(|row| {
                        matches!(row.kind, ObligationKind::CallRequirement { .. })
                            && row.statement.contains("call hold")
                            && row.statement.contains("direct == false")
                    })
                }
                _ => false,
            };
            assert!(
                missing_requirement,
                "the caller must prove its actual requirement: public={public}, subject={subject}, false_result={false_result}: {primary:?}"
            );
        }
        // A concrete result never excuses checking the generic declaration.
        let templates = verdicts.collect::<Vec<_>>();
        assert!(!templates.is_empty());
        assert!(
            templates
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
            "the independent generic bodies must still be checked: {templates:?}"
        );
    }
}

#[test]
fn a_normal_return_preserves_the_condition_checked_by_a_private_helper() {
    let source =
        include_str!("../../../tests/fixtures/local_call_summaries/pass/guarded_slice/main.omg");
    let check = |text: &str| {
        crate::tests::boundary_calls::compilation_results_of(&crate::tests::boundary_calls::typed(
            text,
        ))
    };
    let verdicts = check(source);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "{verdicts:?}"
    );

    for unchecked in [
        source.replace("false -> stopped()", "false -> done()"),
        source.replace("machine verify", "public machine verify"),
    ] {
        let verdicts = check(&unchecked);
        assert!(verdicts.iter().any(|v| matches!(v, Ok(RouteVerdict::Rejected {unproved, ..}) if unproved.iter().any(|row| row.reject_diagnostic().message.contains("operation safety")))), "{verdicts:?}");
    }
}

#[test]
fn private_helper_writes_through_mutable_record_formal_reach_same_unit_callers() {
    let positive = r#"
data Counter { value: u32; }
data Wrapper { inner: Counter; }

machine entry(next: u32) -> u32 {
    let mutable counter: Counter = Counter { value: 9 };
    clear(@mutable counter);
    let a: u32 = require_zero(counter.value);
    assign(@mutable counter, next);
    let _b: u32 = require_equal(counter.value, next);
    let mutable wrapped: Wrapper = Wrapper { inner: Counter { value: 5 } };
    clear_nested(@mutable wrapped);
    let _c: u32 = require_zero(wrapped.inner.value);
    a

    machine clear(target: @mutable Counter) {
        target.value = 0;
    }

    machine assign(target: @mutable Counter, value: u32) {
        target.value = value;
    }

    machine clear_nested(target: @mutable Wrapper) {
        target.inner.value = 0;
    }

    machine require_zero(v: u32) -> u32 requires v == 0 { v }
    machine require_equal(actual: u32, expected: u32) -> u32 requires actual == expected { actual }
}
"#;
    let check = |text: &str| {
        crate::tests::boundary_calls::compilation_results_of(&crate::tests::boundary_calls::typed(
            text,
        ))
    };
    let verdicts = check(positive);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "private nested helpers writing through @mutable record formals must summarize: {verdicts:?}"
    );

    let branching_negative = r#"
data Counter { value: u32; }

machine entry(flag: bool) -> u32 {
    let mutable counter: Counter = Counter { value: 9 };
    maybe_clear(@mutable counter, flag);
    require_zero(counter.value)

    machine maybe_clear(target: @mutable Counter, zero: bool) {
        transition zero {
            true -> { target.value = 0; },
            false -> { target.value = 1; },
        }
    }

    machine require_zero(v: u32) -> u32 requires v == 0 { v }
}
"#;
    let public_negative = r#"
public data Counter { value: u32; }

public machine clear(target: @mutable Counter) {
    target.value = 0;
}

machine require_zero(v: u32) -> u32 requires v == 0 { v }

machine entry() -> u32 {
    let mutable counter: Counter = Counter { value: 9 };
    clear(@mutable counter);
    require_zero(counter.value)
}
"#;
    for negative in [branching_negative, public_negative] {
        let verdicts = check(negative);
        assert!(
            verdicts.iter().any(|v| matches!(
                v,
                Ok(RouteVerdict::Rejected { unproved, .. })
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))
            )),
            "inconsistent or public mutable-borrow writes must not prove require_zero: {verdicts:?}"
        );
    }
}

#[test]
fn private_helper_summarizes_mutable_scalar_write_alongside_scalar_return() {
    let positive = r#"
machine entry() -> u32 {
    let mutable value: u32 = 9;
    let ok: bool = reset_and_ok(@mutable value);
    require_both(ok, value)

    machine reset_and_ok(target: @mutable u32) -> bool {
        target = 0;
        true
    }

    machine require_both(ok: bool, v: u32) -> u32 requires ok == true && v == 0 { v }
}
"#;
    let check = |text: &str| {
        crate::tests::boundary_calls::compilation_results_of(&crate::tests::boundary_calls::typed(
            text,
        ))
    };
    let verdicts = check(positive);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "private nested helper must summarize both @mutable scalar write and scalar return: {verdicts:?}"
    );

    for negative in [
        positive.replace("target = 0;", "target = 1;"),
        positive.replace("true\n    }", "false\n    }"),
    ] {
        let verdicts = check(&negative);
        assert!(
            verdicts.iter().any(|v| matches!(
                v,
                Ok(RouteVerdict::Rejected { unproved, .. })
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))
            )),
            "wrong mutable write or wrong return value must be rejected: {verdicts:?}"
        );
    }
}
