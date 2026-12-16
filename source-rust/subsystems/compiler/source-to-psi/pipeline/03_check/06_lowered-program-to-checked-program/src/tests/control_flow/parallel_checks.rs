use crate::ProofSearchActivity;
use crate::tests::*;
use worker_budget::ExecutionBudget;

fn cohort(valid: bool) -> crate::lowering::Elaboration {
    let entry = Machine {
        requires: vec![at_least(1, u128::from(valid)), at_most(1, 100)],
        ..machine(
            vec![u32_type()],
            vec![returns(call(2, vec![slot(0, u32_type())]))],
        )
    };
    let helper = Machine {
        requires: vec![at_least(1, 1)],
        ..machine(
            vec![u32_type()],
            vec![returns(strict(
                Strict::Subtract,
                slot(0, u32_type()),
                unsigned(1),
            ))],
        )
    };
    let mut machines = vec![entry, helper];
    machines.extend((0..30).map(|_| add_of_formals(vec![at_most(1, 100), at_most(2, 100)])));
    lower(machines).unwrap()
}

#[test]
fn parallel_checks_preserve_inference_proofs_and_refused_obligations() {
    for valid in [true, false] {
        let input = cohort(valid);
        let mut expected = None;
        for workers in [1, 2, 4, 8] {
            let budget = ExecutionBudget::with_workers(workers).unwrap();
            budget.run(|| {
                let mut elaboration = input.clone();
                let mut activity = ProofSearchActivity::default();
                let result = discharge(&mut elaboration, &mut activity).unwrap();
                let mut refused = 0;
                for (machine, checked) in result.machines.iter() {
                    for (obligation, verdict) in checked.verdicts.iter() {
                        match verdict {
                            Ok(Discharged::ProofEvidence(evidence)) => {
                                assert_kernel_accepted(
                                    &elaboration,
                                    machine.get(),
                                    obligation,
                                    evidence,
                                );
                            }
                            Err(_) => refused += 1,
                            _ => {}
                        }
                    }
                }
                assert_eq!(refused == 0, valid);
                // Includes inferred contracts, proof trees, knowledge IDs,
                // source correspondence and ordered positive/negative verdicts.
                let facts = elaboration.tables.machines.map(|_, tables| {
                    tables
                        .knowledge
                        .values()
                        .map(|row| {
                            tables
                                .propositions
                                .get(row.proposition)
                                .expect("each knowledge row names a proposition")
                        })
                        .collect::<Vec<_>>()
                });
                // Compare the actual propositions and their row IDs. The interner's
                // randomized hash buckets are scratch local to each compilation.
                for (_, tables) in elaboration.tables.machines.iter_mut() {
                    tables.propositions = Default::default();
                }
                let found = format!("{elaboration:?}{facts:?}{result:?}");
                if let Some(expected) = &expected {
                    assert_eq!(&found, expected);
                } else {
                    expected = Some(found);
                }
            });
        }
    }
}

#[test]
fn parallel_checks_select_the_lowest_structurally_failing_machine() {
    let mut settled = cohort(true);
    let mut activity = ProofSearchActivity::default();
    discharge(&mut settled, &mut activity).unwrap();
    let mut input = settled;
    // Both machines fail before proof search. Higher identities may finish
    // first, but cannot replace the refusal the sequential walk selected.
    for (machine, tables) in input.tables.machines.iter_mut() {
        if matches!(machine.get(), 2 | 17) {
            assert!(!tables.knowledge.is_empty());
        } else {
            tables.knowledge = Default::default();
        }
    }
    for workers in [1, 2, 4, 8] {
        let budget = ExecutionBudget::with_workers(workers).unwrap();
        for _ in 0..4 {
            let mut activity = ProofSearchActivity::default();
            let error = budget
                .run(|| discharge(&mut input.clone(), &mut activity))
                .unwrap_err();
            assert_eq!(error.site.in_machine().unwrap().0, id(2));
            assert_eq!(error.detail, "knowledge rows already present");
        }
    }
}

#[test]
fn late_declarations_preserve_call_requirements_and_termination_checks() {
    use std::fmt::Write;

    // Populate multiple pages of declarations and contract clauses. Keep the
    // padding identical when changing only the final call or its guarantee.
    let mut prefix = String::new();
    for index in 0..129 {
        writeln!(prefix, "const seed{index}: u64 = {index};").unwrap();
    }
    for index in 0..65 {
        writeln!(
            prefix,
            "machine prior{index}(value: u64) -> u64
            requires value >= 1, value <= 100 {{ value }}"
        )
        .unwrap();
    }
    let tail = "
        data LateBox<T> [copy] { item: T; }
        data Pair [copy] { left: u64; right: u64; }
        machine sum(pair: Pair) -> u64
            requires pair.left <= 10, pair.right <= 12
            ensures result == pair.left + pair.right { pair.left + pair.right }
        machine example() -> u64 {
            let boxed: LateBox<u64> = LateBox::<u64> { item: seed20 };
            boxed.item + sum(Pair { left: 10, right: 12 })
        }
    ";
    let check = |source: &str| crate::tests::entryless::judged(&format!("{prefix}{source}"), false);
    let valid = check(tail);
    assert!(matches!(valid, RouteVerdict::Accepted(_)), "{valid:?}");
    let invalid = check(&tail.replace("left: 10", "left: 99"));
    assert!(
        matches!(invalid, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })
            && row.statement.contains("sum"))),
        "{invalid:?}"
    );
    let unranked = check(
        "public machine pending() -> u64 terminates? { 1 }
        machine example() -> u64 { pending() }",
    );
    assert!(
        matches!(unranked, RouteVerdict::Rejected { ref exceeded, .. }
        if exceeded.iter().any(|failure| failure.axis == crate::ceilings::Axis::Termination
            && failure.statement.contains("pending"))),
        "{unranked:?}"
    );
}
