//! Data indexed by values, and theorems proved by induction over it.
//!
//! `Vector<Length, Total>` has no layout: a value of it is evidence that a
//! list of that length and sum exists. Stage 05 declares it as the kernel's
//! indexed family over an integer vocabulary, and a theorem machine over
//! erased evidence of it as a statement for every index and every value.
//! Stage 06 proves each case of the data with the integer search and
//! assembles the cases with the family's induction.

use crate::laws::{SignatureJudgment, UnprovedLaw};
use crate::tests::*;

const BOUND: &str =
    include_str!("../../../tests/fixtures/indexed_family/pass/vector_sum_bound/main.omg");
const TOO_TIGHT: &str =
    include_str!("../../../tests/fixtures/indexed_family/fail/vector_sum_bound_too_tight/main.omg");
const CITATION: &str = "        vector_bound::<previous, previous_total>(tail);\n";

fn proofs(source: &str) -> String {
    let start = source.find("data Vector").expect("the fixture's data");
    let end = source.find("data Main").expect("the fixture's entry state");
    source[start..end].to_owned()
}

fn judged(source: &str) -> Vec<RouteVerdict> {
    let typed = crate::tests::build_purpose::frontier_with_core(
        source,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[],
    );
    let prepared = crate::prepare_fixture(typed);
    let scope = source_provenance::DependencyScope::Product;
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
        crate::tests::build_purpose::roster(
            &[],
            &[Some(crate::tests::build_purpose::package())],
            scope,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    crate::judge_compilation(compilation.program)
        .into_iter()
        .map(|verdict| verdict.expect("a judged part"))
        .collect()
}

fn signature(verdicts: &[RouteVerdict]) -> &SignatureJudgment {
    let mut laws = None;
    for verdict in verdicts {
        match verdict {
            RouteVerdict::Accepted(_) => {}
            RouteVerdict::Laws(judgment) => {
                assert!(laws.replace(&**judgment).is_none(), "one signature");
            }
            other => panic!("every part must be accepted: {other:?}"),
        }
    }
    laws.expect("the signature's judgment")
}

fn unproved(verdicts: &[RouteVerdict]) -> &UnprovedLaw {
    let mut laws = verdicts.iter().filter_map(|verdict| match verdict {
        RouteVerdict::UnprovedLaws(laws) => Some(laws),
        RouteVerdict::Laws(judgment) => panic!("the law must not be accepted: {judgment:?}"),
        _ => None,
    });
    let (Some([law]), None) = (laws.next().map(Vec::as_slice), laws.next()) else {
        panic!("expected exactly one unproved law: {verdicts:?}")
    };
    law
}

fn refused(verdicts: &[RouteVerdict]) -> Vec<&str> {
    verdicts
        .iter()
        .flat_map(|verdict| match verdict {
            RouteVerdict::Rejected { violations, .. } => violations
                .iter()
                .map(|violation| violation.statement.as_str())
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect()
}

#[test]
fn the_sum_of_a_vector_is_bounded_by_induction_over_it() {
    let verdicts = judged(&proofs(BOUND));
    let judgment = signature(&verdicts);
    let [law] = judgment.laws.as_slice() else {
        panic!("one law: {judgment:?}")
    };
    assert_eq!(law.machine, "vector_bound");
    let MathematicalCoreDecision::Judged(receipt) = law.decision;
    assert_eq!(receipt.context_depth, 0);
    // The theorem rests on the integer vocabulary and the laws of integers
    // its two cases used, and on nothing about the data: the family, its
    // constructors and the induction are definitions.
    assert!(receipt.assumption_closure > 0, "{receipt:?}");
    // The proof evidence the kernel judged is closed and checks on its own.
    let mut checked =
        terminal_codec::decode_mathematical_proof_evidence(&law.proof_evidence).unwrap();
    proof_admission::verify_mathematical_proof_evidence(
        &mut checked.arena,
        &checked.proof_evidence,
        &mut Default::default(),
    )
    .unwrap();
    eprintln!(
        "vector_bound: {} conversion steps, {} assumptions",
        law.conversion_steps, receipt.assumption_closure
    );
}

#[test]
fn a_bound_one_element_can_break_is_refused() {
    let source = proofs(TOO_TIGHT);
    assert_eq!(
        source,
        proofs(BOUND).replace(
            "ensures embed(Total) <= 10 * embed(Length)",
            "ensures embed(Total) <= 9 * embed(Length)"
        )
    );
    let verdicts = judged(&source);
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "vector_bound");
    assert_eq!(law.cause, UnprovedCause::NoDerivation);
    // The empty list satisfies the tighter bound; the longer one does not.
    assert_eq!(
        law.statement,
        "cannot prove ensures contract for `vector_bound` in the case `Vector::Cons`: \
         embed(Total) <= 9 * embed(Length)"
    );
    assert_eq!(
        law.detail,
        "no proof of this case from what the data requires of it and the theorem at the \
         children the body cites"
    );
}

#[test]
fn the_step_needs_the_theorem_at_the_tail() {
    // The same theorem whose step does not cite it at the tail has no
    // induction hypothesis, and the longer list's bound does not follow.
    let source = proofs(BOUND).replace(CITATION, "");
    assert_ne!(source, proofs(BOUND));
    let verdicts = judged(&source);
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "vector_bound");
    assert_eq!(law.cause, UnprovedCause::NoDerivation);
}

#[test]
fn a_step_may_not_require_more_than_the_data_gives() {
    // The data lets an element be ten. A step that requires nine asks for
    // something no case of the data promises.
    let source = proofs(BOUND).replace(
        "    requires head <= 10 && embed(previous) + 1 == embed(Length)\n             && embed(previous_total)",
        "    requires head <= 9 && embed(previous) + 1 == embed(Length)\n             && embed(previous_total)",
    );
    assert_ne!(source, proofs(BOUND));
    let verdicts = judged(&source);
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "vector_bound");
    assert_eq!(law.cause, UnprovedCause::NoDerivation);
    assert_eq!(
        law.detail,
        "what the step of this case requires does not follow from what the data requires of \
         the case"
    );
}

#[test]
fn the_theorem_is_cited_at_the_index_the_child_has() {
    // The tail is a vector of `previous` elements summing to
    // `previous_total`. Citing the theorem with the two exchanged is a
    // statement about another vector.
    let source = proofs(BOUND).replace(
        CITATION,
        "        vector_bound::<previous_total, previous>(tail);\n",
    );
    assert_ne!(source, proofs(BOUND));
    let verdicts = judged(&source);
    let refused = refused(&verdicts);
    assert!(
        matches!(refused.as_slice(), [detail]
            if detail.contains("theorem cited at another index than the case declares for that child")),
        "{verdicts:?}"
    );
}

/// The data and theorem of `samples/spec/language/source_indexed_binary_tree`:
/// a case with two children, each at its own index, and a step that cites
/// the theorem at both.
const TREE: &str = r"
data Tree<Nodes: u64, Total: u64>
    requires ((self in Tree::Empty) && (Nodes == 0 && Total == 0)) || ((self in Tree::Fork) && (self.head <= 10 && embed(self.left_nodes) + embed(self.right_nodes) + 1 == embed(Nodes)
              && embed(self.left_total) + embed(self.right_total) + embed(self.head) == embed(Total)))
{
    case Empty;
    case Fork(left_nodes: u64, left_total: u64, right_nodes: u64, right_total: u64, head: u64,
              left [erased]: Tree<left_nodes, left_total>, right [erased]: Tree<right_nodes, right_total>);
}
machine tree_bound<Nodes: u64, Total: u64>(evidence [erased]: Tree<Nodes, Total>)
terminates by Nodes
ensures embed(Total) <= 10 * embed(Nodes)
{
    transition evidence {
        Tree::Empty { .. } -> done(),
        Tree::Fork { left_nodes, left_total, right_nodes, right_total, head, left, right, .. }
            -> step(left_nodes, left_total, right_nodes, right_total, head, left, right)
    }
    machine done() requires Nodes == 0 && Total == 0 {}
    machine step(left_nodes: u64, left_total: u64, right_nodes: u64, right_total: u64, head: u64,
               left [erased]: Tree<left_nodes, left_total>, right [erased]: Tree<right_nodes, right_total>)
    requires head <= 10 && embed(left_nodes) + embed(right_nodes) + 1 == embed(Nodes)
             && embed(left_total) + embed(right_total) + embed(head) == embed(Total)
    {
        tree_bound::<left_nodes, left_total>(left);
        tree_bound::<right_nodes, right_total>(right);
    }
}
";

#[test]
fn a_tree_with_two_children_needs_the_theorem_at_both() {
    let verdicts = judged(TREE);
    let judgment = signature(&verdicts);
    let [law] = judgment.laws.as_slice() else {
        panic!("one law: {judgment:?}")
    };
    assert_eq!(law.machine, "tree_bound");
    assert!(
        matches!(law.decision, MathematicalCoreDecision::Judged(_)),
        "{law:?}"
    );
    eprintln!("tree_bound: {} conversion steps", law.conversion_steps);

    // Without the theorem at the right child the bound does not follow.
    let one_sided = TREE.replace(
        "        tree_bound::<right_nodes, right_total>(right);\n",
        "",
    );
    assert_ne!(one_sided, TREE);
    let verdicts = judged(&one_sided);
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "tree_bound");
    assert_eq!(law.cause, UnprovedCause::NoDerivation);
    assert!(
        law.statement.contains("in the case `Tree::Fork`"),
        "{law:?}"
    );
}

const RUNNING: &str = include_str!(
    "../../../tests/fixtures/indexed_family/pass/evidence_in_a_running_machine/main.omg"
);
const TOO_LARGE: &str = include_str!(
    "../../../tests/fixtures/indexed_family/fail/evidence_of_an_element_too_large/main.omg"
);
const ONE: &str = "Vector::Cons { previous: 0, previous_total: 0, head: 7, tail: nil }";

/// The laws judged for `machine`, as how many assumptions each rests on.
fn closures(verdicts: &[RouteVerdict], machine: &str) -> Vec<u32> {
    verdicts
        .iter()
        .filter_map(|verdict| match verdict {
            RouteVerdict::Laws(judgment) => Some(&judgment.laws),
            _ => None,
        })
        .flatten()
        .filter(|law| law.machine == machine)
        .map(|law| match law.decision {
            MathematicalCoreDecision::Judged(receipt) => receipt.assumption_closure,
        })
        .collect()
}

#[test]
fn a_citation_emits_no_call() {
    // `bounded` cites `vector_bound` only for its guarantee. The citation is
    // a theorem application that names the theorem's machine, on a jump,
    // and no operation of any machine calls the theorem, in the closure or
    // in a generic machine's check form.
    let typed = crate::tests::build_purpose::frontier_with_core(
        &proofs(RUNNING),
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[],
    );
    let prepared = crate::prepare_fixture(typed);
    let scope = source_provenance::DependencyScope::Product;
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
        crate::tests::build_purpose::roster(
            &[],
            &[Some(crate::tests::build_purpose::package())],
            scope,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) =
        &compilation.program
    else {
        panic!("the compilation is prepared");
    };
    let mut elaborations = vec![prepared.closure.as_ref().expect("the closure")];
    for form in &prepared.forms {
        elaborations.extend(form.forms.as_ref().expect("the check forms"));
    }
    let mut applications = 0;
    for elaboration in elaborations {
        let module = &elaboration.module;
        let name = |id| {
            elaboration
                .names
                .get(id)
                .map(|names| names.machine.as_str())
        };
        let theorem = module
            .machines
            .iter()
            .find(|machine| name(machine.id) == Some("vector_bound"))
            .expect("the theorem's machine")
            .id;
        for machine in &module.machines {
            for operation in machine.blocks.iter().flat_map(|block| &block.operations) {
                let text = format!("{:?}", operation.kind);
                assert!(
                    !text.contains(&format!("callee: {theorem:?}")),
                    "{:?} calls the theorem: {text}",
                    name(machine.id)
                );
            }
        }
        for application in &module.proofs.theorem_applications {
            if name(application.machine) == Some("bounded") {
                assert_eq!(
                    application.source,
                    terminal_psi::TheoremSource::Named(theorem)
                );
                applications += 1;
            }
        }
    }
    assert_eq!(
        applications, 2,
        "the closed copy of `bounded` and its check form"
    );
}

#[test]
fn a_running_machine_builds_evidence_and_uses_the_theorem() {
    let verdicts = judged(&proofs(RUNNING));
    for verdict in &verdicts {
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_)),
            "every part must be accepted: {verdict:?}"
        );
    }
    // `room` builds `Nil` at (0, 0) and `Cons` at (1, 7). Each thing the
    // data requires of those two values is a law of its own: two for `Nil`,
    // three for `Cons`.
    assert_eq!(closures(&verdicts, "room").len(), 5);
    assert_eq!(closures(&verdicts, "vector_bound").len(), 1);
}

#[test]
fn evidence_of_a_list_the_data_does_not_allow_is_refused() {
    let source = proofs(TOO_LARGE);
    assert_eq!(
        source,
        proofs(RUNNING).replace(
            ONE,
            "Vector::Cons { previous: 0, previous_total: 0, head: 11, tail: nil }"
        )
    );
    let verdicts = judged(&source);
    let unproved: Vec<_> = verdicts
        .iter()
        .filter_map(|verdict| match verdict {
            RouteVerdict::UnprovedLaws(laws) => Some(laws),
            _ => None,
        })
        .flatten()
        .collect();
    // Eleven is more than ten, and the list does not sum to seven.
    assert_eq!(unproved.len(), 2, "{unproved:?}");
    // That is the only refusal. The theorem is still proved, and `bounded`,
    // which cites it, and the theorem's own machine are accepted.
    for verdict in &verdicts {
        assert!(
            matches!(
                verdict,
                RouteVerdict::Accepted(_) | RouteVerdict::UnprovedLaws(_)
            ),
            "only the literal's laws may be refused: {verdict:?}"
        );
    }
    for law in unproved {
        assert_eq!(law.machine, "room");
        assert_eq!(law.cause, UnprovedCause::NoDerivation);
        assert_eq!(
            law.statement,
            "cannot prove what `Vector::Cons` requires of the value built here in `room`"
        );
    }
}

#[test]
fn evidence_is_passed_only_at_the_index_it_has() {
    // `one` is a list of one element summing to seven. Passing it as a
    // list summing to twenty is refused where the call is read.
    let source = proofs(RUNNING).replace("bounded::<1, 7>(one)", "bounded::<1, 20>(one)");
    assert_ne!(source, proofs(RUNNING));
    let verdicts = judged(&source);
    let refused = refused(&verdicts);
    assert!(
        refused
            .iter()
            .any(|detail| detail.contains("evidence passed at another index than the formal takes")),
        "{verdicts:?}"
    );
}

#[test]
fn a_child_of_a_literal_sits_at_the_index_the_case_declares() {
    // A list of two whose tail is the empty list: the case says the tail of
    // a list of two has one element.
    let source = proofs(RUNNING).replace(
        "    bounded::<1, 7>(one)\n",
        "    let two [erased]: Vector<2, 14> = Vector::Cons { previous: 1, previous_total: 7, \
         head: 7, tail: nil };\n    bounded::<1, 7>(one)\n",
    );
    assert_ne!(source, proofs(RUNNING));
    let verdicts = judged(&source);
    let refused = refused(&verdicts);
    assert!(
        refused.iter().any(|detail| detail
            .contains("child of a literal at another index than the case declares for it")),
        "{verdicts:?}"
    );
}

#[test]
fn without_the_citation_the_subtraction_is_not_justified() {
    // `bounded` no longer cites the theorem, so nothing bounds `Total` and
    // `80u64 - Total` may go below zero.
    let source = proofs(RUNNING).replace(
        "    vector_bound::<Length, Total>(evidence);\n    80u64",
        "    80u64",
    );
    assert_ne!(source, proofs(RUNNING));
    let verdicts = judged(&source);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            RouteVerdict::Incomplete(_) | RouteVerdict::Rejected { .. }
        )),
        "{verdicts:?}"
    );
}

#[test]
fn a_caller_owes_nothing_for_a_theorem_its_callee_cites() {
    // `relay` passes its own evidence on to `bounded`, which cites the
    // theorem. `bounded` imports the theorem's guarantee at the citation,
    // and its `requires` is the one its author wrote, so `relay` owes
    // `Length <= 8` and nothing about `Total`, whether `relay` cites the
    // theorem itself or not.
    let relay = |citation: &str| {
        format!(
            "{}\nmachine relay<Length: u64, Total: u64>(evidence [erased]: Vector<Length, Total>) -> u64\n\
             requires Length <= 8\n{{\n{citation}    bounded::<Length, Total>(evidence)\n}}\n",
            proofs(RUNNING).replace("    bounded::<1, 7>(one)\n", "    relay::<1, 7>(one)\n")
        )
    };
    for citation in ["    vector_bound::<Length, Total>(evidence);\n", ""] {
        let source = relay(citation);
        assert!(source.contains("relay::<1, 7>(one)"));
        let verdicts = judged(&source);
        for verdict in &verdicts {
            assert!(
                matches!(verdict, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_)),
                "every part must be accepted: {verdict:?}"
            );
        }
    }
}

#[test]
fn the_guarantee_holds_from_the_citation_on() {
    // The subtraction now comes before the citation. The theorem's
    // guarantee is imported at the citation, not assumed at entry, so
    // nothing bounds `Total` where `80u64 - Total` is computed.
    let source = proofs(RUNNING).replace(
        "    vector_bound::<Length, Total>(evidence);\n    80u64 - Total\n",
        "    let left: u64 = 80u64 - Total;\n    vector_bound::<Length, Total>(evidence);\n    left\n",
    );
    assert_ne!(source, proofs(RUNNING));
    let verdicts = judged(&source);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            RouteVerdict::Incomplete(_) | RouteVerdict::Rejected { .. }
        )),
        "{verdicts:?}"
    );
}

#[test]
fn a_running_machine_imports_only_a_proved_theorem() {
    // With the bound `9 * Length` the theorem is false for a list of tens,
    // so the signature refuses it. `bounded` still needs only
    // `Total <= 80`, which the false bound would give, but the theorem's
    // guarantee is the signature's proof and there is none, so the machine
    // that states it is not accepted either.
    let source = proofs(RUNNING).replace(
        "ensures embed(Total) <= 10 * embed(Length)",
        "ensures embed(Total) <= 9 * embed(Length)",
    );
    assert_ne!(source, proofs(RUNNING));
    let verdicts = judged(&source);
    assert_eq!(unproved(&verdicts).machine, "vector_bound");
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            RouteVerdict::Incomplete(_) | RouteVerdict::Rejected { .. }
        )),
        "{verdicts:?}"
    );
}

/// The running fixture with a type beside the indices: each longer list
/// also holds a marker of the type the list is at.
fn with_marker(source: &str) -> String {
    let replaced = [
        (
            "data Vector<Length: u64, Total: u64>",
            "data Vector<T [copy], Length: u64, Total: u64>",
        ),
        (
            "head: u64,\n              tail [erased]: Vector<previous, previous_total>);",
            "head: u64, marker: T,\n              tail [erased]: Vector<T, previous, previous_total>);",
        ),
        (
            "machine vector_bound<Length: u64, Total: u64>(evidence [erased]: Vector<Length, Total>)",
            "machine vector_bound<T [copy], Length: u64, Total: u64>(evidence [erased]: Vector<T, Length, Total>)",
        ),
        (
            "tail [erased]: Vector<previous, previous_total>)\n    requires",
            "tail [erased]: Vector<T, previous, previous_total>)\n    requires",
        ),
        (
            "vector_bound::<previous, previous_total>(tail);",
            "vector_bound::<T, previous, previous_total>(tail);",
        ),
        (
            "machine bounded<Length: u64, Total: u64>(evidence [erased]: Vector<Length, Total>) -> u64",
            "machine bounded<T [copy], Length: u64, Total: u64>(evidence [erased]: Vector<T, Length, Total>) -> u64",
        ),
        (
            "vector_bound::<Length, Total>(evidence);",
            "vector_bound::<T, Length, Total>(evidence);",
        ),
        (
            "let nil [erased]: Vector<0, 0>",
            "let nil [erased]: Vector<bool, 0, 0>",
        ),
        (
            "let one [erased]: Vector<1, 7> = Vector::Cons { previous: 0, previous_total: 0, head: 7, tail: nil };",
            "let one [erased]: Vector<bool, 1, 7> = Vector::Cons { previous: 0, previous_total: 0, head: 7, marker: true, tail: nil };",
        ),
        ("bounded::<1, 7>(one)", "bounded::<bool, 1, 7>(one)"),
    ];
    let mut source = source.to_owned();
    for (old, new) in replaced {
        assert_eq!(source.matches(old).count(), 1, "{old}");
        source = source.replace(old, new);
    }
    source
}

#[test]
fn a_type_beside_the_indices_changes_nothing_that_is_proved() {
    // The theorem says nothing of `T` and no clause of the data can, so it
    // is the same theorem and `room` owes the same five requirements.
    let verdicts = judged(&with_marker(&proofs(RUNNING)));
    for verdict in &verdicts {
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_)),
            "every part must be accepted: {verdict:?}"
        );
    }
    assert_eq!(closures(&verdicts, "room").len(), 5);
    assert_eq!(
        closures(&verdicts, "vector_bound"),
        closures(&judged(&proofs(RUNNING)), "vector_bound")
    );
}

#[test]
fn a_list_with_a_marker_still_owes_what_its_case_requires() {
    let source =
        with_marker(&proofs(RUNNING)).replace("head: 7, marker: true", "head: 11, marker: true");
    let verdicts = judged(&source);
    let unproved: Vec<_> = verdicts
        .iter()
        .filter_map(|verdict| match verdict {
            RouteVerdict::UnprovedLaws(laws) => Some(laws),
            _ => None,
        })
        .flatten()
        .collect();
    assert_eq!(unproved.len(), 2, "{verdicts:?}");
}

const RETAIN: &str = "let retain<Length: u64, Total: u64>(value: Vector<Length, Total>): \
                      Vector<Length, Total> = value;\n";

#[test]
fn a_definition_hands_evidence_on_at_the_index_it_has() {
    // `retain` returns the evidence it takes, so `kept` is evidence of the
    // same list. Naming it at another total is refused.
    let handed = |at: &str| {
        format!("{RETAIN}{}", proofs(RUNNING)).replace(
            "    bounded::<1, 7>(one)\n",
            &format!(
                "    let kept [erased]: Vector<{at}> = retain::<{at}>(one);\n    \
                 bounded::<{at}>(kept)\n"
            ),
        )
    };
    let verdicts = judged(&handed("1, 7"));
    for verdict in &verdicts {
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_)),
            "every part must be accepted: {verdict:?}"
        );
    }
    let verdicts = judged(&handed("1, 20"));
    assert!(
        refused(&verdicts)
            .iter()
            .any(|detail| detail
                .contains("evidence handed on at another index than the local declares")),
        "{verdicts:?}"
    );
}

#[test]
fn the_rank_must_get_smaller_at_a_cited_child() {
    // Ranked on `Total`, the theorem would have to show the tail's total is
    // smaller. An element may be zero, so it is not.
    let source = proofs(BOUND).replace("terminates by Length", "terminates by Total");
    assert_ne!(source, proofs(BOUND));
    let verdicts = judged(&source);
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "vector_bound");
    assert_eq!(law.cause, UnprovedCause::NoDerivation);
    assert_eq!(
        law.detail,
        "the index the theorem is ranked on is not shown to be smaller at a child this case \
         cites the theorem at"
    );
}

#[test]
fn a_theorem_may_rank_on_its_evidence() {
    // The twin of the test above: ranked on the evidence rather than on
    // `Total`, the theorem owes no arithmetic at its citations. Each one is
    // at the tail, a part of the list, and the theorem is proved.
    for source in [proofs(BOUND), proofs(RUNNING)] {
        let ranked = source.replace("terminates by Length", "terminates by evidence");
        assert_ne!(ranked, source);
        signature(&judged(&ranked));
    }
}

#[test]
fn a_theorem_ranked_on_its_evidence_is_cited_only_at_a_part_of_it() {
    // Citing the theorem at the whole evidence would use the theorem to
    // prove itself. Ranked on the evidence, the step must cite a child.
    let source = proofs(BOUND)
        .replace("terminates by Length", "terminates by evidence")
        .replace(
            CITATION,
            "        vector_bound::<Length, Total>(evidence);\n",
        );
    assert!(!source.contains(CITATION));
    let verdicts = judged(&source);
    assert!(
        refused(&verdicts)
            .iter()
            .any(|detail| detail.contains("step of a theorem that cites it at other than a child")),
        "{verdicts:?}"
    );
}

#[test]
fn a_theorem_that_cites_itself_states_its_rank() {
    let source = proofs(BOUND).replace("terminates by Length\n", "");
    assert_ne!(source, proofs(BOUND));
    let verdicts = judged(&source);
    assert!(
        refused(&verdicts)
            .iter()
            .any(|detail| detail
                .contains("theorem over indexed data that cites itself without a rank")),
        "{verdicts:?}"
    );
}

const IN_A_FIELD: &str =
    include_str!("../../../tests/fixtures/indexed_family/pass/evidence_in_a_field/main.omg");
const IN_A_FIELD_UNBOUNDED: &str = include_str!(
    "../../../tests/fixtures/indexed_family/fail/evidence_in_a_field_unbounded/main.omg"
);

/// Evidence held in an erased field of other data is evidence like an
/// erased formal: `remaining` cites the bound at `measured.evidence`, at the
/// index `Measured<Length, Total>` gives the field, and that bound proves
/// `80 - measured.total` fits. `main` builds the record with evidence at
/// the index its type gives the field.
#[test]
fn evidence_in_a_field_is_cited_at_the_index_its_record_gives_it() {
    let verdicts = judged(IN_A_FIELD);
    for verdict in &verdicts {
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_)),
            "every part must be accepted: {verdict:?}"
        );
    }
    assert_eq!(closures(&verdicts, "vector_bound").len(), 1);
}

/// The twin admits a length of nine, one input apart, where the bound lets
/// the total reach ninety.
#[test]
fn evidence_in_a_field_proves_no_more_than_its_bound() {
    let body = |source: &str| source.lines().skip(4).collect::<Vec<_>>().join("\n");
    assert_eq!(
        body(IN_A_FIELD_UNBOUNDED),
        body(IN_A_FIELD).replace(
            "requires Length <= 8 && measured.total",
            "requires Length <= 9 && measured.total"
        )
    );
    let verdicts = judged(IN_A_FIELD_UNBOUNDED);
    assert!(
        verdicts.iter().any(|verdict| matches!(verdict,
        RouteVerdict::Rejected { unproved, .. } if unproved.iter().any(|failure| {
            failure.statement.starts_with(
                "exact arithmetic in machine `remaining` state `entry` return value may \
                 overflow `u64`",
            )
        }))),
        "{verdicts:?}"
    );
}

/// Evidence in a field is evidence wherever it is used: cited at another
/// index, or handed to an erased local that takes no evidence, it is
/// refused. (A literal that builds the record at another index than its
/// evidence has is already a type mismatch.)
#[test]
fn evidence_in_a_field_is_refused_where_it_is_not_evidence_of_that_index() {
    let refused_with = |from: &str, to: &str, detail: &str| {
        assert_eq!(IN_A_FIELD.matches(from).count(), 1, "{from}");
        let verdicts = judged(&IN_A_FIELD.replace(from, to));
        assert!(
            refused(&verdicts)
                .iter()
                .any(|refused| refused.contains(detail)),
            "{verdicts:?}"
        );
    };
    let citation = "    vector_bound::<Length, Total>(measured.evidence);\n";
    refused_with(
        citation,
        "    vector_bound::<Total, Length>(measured.evidence);\n",
        "evidence passed at another index than the formal takes",
    );
    refused_with(
        citation,
        "    vector_bound::<Length, Total>(measured.evidence);\n    \
         let flag [erased]: bool = measured.evidence;\n",
        "evidence held in a local that takes none",
    );
}

/// Computed indices (`Length + (1 + 1)` vs `Length + 2`, and `Next` vs
/// `Length + 1` under `requires Next == Length + 1`) are proved equal in the
/// kernel by `LawProof::Integers`; an unequal computed index (`Length + 3`) is
/// refused as an unproved law.
#[test]
fn computed_index_equality_is_proved_by_integers_and_mismatch_is_refused() {
    let base = proofs(BOUND);
    let program = |formal_index: &str| {
        format!(
            "{base}\n\
             machine consume<Length: u64, Total: u64>(items [erased]: Vector<{formal_index}, Total>) -> u64 {{\n\
                 0u64\n\
             }}\n\
             machine pass<Length: u64, Total: u64>(items [erased]: Vector<Length + (1 + 1), Total>) -> u64 {{\n\
                 consume::<Length, Total>(items)\n\
             }}\n"
        )
    };
    let positive = judged(&program("Length + 2"));
    for verdict in &positive {
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_)),
            "positive computed index equality must be proved: {verdict:?}"
        );
    }
    let from_premise = judged(&format!(
        "{base}\n\
         machine consume<Length: u64, Total: u64>(items [erased]: Vector<Length + 1, Total>) -> u64 {{\n\
             0u64\n\
         }}\n\
         machine pass<Length: u64, Next: u64, Total: u64>(items [erased]: Vector<Next, Total>) -> u64\n\
         requires embed(Next) == embed(Length) + 1\n\
         {{\n\
             consume::<Length, Total>(items)\n\
         }}\n"
    ));
    for verdict in &from_premise {
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_)),
            "computed index equality from premise must be proved: {verdict:?}"
        );
    }
    let negative = judged(&program("Length + 3"));
    let failed = unproved(&negative);
    assert!(
        failed
            .statement
            .contains("indices of indexed data must be equal"),
        "expected unproved index equality law, got: {failed:?}"
    );
}
