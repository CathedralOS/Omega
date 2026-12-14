//! Term forms a clause writes, read by stage 05's one clause reader
//! (`read/clause_terms.rs`), so a form served in one position is served in
//! every other.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

/// `!b` was read only as a whole clause, so `requires a == !b` was refused
/// as a term with no carrier value. It is the Boolean negation of `b` as an
/// operand too: a caller that knows `a == !b` meets the requirement, and one
/// that knows only `a == b` does not.
#[test]
fn a_negated_boolean_is_an_operand_of_a_comparison() {
    const NEGATED: &str =
        include_str!("../../../../tests/fixtures/clause_terms/pass/negated_operand/build.omg");
    const UNRELATED: &str = include_str!(
        "../../../../tests/fixtures/clause_terms/fail/negated_operand_unrelated/build.omg"
    );
    match judge_build(NEGATED) {
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
        }
        other => panic!("`a == !b` must meet the same requirement: {other:?}"),
    }
    let unproved = match judge_build(UNRELATED) {
        Ok(RouteVerdict::Incomplete(unproved)) | Ok(RouteVerdict::Rejected { unproved, .. }) => {
            unproved
        }
        other => panic!("`a == b` must leave `a == !b` unproved: {other:?}"),
    };
    assert_eq!(unproved.len(), 1, "{unproved:?}");
    assert!(
        matches!(unproved[0].kind, ObligationKind::CallRequirement { .. }),
        "{unproved:?}",
    );
}

/// `a < b` was read only as a whole clause, so `requires flag == (a < b)`
/// was refused. A comparison is the Boolean value it computes as an operand
/// too: a caller that knows `flag == (a < b)` meets the requirement, and one
/// that knows only `flag == (a <= b)` does not.
#[test]
fn a_comparison_is_an_operand_of_a_boolean_equality() {
    const SAME: &str =
        include_str!("../../../../tests/fixtures/clause_terms/pass/comparison_operand/build.omg");
    const WEAKER: &str = include_str!(
        "../../../../tests/fixtures/clause_terms/fail/comparison_operand_weaker/build.omg"
    );
    match judge_build(SAME) {
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
        }
        other => panic!("`flag == (a < b)` must meet the same requirement: {other:?}"),
    }
    let unproved = match judge_build(WEAKER) {
        Ok(RouteVerdict::Incomplete(unproved)) | Ok(RouteVerdict::Rejected { unproved, .. }) => {
            unproved
        }
        other => panic!("`flag == (a <= b)` must leave `flag == (a < b)` unproved: {other:?}"),
    };
    assert_eq!(unproved.len(), 1, "{unproved:?}");
    assert!(
        matches!(unproved[0].kind, ObligationKind::CallRequirement { .. }),
        "{unproved:?}",
    );
}

const STATED: &str =
    include_str!("../../../../tests/fixtures/clause_terms/pass/stated_case/build.omg");
const NOT_RETURNED: &str =
    include_str!("../../../../tests/fixtures/clause_terms/fail/stated_case_not_returned/build.omg");

/// What is left unproved, as each obligation's kind and reason.
fn unproved(source: &str) -> Vec<(ObligationKind, String)> {
    match judge_build(source) {
        Ok(RouteVerdict::Incomplete(unproved)) | Ok(RouteVerdict::Rejected { unproved, .. }) => {
            unproved
                .into_iter()
                .map(|obligation| (obligation.kind, obligation.detail))
                .collect()
        }
        other => panic!("the program must leave an obligation unproved: {other:?}"),
    }
}

fn accepted(source: &str) {
    match judge_build(source) {
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
        }
        other => panic!("the program must be accepted: {other:?}"),
    }
}

/// One edit of the passing program.
fn stated(old: &str, new: &str) -> String {
    assert_eq!(STATED.matches(old).count(), 1, "{old}");
    STATED.replace(old, new)
}

/// `x in S::C` was read only in a data or domain predicate. In a machine
/// clause it states the case a formal holds at entry or the result holds at
/// return: the callee proves a guaranteed case where it returns, the caller
/// may rest on it, and a required case is owed at the call.
#[test]
fn a_machine_clause_states_the_case_of_a_formal_or_its_result() {
    accepted(STATED);
    assert_eq!(
        NOT_RETURNED,
        STATED
            .replace(
                "{ Outcome::Good }\nmachine take",
                "{ Outcome::Bad }\nmachine take"
            )
            .replacen(
                STATED.split("data Outcome").next().unwrap(),
                NOT_RETURNED.split("data Outcome").next().unwrap(),
                1
            ),
        "the twin differs in the returned case and its comment"
    );
    let left = unproved(NOT_RETURNED);
    assert!(
        matches!(left.as_slice(), [(ObligationKind::NormalGuarantee { .. }, detail)]
            if detail == "the goal is false"),
        "{left:?}"
    );
}

#[test]
fn a_required_case_is_owed_at_the_call() {
    // Nothing says which case a public `pick` returns once it guarantees none
    // (private helpers summarize their returned case locally).
    let left = unproved(
        &stated(" ensures result in Outcome::Good", "")
            .replace("data Outcome", "public data Outcome")
            .replace("machine pick()", "public machine pick()"),
    );
    assert!(
        matches!(left.as_slice(), [(ObligationKind::CallRequirement { .. }, detail)]
            if detail == UNPROVED_BOOLEAN),
        "{left:?}"
    );
    // A guaranteed `Bad` makes the result's `Bad` name true, which does not
    // make its `Good` name true.
    let source = stated(
        "ensures result in Outcome::Good { Outcome::Good }",
        "ensures result in Outcome::Bad { Outcome::Bad }",
    );
    let left = unproved(&source);
    assert!(
        matches!(left.as_slice(), [(ObligationKind::CallRequirement { .. }, detail)]
            if detail == UNPROVED_BOOLEAN
                || detail == "the established Boolean value is the opposite of the required value"),
        "{left:?}"
    );
}

#[test]
fn a_required_case_holds_at_entry_until_the_value_is_replaced() {
    // `relay` requires `Good` and passes its formal on.
    let relay = |requirement: &str, body: &str| {
        stated(
            "machine build_entry() { let picked: Outcome = pick(); take(picked); }",
            &format!(
                "machine relay(outcome: Outcome){requirement} {{ {body} }}\n\
                 machine build_entry() {{ let picked: Outcome = pick(); relay(picked); }}"
            ),
        )
    };
    accepted(&relay(
        " requires outcome in Outcome::Good",
        "take(outcome);",
    ));
    // Without its own requirement `relay` knows nothing of its formal.
    let left = unproved(&relay("", "take(outcome);"));
    assert!(
        matches!(left.as_slice(), [(ObligationKind::CallRequirement { .. }, detail)]
            if detail == UNPROVED_BOOLEAN),
        "{left:?}"
    );
    // The entry case is of the entry value: a value stored over it has the
    // case that was stored.
    let left = unproved(&relay(
        " requires outcome in Outcome::Good",
        "mutable held: Outcome = outcome; held = Outcome::Bad; take(held);",
    ));
    assert!(
        matches!(left.as_slice(), [(ObligationKind::CallRequirement { .. }, detail)]
            if detail == "the goal is false"),
        "{left:?}"
    );
}

const ALTERNATIVE: &str =
    include_str!("../../../../tests/fixtures/clause_terms/pass/case_alternative/build.omg");
const ALTERNATIVE_BAD: &str =
    include_str!("../../../../tests/fixtures/clause_terms/fail/case_alternative_bad/build.omg");

/// What the prover says of a Boolean equality, such as a named case test,
/// that no hypothesis states.
const UNPROVED_BOOLEAN: &str =
    "integer order antisymmetry requires a single non-address integer type";

/// One edit of the alternative program.
fn alternative(old: &str, new: &str) -> String {
    assert_eq!(ALTERNATIVE.matches(old).count(), 1, "{old}");
    ALTERNATIVE.replace(old, new)
}

/// The only obligation left unproved is one requirement at a call, shown
/// false or simply not proved.
fn one_call_requirement(source: &str) -> String {
    let left = unproved(source);
    match left.as_slice() {
        [(ObligationKind::CallRequirement { .. }, detail)] => detail.clone(),
        _ => panic!("one call requirement must be left: {left:?}"),
    }
}

/// `(outcome in Outcome::Good) || flag` was refused at entry, because the
/// checker could only decide a case test, and nothing decides this one
/// there. The test is now a proposition over the Boolean that names the
/// formal's entry case, so `relay` assumes the disjunction and proves
/// `take`'s requirement with `!flag`, and its caller meets the disjunction
/// with a `Good` argument but not with a `Bad` one.
#[test]
fn a_case_test_beside_an_alternative_is_a_proposition_over_the_entry_case() {
    accepted(ALTERNATIVE);
    assert_eq!(
        ALTERNATIVE_BAD.split("data Outcome").nth(1),
        alternative("relay(Outcome::Good, false)", "relay(Outcome::Bad, false)")
            .split("data Outcome")
            .nth(1),
        "the twin differs in the argument's case"
    );
    assert_eq!(
        one_call_requirement(ALTERNATIVE_BAD),
        "the established Boolean value is the opposite of the required value"
    );
    // Without `!flag` the disjunction alone does not give `take` its case.
    assert_eq!(
        one_call_requirement(&alternative(" requires !flag", "")),
        UNPROVED_BOOLEAN
    );
}

/// The entry name is of the value the formal held at entry: a value stored
/// over a copy has the case that was stored.
#[test]
fn an_entry_case_name_is_not_the_case_of_later_storage() {
    let source = alternative(
        "{ take(outcome); }",
        "{ mutable held: Outcome = outcome; held = Outcome::Bad; take(held); }",
    );
    assert_eq!(one_call_requirement(&source), "the goal is false");
}

/// A test of the case decides it by structure on each branch, so a branch
/// may rest on its case whatever the entry clause says.
#[test]
fn a_branch_on_a_named_entry_case_decides_it() {
    accepted(&alternative(
        " requires !flag { take(outcome); }",
        " { transition (outcome in Outcome::Good) { true -> take(outcome), false -> skip() } }\n\
         machine skip() { }",
    ));
}

/// A callee's guarantee `(result in Outcome::Good) || flag` is assumed over
/// the Boolean that names the case its result holds after the call.
#[test]
fn a_returned_case_beside_an_alternative_is_assumed_after_the_call() {
    let pick = |flag: &str| {
        alternative(
            "machine build_entry() { relay(Outcome::Good, false); }",
            &format!(
                "public machine pick(flag: bool) -> Outcome ensures (result in Outcome::Good) || flag {{ Outcome::Good }}\n\
                 machine build_entry() {{ let picked: Outcome = pick({flag}); take(picked); }}"
            ),
        )
        .replace("data Outcome", "public data Outcome")
    };
    accepted(&pick("false"));
    assert_eq!(one_call_requirement(&pick("true")), UNPROVED_BOOLEAN);
}

const OPERAND: &str =
    include_str!("../../../../tests/fixtures/clause_terms/pass/case_operand/build.omg");
const OPERAND_BAD: &str =
    include_str!("../../../../tests/fixtures/clause_terms/fail/case_operand_bad/build.omg");

/// `flag == (outcome in Outcome::Good)` was refused while the signature was
/// read, because the reader took the case test for a scalar operand and its
/// subject for a record named whole. As an operand of `==` the test is the
/// proposition it states, and the clause is that both sides hold together:
/// `relay` proves `take`'s requirement from it and `flag`, and its caller
/// meets it with a `Good` argument but not with a `Bad` one.
#[test]
fn a_case_test_is_a_boolean_operand_of_an_equality() {
    accepted(OPERAND);
    assert_eq!(
        OPERAND_BAD.split("data Outcome").nth(1),
        OPERAND
            .replace("relay(Outcome::Good, true)", "relay(Outcome::Bad, true)")
            .split("data Outcome")
            .nth(1),
        "the twin differs in the argument's case"
    );
    assert_eq!(one_call_requirement(OPERAND_BAD), "the goal is false");
    // `!=` states the opposite: a false `flag` then says the case holds.
    let unequal = OPERAND
        .replace("flag == (outcome", "flag != (outcome")
        .replace("requires flag {", "requires !flag {")
        .replace("relay(Outcome::Good, true)", "relay(Outcome::Good, false)");
    accepted(&unequal);
    assert_eq!(
        one_call_requirement(
            &unequal.replace("relay(Outcome::Good, false)", "relay(Outcome::Bad, false)")
        ),
        UNPROVED_BOOLEAN
    );
}

/// A case test has no carrier value, so it is refused by name where a
/// clause needs one, such as an operand of arithmetic.
#[test]
fn a_case_test_is_no_scalar_value() {
    let source = OPERAND.replace(
        "requires flag == (outcome in Outcome::Good)",
        "requires (outcome in Outcome::Good) < flag",
    );
    match judge_build(&source) {
        Ok(RouteVerdict::Rejected { violations, .. }) => assert!(
            violations.iter().any(|violation| violation
                .statement
                .contains("case test is a proposition and cannot be used as a scalar value")),
            "{violations:?}"
        ),
        other => panic!("the clause must be refused by name: {other:?}"),
    }
}

/// A membership test computes the Boolean that names the case, so a branch
/// on it decides the name on each edge: on the false edge of
/// `outcome in Outcome::Good`, `(outcome in Outcome::Good) || flag` leaves
/// `flag`, and `need` may be called. `(outcome in Outcome::Bad) || flag`
/// leaves nothing on that edge to give `need` its `flag`.
#[test]
fn a_membership_test_decides_the_named_case_on_each_edge() {
    let branch = |case: &str| {
        alternative(
            " requires (outcome in Outcome::Good) || flag requires !flag { take(outcome); }",
            &format!(
                " requires (outcome in Outcome::{case}) || flag \
                 {{ transition (outcome in Outcome::Good) \
                 {{ true -> take(outcome), false -> need(flag) }} }}\n\
                 machine need(flag: bool) requires flag {{ }}"
            ),
        )
        .replace("relay(Outcome::Good, false)", "relay(Outcome::Bad, true)")
    };
    accepted(&branch("Good"));
    assert_eq!(one_call_requirement(&branch("Bad")), UNPROVED_BOOLEAN);
}

/// A sum holds exactly one of its cases, so a clause that rules one case
/// out of a two-case sum states the other: `!(outcome in Outcome::Bad)`
/// gives `take` its `Good`, at entry and after a call. A `Bad` argument does
/// not meet that clause, and a result guaranteed not `Good` is not `Good`.
#[test]
fn a_named_case_rules_out_the_other_cases() {
    let entry = alternative(
        "requires (outcome in Outcome::Good) || flag requires !flag",
        "requires !(outcome in Outcome::Bad)",
    );
    accepted(&entry);
    assert_eq!(
        one_call_requirement(
            &entry.replace("relay(Outcome::Good, false)", "relay(Outcome::Bad, false)")
        ),
        "the goal is false"
    );
    let returned = |case: &str| {
        alternative(
            "machine build_entry() { relay(Outcome::Good, false); }",
            &format!(
                "public machine pick() -> Outcome ensures !(result in Outcome::{case}) {{ Outcome::Good }}\n\
                 machine build_entry() {{ let picked: Outcome = pick(); take(picked); }}"
            ),
        )
        .replace("data Outcome", "public data Outcome")
    };
    accepted(&returned("Bad"));
    let left = unproved(&returned("Good"));
    assert!(
        matches!(
            left.as_slice(),
            [
                (ObligationKind::NormalGuarantee { .. }, _),
                (ObligationKind::CallRequirement { .. }, _)
            ] | [
                (ObligationKind::CallRequirement { .. }, _),
                (ObligationKind::NormalGuarantee { .. }, _)
            ]
        ),
        "{left:?}"
    );
}

/// A guarantee may project a payload under the test of its case, as
/// `core/representation.omg` writes `(result in Result::Err) || ..`. The
/// caller assumes it over the result's case names, and the dispatch arm
/// that selects the payload's case decides the name, so the payload's
/// guaranteed bound is known there. A weaker guaranteed bound is not.
#[test]
fn a_guarded_payload_guarantee_is_known_in_the_arm_that_selects_its_case() {
    let program = |relation: &str| {
        format!(
            "data Reading {{ case Missing; case Present(count: u32); }}\n\
             machine sense(flag: bool) -> Reading ensures (result in Reading::Missing) || result.count {relation} 0 {{\n\
             transition flag {{ true -> Reading::Present {{ count: 1 }}, false -> Reading::Missing }} }}\n\
             machine positive(count: u32) requires count > 0 {{ }}\n\
             machine skip() {{ }}\n\
             machine build_entry() {{ let reading: Reading = sense(true);\n\
             transition reading {{ Reading::Present {{ count }} -> positive(count), Reading::Missing -> skip() }} }}\n"
        )
    };
    accepted(&program(">"));
    let detail = one_call_requirement(&program(">="));
    assert!(
        detail.starts_with("does not follow from the premises in scope")
            || detail == "the bounds do not decide the comparison",
        "{detail}"
    );
}

#[test]
fn both_truth_values_of_an_integer_comparison_can_establish_an_equivalence() {
    let template = include_str!(
        "../../../../tests/fixtures/clause_terms/pass/integer_order_equivalence/build.omg"
    );
    let strict = "(x < y) == (x <= y && x != y)";
    for (equivalence, wrong) in [
        (strict, "(x < y) == (x <= y && x == y)"),
        (
            "(x <= y) == (x < y || x == y)",
            "(x < y) == (x < y || x == y)",
        ),
        (
            "(x == y) == (x <= y && y <= x)",
            "(x == y) == (x <= y && x <= y)",
        ),
    ] {
        accepted(&template.replace(strict, equivalence));
        assert!(!unproved(&template.replace(strict, wrong)).is_empty());
    }
}

#[test]
fn closed_false_orders_are_distinguished_from_open_inputs() {
    for (condition, valid) in [
        ("value >= 0", "1"),
        ("value > -1", "1"),
        ("value <= -2", "-3"),
        ("value < -1", "-3"),
        ("value >= 0 && value <= 100", "1"),
        ("value >= -2 && value <= -2", "-2"),
    ] {
        let program = format!(
            "machine need(value: i32) requires {condition} {{}}
             machine build_entry() {{ need(-1); }}"
        );
        assert_eq!(
            one_call_requirement(&program),
            "the instantiated fact is structurally false",
            "{condition}"
        );
        accepted(&program.replace("need(-1)", &format!("need({valid})")));
    }
    assert_eq!(
        one_call_requirement(
            "machine need(value: i32) requires value >= 0 {}
             public machine relay(value: i32) { need(value); }
             machine build_entry() { relay(1); }"
        ),
        "does not follow from the premises in scope (counterexample: value = -1)"
    );
}

#[test]
fn a_closed_false_data_requirement_is_reported_as_false() {
    let program = "data Quota requires count >= 0 { count: i32; }
                   machine build_entry() { let quota: Quota = Quota { count: -1 }; }";
    let failures = unproved(program);
    assert!(!failures.is_empty());
    assert!(
        failures
            .iter()
            .all(|(_, detail)| detail == "the instantiated fact is structurally false"),
        "{failures:?}"
    );
    accepted(&program.replace("count: -1", "count: 1"));
}

#[test]
fn clause_calls_unfold_locals_guarded_transitions_and_scalar_patterns() {
    // 1. Multi-arm guarded predicate helper (`in_band`) and guarded division (`safe_ratio`).
    let guarded_predicates = |call_arg: u64, bound: u64| {
        format!(
            r#"
machine in_band(x: u64) -> bool {{
    transition {{
        x < 10 -> false,
        x <= 20 -> true,
        _ -> false
    }}
}}
machine safe_ratio(d: u64) -> bool {{
    transition {{
        d == 0 -> false,
        10 / d >= 2 -> true,
        _ -> false
    }}
}}
machine check_band(x: u64) -> u64 requires in_band(x) ensures result <= {bound} {{ x }}
machine check_ratio(d: u64) requires safe_ratio(d) {{ }}
machine build_entry() {{
    let _v: u64 = check_band({call_arg});
    check_ratio(5);
}}
"#
        )
    };
    accepted(&guarded_predicates(15, 20));
    assert!(
        !unproved(&guarded_predicates(25, 20)).is_empty(),
        "out-of-band argument must fail `in_band` requirement"
    );
    assert!(
        !unproved(&guarded_predicates(15, 19)).is_empty(),
        "stricter bound than `in_band` proves must fail"
    );
    assert!(
        !unproved(&guarded_predicates(15, 20).replace("check_ratio(5)", "check_ratio(0)"))
            .is_empty(),
        "zero denominator must fail `safe_ratio` requirement"
    );

    // 2. Straight-line predicate and value helpers with immutable scalar locals.
    let local_helpers = |claim: &str| {
        format!(
            r#"
machine fits_window(x: u64, w: u64) -> bool requires x <= 100 && w <= 100 {{
    let end: u64 = x + w;
    end <= 100
}}
machine doubled_plus_one(x: u64) -> u64 requires x <= 100 {{
    let d: u64 = x + x;
    d + 1
}}
machine use_helpers(x: u64, w: u64) -> u64
    requires x <= 50 && w <= 50 && fits_window(x, w)
    ensures {claim}
{{
    x + w
}}
machine build_entry() {{
    let _v: u64 = use_helpers(20, 30);
}}
"#
        )
    };
    accepted(&local_helpers(
        "result <= 100 && doubled_plus_one(x) <= 101",
    ));
    assert!(
        !unproved(&local_helpers(
            "result <= 100 && doubled_plus_one(x) <= 100"
        ))
        .is_empty(),
        "stricter bound on `doubled_plus_one(x)` must fail"
    );

    // 3. Closed scalar pattern dispatch (`weight`), closed guarded value dispatch with locals
    // (`clamp_band`), and open multi-arm guarded/pattern conformance dispatch (`Bands`).
    let value_dispatches = |closed_weight: u64, closed_clamp: u64, open_case: &str| {
        format!(
            r#"
data Band [copy] {{ case Low; case Mid; case High; }}
trait Classifier {{
    machine classify(x: u64) -> Band reaches none;
    machine label(tag: u64) -> Band reaches none;
}}
Bands satisfies Classifier {{
    machine classify(x: u64) -> Band reaches none {{
        let hi: u64 = 10;
        transition {{
            x == 0 -> Band::Low,
            x > hi -> Band::High,
            _ -> Band::Mid
        }}
    }}
    machine label(tag: u64) -> Band reaches none {{
        transition tag {{
            0 -> Band::Low,
            1 -> Band::Mid,
            _ -> Band::High
        }}
    }}
}}
machine weight(tag: u64) -> u64 {{
    transition tag {{
        0 -> 1,
        1 -> 4,
        _ -> 8
    }}
}}
machine clamp_band(x: u64) -> u64 {{
    let hi: u64 = 10;
    transition {{
        x > hi -> hi,
        _ -> x
    }}
}}
machine check_open(x: u64, tag: u64)
    requires x > 10 && tag == 1
    ensures Bands::classify(x) in Band::{open_case} && Bands::label(tag) in Band::Mid
{{ }}
machine check_closed()
    ensures weight(1) == {closed_weight} && clamp_band(15) == {closed_clamp} && clamp_band(7) == 7
{{ }}
machine build_entry() {{
    check_open(12, 1);
    check_closed();
}}
"#
        )
    };
    accepted(&value_dispatches(4, 10, "High"));
    assert!(
        !unproved(&value_dispatches(8, 10, "High")).is_empty(),
        "wrong closed `weight(1)` claim must fail"
    );
    assert!(
        !unproved(&value_dispatches(4, 15, "High")).is_empty(),
        "wrong closed `clamp_band(15)` claim must fail"
    );
    assert!(
        !unproved(&value_dispatches(4, 10, "Mid")).is_empty(),
        "wrong open `Bands::classify(x)` case claim must fail"
    );
}

#[test]
fn clause_calls_accept_qualified_storage_parameters_and_non_expression_preconditions() {
    let run_u32 = |source: &str| -> u128 {
        let accepted = match judge_build(source) {
            Ok(RouteVerdict::Accepted(accepted)) => accepted,
            other => panic!("expected acceptance, got {other:?}"),
        };
        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        match instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap()
        {
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(v),
                        ..
                    },
                ),
            ) => v,
            other => panic!("expected unsigned scalar completion, got {other:?}"),
        }
    };
    let expect_violation = |source: &str, needle: &str| match judge_build(source) {
        Ok(RouteVerdict::Rejected { violations, .. }) => {
            assert!(
                violations.iter().any(|v| v.statement.contains(needle)),
                "expected violation containing {needle:?}, got {violations:?}"
            );
        }
        other => panic!("expected Rejected violation containing {needle:?}, got {other:?}"),
    };

    // 1. Qualified record value parameter (`Pair in Ordered`), qualified
    // shared-borrowed record (`@Pair in Ordered`), and qualified shared-borrowed
    // scalar (`@u32 in Positive`), including redundant formal membership `requires`,
    // record domain-stripping cast (`p as -Ordered`), and nested calls that rely
    // on the qualified formal's domain predicate.
    let qualified_params = |claim: &str| {
        format!(
            r#"
domain u32::Positive requires self > 0u32;
data Pair [copy] {{ lo: u32; hi: u32; }}
domain Pair::Ordered requires self.lo < self.hi;

machine gap_of(p: Pair) -> u32
    requires p.lo < p.hi && p.hi <= 100u32
    ensures result <= 100u32
{{
    p.hi - p.lo
}}
machine ratio_by_value(p: Pair in Ordered) -> u32
    requires p in Ordered
    requires p.hi <= 100u32
    ensures result <= 100u32
{{
    gap_of(p as -Ordered)
}}
machine ratio_by_borrow(p: @Pair in Ordered) -> u32
    requires p in Ordered
    requires p.hi <= 50u32
    ensures result <= 99u32
{{
    p.hi + p.lo
}}
machine inv_borrowed_pos(x: @u32 in Positive) -> u32
    requires $x in Positive
    requires (($x) as -Positive) <= 50u32
    ensures result <= 49u32
{{
    (($x) as -Positive) - 1u32
}}
machine check_qualified(p: Pair in Ordered, x: @u32 in Positive) -> u32
    requires p.hi <= 50u32 && (($x) as -Positive) <= 50u32
    ensures {claim}
{{
    ratio_by_value(p) + ratio_by_borrow(@p) + inv_borrowed_pos(x)
}}
machine build_entry() -> u32 {{
    let p: Pair in Ordered = Pair {{ lo: 2u32, hi: 5u32 }} as +Ordered;
    let x: u32 in Positive = 4u32 as +Positive;
    check_qualified(p, @x)
}}
"#
        )
    };
    let positive_qualified = qualified_params(
        "ratio_by_value(p) <= 50u32 && ratio_by_borrow(@p) <= 99u32 && inv_borrowed_pos(x) <= 49u32",
    );
    assert_eq!(
        run_u32(&positive_qualified),
        13,
        "(5-2) + (5+2) + (4-1) must evaluate to 13 in Terminal Psi"
    );
    assert!(
        !unproved(&qualified_params(
            "ratio_by_value(p) <= 50u32 && ratio_by_borrow(@p) <= 98u32 && inv_borrowed_pos(x) <= 49u32"
        ))
        .is_empty(),
        "unproved stricter upper bound on qualified-record borrow clause call must fail"
    );
    assert!(
        !unproved(&qualified_params(
            "ratio_by_value(p) <= 50u32 && ratio_by_borrow(@p) <= 99u32 && inv_borrowed_pos(x) <= 48u32"
        ))
        .is_empty(),
        "unproved stricter upper bound on qualified-scalar borrow clause call must fail"
    );

    // Passing an unqualified record or scalar to a qualified clause parameter must reject.
    let wrong_record_qual = r#"
data Pair [copy] { lo: u32; hi: u32; }
domain Pair::Ordered requires self.lo < self.hi;
machine gap_ord(p: Pair in Ordered) -> u32 { p.hi - p.lo }
machine bad_caller(p: Pair) requires p.lo < p.hi ensures gap_ord(p) >= 1u32 { }
machine build_entry() { bad_caller(Pair { lo: 1u32, hi: 2u32 }); }
"#;
    expect_violation(wrong_record_qual, "declares `Pair::Ordered`");
    let wrong_borrow_qual = r#"
domain u32::Positive requires self > 0u32;
machine dec_pos(x: @u32 in Positive) -> u32 { (($x) as -Positive) - 1u32 }
machine bad_caller(x: @u32) requires $x > 0u32 ensures dec_pos(x) <= 10u32 { }
machine build_entry() { let n: u32 = 2u32; bad_caller(@n); }
"#;
    expect_violation(wrong_borrow_qual, "declares `u32::Positive`");

    // 2. Membership preconditions (`x in Positive`, `p in Ordered`, and indexed
    // `b in AtMost::<100>`) on machines called in clauses.
    let non_expr_requires = |caller_requires: &str| {
        format!(
            r#"
domain u32::Positive requires self > 0u32;
domain<const LIMIT: u32> u32::AtMost<LIMIT> requires self <= LIMIT;
data Pair [copy] {{ lo: u32; hi: u32; }}
domain Pair::Ordered requires self.lo < self.hi;

machine dec_plain(x: u32) -> u32
    requires x in Positive
    requires x <= 100u32
    ensures result <= 100u32
{{
    x
}}
machine span_plain(p: Pair) -> u32
    requires p in Ordered
    requires p.hi <= 100u32
    ensures result <= 100u32
{{
    p.hi - p.lo
}}
machine diff_capped(a: u32, b: u32) -> u32
    requires b in AtMost::<100>
    requires a < b
    ensures result <= 100u32
{{
    b - a
}}
machine use_all(x: u32, p: Pair, a: u32, b: u32) -> u32
    requires {caller_requires}
    ensures dec_plain(x) <= 100u32 && span_plain(p) <= 100u32 && diff_capped(a, b) <= 100u32
{{
    dec_plain(x) + span_plain(p) + diff_capped(a, b)
}}
machine build_entry() -> u32 {{
    use_all(5u32, Pair {{ lo: 2u32, hi: 6u32 }}, 3u32, 10u32)
}}
"#
        )
    };
    let positive_reqs = non_expr_requires(
        "x > 0u32 && x <= 100u32 && p.lo < p.hi && p.hi <= 100u32 && a < b && b <= 100u32",
    );
    assert_eq!(
        run_u32(&positive_reqs),
        16,
        "5 + (6-2) + (10-3) must evaluate to 16 in Terminal Psi"
    );
    expect_violation(
        &non_expr_requires("x <= 100u32 && p.lo < p.hi && p.hi <= 100u32 && a < b && b <= 100u32"),
        "called machine in a clause has an unproved precondition",
    );
    expect_violation(
        &non_expr_requires(
            "x > 0u32 && x <= 100u32 && p.lo <= p.hi && p.hi <= 100u32 && a < b && b <= 100u32",
        ),
        "called machine in a clause has an unproved precondition",
    );
    expect_violation(
        &non_expr_requires(
            "x > 0u32 && x <= 100u32 && p.lo < p.hi && p.hi <= 100u32 && a < b && b <= 101u32",
        ),
        "called machine in a clause has an unproved precondition",
    );
}

#[test]
fn clauses_handle_sum_inequalities_cast_booleans_and_false_type_equations() {
    let run_u32 = |source: &str| -> u128 {
        let accepted = match judge_build(source) {
            Ok(RouteVerdict::Accepted(accepted)) => accepted,
            other => panic!("expected acceptance, got {other:?}"),
        };
        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        match instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap()
        {
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(v),
                        ..
                    },
                ),
            ) => v,
            other => panic!("expected unsigned scalar completion, got {other:?}"),
        }
    };

    // 1. Payload-free sum `!=`, reversed `S::C == x` / `S::C != x`, constant
    // `S::A == S::B` / `S::A != S::B`, `zero_value::<S>() == S::C` / `!= S::C`,
    // and unfolded call `classify(x) != Mode::Low`.
    let sum_comparisons = |entry_mode: &str, entry_x: u32| {
        format!(
            r#"
data Mode [copy] {{ case Idle; case Run; case Stop; }}
trait Modes {{
    machine classify(x: u32) -> Mode reaches none;
}}
ModeOps satisfies Modes {{
    machine classify(x: u32) -> Mode reaches none {{
        transition {{
            x == 0u32 -> Mode::Idle,
            x > 10u32 -> Mode::Stop,
            _ -> Mode::Run
        }}
    }}
}}
machine use_mode(m: Mode, x: u32) -> u32
    requires m != Mode::Idle
    requires Mode::Idle != m
    requires Mode::Run == m
    requires Mode::Idle == Mode::Idle && Mode::Idle != Mode::Stop
    requires zero_value::<Mode>() == Mode::Idle && zero_value::<Mode>() != Mode::Stop
    requires x > 10u32
    ensures ModeOps::classify(x) != Mode::Idle
    ensures Mode::Stop == ModeOps::classify(x)
{{
    transition m {{
        Mode::Run -> 17u32,
        _ -> 0u32
    }}
}}
machine build_entry() -> u32 {{
    use_mode({entry_mode}, {entry_x}u32)
}}
"#
        )
    };
    assert_eq!(run_u32(&sum_comparisons("Mode::Run", 12)), 17);
    assert!(
        !unproved(&sum_comparisons("Mode::Idle", 12)).is_empty(),
        "passing Mode::Idle to `m != Mode::Idle` must fail"
    );
    assert!(
        !unproved(&sum_comparisons("Mode::Stop", 12)).is_empty(),
        "passing Mode::Stop to `Mode::Run == m` must fail"
    );
    assert!(
        !unproved(&sum_comparisons("Mode::Run", 0)).is_empty(),
        "passing x = 0 to `ModeOps::classify(x) != Mode::Idle` must fail"
    );

    // Payload-bearing sum must still reject `!=` without a selected Equatable.
    let payload_sum_neq = r#"
data Packet [copy] { case Empty; case Data(value: u32); }
machine bad(p: Packet) requires p != Packet::Empty { }
machine build_entry() { bad(Packet::Data { value: 1u32 }); }
"#;
    let err = crate::tests::boundary_calls::try_typed(payload_sum_neq)
        .expect_err("payload-bearing sum `!=` without Equatable must be rejected");
    assert!(
        err.message.contains("is not Equatable"),
        "expected Equatable diagnostic for payload-bearing sum `!=`, got {err:?}"
    );

    // 2. Standalone domain-casted Boolean clause `(flag as -Checked)`.
    let cast_bool = |flag_value: &str| {
        format!(
            r#"
domain bool::Checked;
machine must_hold(flag: bool in Checked) -> u32
    requires (flag as -Checked)
{{
    9u32
}}
machine build_entry() -> u32 {{
    must_hold({flag_value} as +Checked)
}}
"#
        )
    };
    assert_eq!(run_u32(&cast_bool("true")), 9);
    assert!(
        !unproved(&cast_bool("false")).is_empty(),
        "passing `false as +Checked` to `requires (flag as -Checked)` must fail"
    );

    // 3. Type-equation-decided false conjunctions and disjunctions lower to
    // `Falsehood` (so negation proves true and unsatisfied specializations
    // fail as Unproved rather than Unsupported).
    let negated_false_conj = |call_ty: &str, call_arg: &str| {
        format!(
            r#"
machine not_seven<T>(x: T) -> u32
    requires T == u8 || T == u16
    requires !(T == u8 && x == 7u8)
    ensures !(T == u8 && x == 7u8)
{{
    5u32
}}
machine build_entry() -> u32 {{
    not_seven::<{call_ty}>({call_arg})
}}
"#
        )
    };
    assert_eq!(run_u32(&negated_false_conj("u16", "7u16")), 5);
    assert_eq!(run_u32(&negated_false_conj("u8", "3u8")), 5);
    assert!(
        !unproved(&negated_false_conj("u8", "7u8")).is_empty(),
        "`not_seven::<u8>(7u8)` must fail `!(T == u8 && x == 7u8)`"
    );

    let vacuous_disjunction = |call_ty: &str, call_arg: &str| {
        format!(
            r#"
machine only_small<T>(x: T) -> u32
    requires (T == u8 && x > 0u8) || (T == u16 && x > 0u16)
{{
    11u32
}}
machine build_entry() -> u32 {{
    only_small::<{call_ty}>({call_arg})
}}
"#
        )
    };
    assert_eq!(run_u32(&vacuous_disjunction("u8", "1u8")), 11);
    let false_disj = judge_build(&vacuous_disjunction("u32", "1u32"));
    assert!(
        matches!(false_disj, Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()),
        "all-false type-equation disjunction at `u32` must reject as Unproved, not Unsupported: {false_disj:?}"
    );
}

#[test]
fn contract_matches_cover_sums_records_scalars_subjectless_and_tuples() {
    let run_u32 = |source: &str| -> u128 {
        let accepted = match judge_build(source) {
            Ok(RouteVerdict::Accepted(accepted)) => accepted,
            other => panic!("expected acceptance, got {other:?}"),
        };
        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        match instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap()
        {
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(v),
                        ..
                    },
                ),
            ) => v,
            other => panic!("expected unsigned scalar completion, got {other:?}"),
        }
    };

    // 1. Sum match with payload equality test (`value: 0u32`), guard (`value > 10u32`),
    // and both standalone Boolean clause and typed scalar comparison forms.
    let sum_match = |zero_return: u32| {
        format!(
            r#"
data Reading [copy] {{
    case Empty;
    case Sample(value: u32);
}}
machine clamp_reading(r: Reading) -> u32
    ensures match r {{
        Reading::Sample {{ value: 0u32 }} -> result == 1u32,
        Reading::Sample {{ value }} if value > 10u32 -> result == 10u32,
        Reading::Sample {{ value }} -> result == value,
        Reading::Empty -> result == 0u32,
    }}
    ensures result == match r {{
        Reading::Sample {{ value: 0u32 }} -> 1u32,
        Reading::Sample {{ value }} if value > 10u32 -> 10u32,
        Reading::Sample {{ value }} -> value,
        Reading::Empty -> 0u32,
    }}
{{
    transition r {{
        Reading::Sample {{ value: 0u32 }} -> {zero_return}u32,
        Reading::Sample {{ value }} if value > 10u32 -> 10u32,
        Reading::Sample {{ value }} -> value,
        Reading::Empty -> 0u32,
    }}
}}
machine build_entry() -> u32 {{
    let a: u32 = clamp_reading(Reading::Sample {{ value: 0u32 }});
    let b: u32 = clamp_reading(Reading::Sample {{ value: 25u32 }});
    let c: u32 = clamp_reading(Reading::Sample {{ value: 7u32 }});
    let d: u32 = clamp_reading(Reading::Empty);
    a + b + c + d
}}
"#
        )
    };
    assert_eq!(run_u32(&sum_match(1)), 18);
    assert!(
        !unproved(&sum_match(0)).is_empty(),
        "returning 0 instead of 1 on `Reading::Sample {{ value: 0u32 }}` must fail"
    );

    // Non-exhaustive sum match in a contract must be rejected, not marked Unsupported.
    let non_exhaustive_sum = r#"
data Reading [copy] {
    case Empty;
    case Sample(value: u32);
}
machine bad(r: Reading) -> u32
    requires match r {
        Reading::Sample { value } -> value > 0u32,
    }
{
    0u32
}
machine build_entry() -> u32 { bad(Reading::Empty) }
"#;
    match judge_build(non_exhaustive_sum) {
        Ok(RouteVerdict::Rejected { violations, .. }) => {
            assert!(
                violations
                    .iter()
                    .any(|violation| violation.statement.contains("exhaustive")),
                "expected exhaustiveness violation, got {violations:?}"
            );
        }
        other => panic!("expected exhaustiveness violation, got {other:?}"),
    }

    // 2. Mathematical comparison distributing over a sum-case destructuring match.
    let math_sum_match = |bump: u32| {
        format!(
            r#"
data Reading [copy] {{
    case Empty;
    case Sample(value: u32);
}}
machine next_reading(r: Reading) -> u32
    requires match r {{
        Reading::Sample {{ value }} -> value < 100u32,
        Reading::Empty -> true,
    }}
    ensures embed(result) == match r {{
        Reading::Sample {{ value }} -> embed(value) + 1,
        Reading::Empty -> 0,
    }}
{{
    match r {{
        Reading::Sample {{ value }} -> value + {bump}u32,
        Reading::Empty -> 0u32,
    }}
}}
machine build_entry() -> u32 {{
    let a: u32 = next_reading(Reading::Sample {{ value: 9u32 }});
    let b: u32 = next_reading(Reading::Empty);
    a + b
}}
"#
        )
    };
    assert_eq!(run_u32(&math_sum_match(1)), 10);
    assert!(
        !unproved(&math_sum_match(2)).is_empty(),
        "returning `value + 2` when mathematical match ensures `embed(value) + 1` must fail"
    );

    // 3. Record destructuring match in a contract comparison (field equality + guard).
    let record_match = |zero_lo_returns_hi: bool| {
        let zero_arm = if zero_lo_returns_hi { "hi" } else { "0u32" };
        format!(
            r#"
data Pair [copy] {{
    lo: u32;
    hi: u32;
}}
machine pick_pair(p: Pair) -> u32
    ensures result == match p {{
        Pair {{ lo: 0u32, hi }} -> hi,
        Pair {{ lo, hi }} if lo > hi -> lo,
        Pair {{ lo, hi }} -> hi,
    }}
{{
    match p {{
        Pair {{ lo: 0u32, hi }} -> {zero_arm},
        Pair {{ lo, hi }} if lo > hi -> lo,
        Pair {{ lo, hi }} -> hi,
    }}
}}
machine build_entry() -> u32 {{
    let a: u32 = pick_pair(Pair {{ lo: 0u32, hi: 8u32 }});
    let b: u32 = pick_pair(Pair {{ lo: 9u32, hi: 3u32 }});
    let c: u32 = pick_pair(Pair {{ lo: 2u32, hi: 5u32 }});
    a + b + c
}}
"#
        )
    };
    assert_eq!(run_u32(&record_match(true)), 22);
    assert!(
        !unproved(&record_match(false)).is_empty(),
        "returning 0 instead of `hi` on `Pair {{ lo: 0u32, hi }}` must fail"
    );

    // 4. Scalar match as standalone Boolean `requires` and typed scalar comparison
    // `ensures`, using bare subject bindings (`n`) and prior-arm negation (`n != 0`)
    // to prove exact division total inside the fallback arm.
    let scalar_match = |arg: u32, zero_out: u32| {
        format!(
            r#"
machine safe_step(x: u32) -> u32
    requires match x {{
        0u32 -> true,
        n -> n <= 100u32,
    }}
    ensures result == match x {{
        0u32 -> 0u32,
        n -> 100u32 / n,
    }}
{{
    match x {{
        0u32 -> {zero_out}u32,
        n -> 100u32 / n,
    }}
}}
machine build_entry() -> u32 {{
    let a: u32 = safe_step(0u32);
    let b: u32 = safe_step({arg}u32);
    a + b
}}
"#
        )
    };
    assert_eq!(run_u32(&scalar_match(4, 0)), 25);
    assert!(
        !unproved(&scalar_match(101, 0)).is_empty(),
        "passing 101 to scalar match requires `n <= 100u32` must fail"
    );
    assert!(
        !unproved(&scalar_match(4, 1)).is_empty(),
        "returning 1 on `x == 0u32` when ensures says `0u32` must fail"
    );

    // 5. Subjectless match, tuple match, and Boolean match returning enum cases.
    let multi_form_match = |bad_tuple: bool| {
        let zero_zero = if bad_tuple { "1u32" } else { "0u32" };
        format!(
            r#"
data Mode [copy] {{ case Idle; case Run; }}
machine pick_mode(flag: bool) -> Mode
    ensures result == match flag {{
        true -> Mode::Run,
        false -> Mode::Idle,
    }}
{{
    transition flag {{
        true -> Mode::Run,
        false -> Mode::Idle,
    }}
}}
machine max_u32(a: u32, b: u32) -> u32
    ensures result == match {{
        a > b -> a,
        _ -> b,
    }}
{{
    transition {{
        a > b -> a,
        _ -> b,
    }}
}}
machine tuple_pick(a: u32, b: u32) -> u32
    ensures result == match (a, b) {{
        (0u32, 0u32) -> 0u32,
        (0u32, _) -> b,
        _ -> a,
    }}
{{
    transition (a, b) {{
        (0u32, 0u32) -> {zero_zero},
        (0u32, _) -> b,
        _ -> a,
    }}
}}
machine build_entry() -> u32 {{
    let m: Mode = pick_mode(true);
    let bonus: u32 = match m {{ Mode::Run -> 3u32, Mode::Idle -> 0u32 }};
    let hi: u32 = max_u32(4u32, 9u32);
    let tp: u32 = tuple_pick(0u32, 5u32) + tuple_pick(0u32, 0u32);
    bonus + hi + tp
}}
"#
        )
    };
    assert_eq!(run_u32(&multi_form_match(false)), 17);
    assert!(
        !unproved(&multi_form_match(true)).is_empty(),
        "returning 1 instead of 0 on `(0u32, 0u32)` in tuple match must fail"
    );
}

#[test]
fn clause_calls_unfold_structural_sum_record_and_guarded_scalar_dispatches() {
    let run_u32 = |source: &str| -> u128 {
        let accepted = match judge_build(source) {
            Ok(RouteVerdict::Accepted(accepted)) => accepted,
            other => panic!("expected acceptance, got {other:?}"),
        };
        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        match instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap()
        {
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(v),
                        ..
                    },
                ),
            ) => v,
            other => panic!("expected unsigned scalar completion, got {other:?}"),
        }
    };

    // 1. Sum-dispatch predicate machine (payload equality test + case destructuring)
    // and sum-dispatching value helper returning a payload-free sum (`classify_reading`).
    let sum_predicate = |entry_arg: &str| {
        format!(
            r#"
data Mode [copy] {{ case Idle; case Run; case Stop; }}
data Reading [copy] {{
    case Empty;
    case Sample(value: u32);
}}
machine has_positive(r: Reading) -> bool {{
    transition r {{
        Reading::Sample {{ value: 0u32 }} -> false,
        Reading::Sample {{ value }} -> (value <= 100u32),
        Reading::Empty -> false,
    }}
}}
trait Classifier {{
    machine classify_reading(r: Reading) -> Mode reaches none;
}}
ReadingOps satisfies Classifier {{
    machine classify_reading(r: Reading) -> Mode reaches none {{
        transition r {{
            Reading::Sample {{ value: 0u32 }} -> Mode::Idle,
            Reading::Sample {{ value }} -> Mode::Run,
            Reading::Empty -> Mode::Stop,
        }}
    }}
}}
machine use_reading(r: Reading) -> u32
    requires has_positive(r)
    ensures ReadingOps::classify_reading(r) == Mode::Run
{{
    match r {{
        Reading::Sample {{ value }} -> 100u32 / value,
        Reading::Empty -> 0u32,
    }}
}}
machine build_entry() -> u32 {{
    use_reading({entry_arg})
}}
"#
        )
    };
    assert_eq!(
        run_u32(&sum_predicate("Reading::Sample { value: 4u32 }")),
        25
    );
    assert!(
        !unproved(&sum_predicate("Reading::Empty")).is_empty(),
        "passing Reading::Empty to `requires has_positive(r)` must fail"
    );
    assert!(
        !unproved(&sum_predicate("Reading::Sample { value: 0u32 }")).is_empty(),
        "passing Reading::Sample {{ value: 0u32 }} to `requires has_positive(r)` must fail"
    );
    assert!(
        !unproved(&sum_predicate("Reading::Sample { value: 101u32 }")).is_empty(),
        "passing Reading::Sample {{ value: 101u32 }} to `requires has_positive(r)` must fail"
    );

    // 2. Payload-free enum predicate with wildcard fallback.
    let enum_predicate = |mode_expr: &str| {
        format!(
            r#"
data Mode [copy] {{ case Idle; case Run; case Stop; }}
machine is_active(m: Mode) -> bool {{
    transition m {{
        Mode::Run -> true,
        _ -> false,
    }}
}}
machine use_active(m: Mode) -> u32
    requires is_active(m)
{{
    match m {{
        Mode::Run -> 7u32,
        _ -> 0u32,
    }}
}}
machine build_entry() -> u32 {{
    use_active({mode_expr})
}}
"#
        )
    };
    assert_eq!(run_u32(&enum_predicate("Mode::Run")), 7);
    assert!(
        !unproved(&enum_predicate("Mode::Idle")).is_empty(),
        "passing Mode::Idle to `requires is_active(m)` must fail"
    );

    // 3. Record-destructuring predicate with field test and guard.
    let record_predicate = |lo: u32, hi: u32| {
        format!(
            r#"
data Pair [copy] {{
    lo: u32;
    hi: u32;
}}
machine is_valid_pair(p: Pair) -> bool {{
    transition p {{
        Pair {{ lo: 0u32, hi }} -> (hi > 0u32 && hi <= 100u32),
        Pair {{ lo, hi }} if lo < hi -> (hi <= 100u32),
        Pair {{ lo, hi }} -> false,
    }}
}}
machine use_pair(p: Pair) -> u32
    requires is_valid_pair(p)
{{
    p.hi - p.lo
}}
machine build_entry() -> u32 {{
    use_pair(Pair {{ lo: {lo}u32, hi: {hi}u32 }})
}}
"#
        )
    };
    assert_eq!(run_u32(&record_predicate(0, 5)), 5);
    assert_eq!(run_u32(&record_predicate(2, 8)), 6);
    assert!(
        !unproved(&record_predicate(0, 0)).is_empty(),
        "passing Pair {{ lo: 0, hi: 0 }} to `requires is_valid_pair(p)` must fail"
    );
    assert!(
        !unproved(&record_predicate(5, 3)).is_empty(),
        "passing Pair {{ lo: 5, hi: 3 }} to `requires is_valid_pair(p)` must fail"
    );
    assert!(
        !unproved(&record_predicate(2, 101)).is_empty(),
        "passing Pair {{ lo: 2, hi: 101 }} to `requires is_valid_pair(p)` must fail"
    );

    // 4. Guarded scalar transition row (`n if n > 10u32`) in a predicate machine.
    let guarded_scalar = |arg: u32| {
        format!(
            r#"
machine in_band(x: u32) -> bool {{
    transition x {{
        n if n > 10u32 -> (n <= 20u32),
        _ -> false,
    }}
}}
machine use_band(x: u32) -> u32
    requires in_band(x)
{{
    x - 10u32
}}
machine build_entry() -> u32 {{
    use_band({arg}u32)
}}
"#
        )
    };
    assert_eq!(run_u32(&guarded_scalar(15)), 5);
    assert!(
        !unproved(&guarded_scalar(10)).is_empty(),
        "passing 10 to `requires in_band(x)` must fail"
    );
    assert!(
        !unproved(&guarded_scalar(21)).is_empty(),
        "passing 21 to `requires in_band(x)` must fail"
    );
}

#[test]
fn clauses_support_constructed_arrays_zero_values_and_stored_data_dereferences() {
    let run_u32 = |source: &str| -> u128 {
        let accepted = match judge_build(source) {
            Ok(RouteVerdict::Accepted(accepted)) => accepted,
            other => panic!("expected acceptance, got {other:?}"),
        };
        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        match instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap()
        {
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(v),
                        ..
                    },
                ),
            ) => v,
            other => panic!("expected unsigned scalar completion, got {other:?}"),
        }
    };

    // 1. Constructed arrays, array-returning helper calls, record-with-array helpers,
    // nested array literals, and record elements of array literals.
    let constructed_arrays = |expected_mid: u32, extra_req: &str| {
        format!(
            r#"
data Pair [copy] {{ lo: u32; hi: u32; }}
data Boxed [copy] {{ arr: [u32; 3]; }}
machine make_arr(x: u32) -> [u32; 3]
    requires x <= 100u32
{{
    [x, x + 1u32, x + 2u32]
}}
machine make_box(x: u32) -> Boxed
    requires x <= 100u32
{{
    Boxed {{ arr: [x, x + 2u32, x + 4u32] }}
}}
machine make_pairs(x: u32) -> [Pair; 2]
    requires x <= 100u32
{{
    [Pair {{ lo: 1u32, hi: x }}, Pair {{ lo: 2u32, hi: 5u32 }}]
}}
machine make_grid(x: u32) -> [[u32; 2]; 2]
    requires x <= 100u32
{{
    [[1u32, 2u32], [3u32, x]]
}}
machine check_arrays(x: u32) -> u32
    requires x <= 100u32
    requires make_arr(x)[1] == x + {expected_mid}u32
    requires make_box(x).arr[1] == x + 2u32
    requires make_grid(x)[1][0] == 3u32 && make_grid(x)[1][1] == x
    requires make_pairs(x)[0].hi == x
    {extra_req}
{{
    x + 3u32
}}
machine build_entry() -> u32 {{
    check_arrays(10u32)
}}
"#
        )
    };
    assert_eq!(run_u32(&constructed_arrays(1, "")), 13);
    assert!(
        !unproved(&constructed_arrays(2, "")).is_empty(),
        "wrong claim `make_arr(x)[1] == x + 2u32` must fail as unproved"
    );

    // Out-of-bounds index on a constructed array must reject.
    match judge_build(&constructed_arrays(1, "requires make_arr(x)[3] == 0u32")) {
        Ok(RouteVerdict::Rejected { violations, .. }) => {
            assert!(
                violations
                    .iter()
                    .any(|v| v.statement.contains("outside its fixed extent")),
                "expected out-of-bounds violation, got {violations:?}"
            );
        }
        other => panic!("expected out-of-bounds rejection, got {other:?}"),
    }

    // Sibling element formation: unselected division by potentially zero `d` must fail formation.
    let unselected_sibling_div = r#"
data Boxed [copy] { arr: [u32; 2]; }
machine bad_sibling(d: u32) -> u32
    requires (Boxed { arr: [10u32 / d, 1u32] }).arr[1] == 1u32
{
    1u32
}
machine build_entry() -> u32 { bad_sibling(2u32) }
"#;
    match judge_build(unselected_sibling_div) {
        Ok(RouteVerdict::Rejected { violations, .. }) => {
            assert!(
                violations.iter().any(|v| v
                    .statement
                    .contains("contract arithmetic is not proved total")),
                "expected contract arithmetic totality violation, got {violations:?}"
            );
        }
        other => panic!("unselected partial sibling element must fail formation, got {other:?}"),
    }

    // 2. `zero_value::<T>()` (scalars, records, large fixed arrays) and `..` zero-omitted literals.
    let zero_values = |expected_u32: u32| {
        format!(
            r#"
data Pair [copy] {{ lo: u32; hi: u32; }}
machine check_zero() -> u32
    requires zero_value::<u32>() == {expected_u32}u32
    requires zero_value::<bool>() == false
    requires zero_value::<Pair>().lo == 0u32 && zero_value::<Pair>().hi == 0u32
    requires zero_value::<[u32; 4096]>()[2048] == 0u32
    requires (Pair {{ lo: 7u32, .. }}).lo == 7u32 && (Pair {{ lo: 7u32, .. }}).hi == 0u32
{{
    42u32
}}
machine build_entry() -> u32 {{
    check_zero()
}}
"#
        )
    };
    assert_eq!(run_u32(&zero_values(0)), 42);
    assert!(
        !unproved(&zero_values(1)).is_empty(),
        "false claim `zero_value::<u32>() == 1u32` must fail as unproved"
    );

    // Zeroing a domain with predicates in a clause must reject.
    let zero_domain = r#"
domain u32::Positive requires self > 0u32;
machine bad_zero() -> u32
    requires (zero_value::<u32 in Positive>() as -Positive) == 0u32
{
    0u32
}
machine build_entry() -> u32 { bad_zero() }
"#;
    assert!(
        !matches!(judge_build(zero_domain), Ok(RouteVerdict::Accepted(_))),
        "zero_value of a predicate domain must never be accepted"
    );

    // Zeroing data with standing requirements in a clause must not be accepted.
    let zero_standing = r#"
data Pos [copy] requires v > 0u32 { v: u32; }
machine bad_standing() -> u32
    requires zero_value::<Pos>().v == 0u32
{
    0u32
}
machine build_entry() -> u32 { bad_standing() }
"#;
    assert!(
        !matches!(judge_build(zero_standing), Ok(RouteVerdict::Accepted(_))),
        "zero_value of data with standing requirements must never be accepted"
    );

    // 3. Explicit dereference of stored shared references to records and arrays in clauses.
    let stored_deref = |lo: u32, hi: u32, mid: u32| {
        format!(
            r#"
data Pair [copy] {{ lo: u32; hi: u32; }}
data Holder<'a> [copy] {{
    pair: @'a Pair;
    arr: @'a [u32; 3];
}}
machine use_holder<'a>(h: Holder<'a>) -> u32
    requires ($h.pair).lo < ($h.pair).hi
    requires ($h.arr)[1] > 0u32
    requires ($h.pair).hi <= 100u32 && ($h.arr)[1] <= 100u32
{{
    (($h.pair).hi - ($h.pair).lo) + ($h.arr)[1]
}}
machine build_entry() -> u32 {{
    let p: Pair = Pair {{ lo: {lo}u32, hi: {hi}u32 }};
    let a: [u32; 3] = [1u32, {mid}u32, 3u32];
    let h: Holder = Holder {{ pair: @p, arr: @a }};
    use_holder(h)
}}
"#
        )
    };
    assert_eq!(run_u32(&stored_deref(2, 9, 4)), 11);
    assert!(
        !unproved(&stored_deref(9, 2, 4)).is_empty(),
        "violating `($h.pair).lo < ($h.pair).hi` must fail as unproved"
    );
    assert!(
        !unproved(&stored_deref(2, 9, 0)).is_empty(),
        "violating `($h.arr)[1] > 0u32` must fail as unproved"
    );
}

#[test]
fn coupled_multi_binder_finite_families_and_overlapping_clause_intersections() {
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let judge_prepared_source =
        |source: &str| -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
            let typed = crate::preparation::prepare_typed_trees(
                crate::tests::boundary_calls::typed(source),
                &[],
                &[],
            )
            .unwrap();
            let entry = crate::tests::build_purpose::symbol(typed.trees(), "main");
            let prepared = crate::lowering::prepare_compilation(
                &typed,
                crate::tests::build_purpose::roster(
                    &[entry],
                    &[None],
                    source_provenance::DependencyScope::Product,
                ),
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("fixture must lower to Psi");
            crate::judge_compilation(prepared.program)
        };

    let assert_all_accepted_and_runs_u32 = |source: &str, expected: u128| {
        let verdicts = judge_prepared_source(source);
        assert!(
            !verdicts.is_empty()
                && verdicts
                    .iter()
                    .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
            "all generic and closed forms must pass: {verdicts:?}"
        );
        let Ok(RouteVerdict::Accepted(accepted)) = &verdicts[0] else {
            unreachable!();
        };
        let publication = accepted.publish_invocation().unwrap();
        let program = TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        let actual = instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap();
        assert!(
            matches!(
                actual,
                TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                    TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(value),
                        ..
                    }
                )) if value == expected
            ),
            "expected Terminal Psi unsigned result {expected}, got {actual:?}"
        );
    };

    let assert_type_predicate_rejected = |source: &str, context: &str| {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_checked_instance(
                "coupled/source.omg".into(),
                source,
                "coupled".into(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let resolved = crate::resolution::test_support::resolve_complete(
            crate::resolution::ResolutionRequest {
                syntax,
                sources: Some(std::sync::Arc::new(sources)),
                top_level_bindings: Vec::new(),
                retained_base: None,
            },
        );
        let Err(diagnostics) = resolved else {
            panic!("{context}: expected type-predicate resolution failure");
        };
        assert!(
            diagnostics
                .iter()
                .any(|d| d.message.contains("requires type predicate does not hold")),
            "{context}: expected type predicate mismatch diagnostic, got {diagnostics:?}"
        );
    };

    // 1. Coupled two-binder finite family: `(A == u8 && B == u16) || (A == u16 && B == u32)`.
    // Branching on `A == u8` knows `B == u16`, and the remaining branch knows `A == u16 && B == u32`.
    let coupled = r#"
machine widen_pair<A, B>(a: A, b: B) -> u32
requires (A == u8 && B == u16) || (A == u16 && B == u32)
ensures result >= 10u32 && result <= 100000u32
{
    transition {
        A == u8 -> (a as u32) + (b as u32) + 10u32,
        _ -> {
            transition {
                b <= 1000u32 -> (a as u32) + b + 10u32,
                _ -> 10u32
            }
        }
    }
}
machine main() -> u32 {
    widen_pair::<u8, u16>(3u8, 4u16) + widen_pair::<u16, u32>(5u16, 6u32)
}
"#;
    assert_all_accepted_and_runs_u32(coupled, 17 + 21);

    // Negative twin 1a: mismatched pair `<u8, u32>` does not satisfy the coupled family.
    let coupled_bad_call = coupled.replace(
        "widen_pair::<u8, u16>(3u8, 4u16) + widen_pair::<u16, u32>(5u16, 6u32)",
        "widen_pair::<u8, u32>(3u8, 4u32)",
    );
    assert_type_predicate_rejected(&coupled_bad_call, "mismatched coupled call `<u8, u32>`");

    // Negative twin 1b: failing postcondition in just ONE branch of the coupled family
    // must reject the generic template.
    let coupled_bad_branch = coupled.replace("_ -> 10u32", "_ -> 5u32");
    let verdicts = judge_prepared_source(&coupled_bad_branch);
    assert!(
        verdicts.iter().any(|v| matches!(
            v,
            Ok(RouteVerdict::Incomplete(_) | RouteVerdict::Rejected { .. })
        )),
        "violating ensures in one coupled branch must fail template checking: {verdicts:?}"
    );

    // 2. Intersecting overlapping finite-family clauses narrows without Cartesian blowup:
    // `((u8, u16) | (u16, u32))` intersected with `(B == u16 | B == u64)` leaves only `(u8, u16)`.
    let intersected = r#"
machine narrow_pair<A, B>(a: A, b: B) -> u32
requires (A == u8 && B == u16) || (A == u16 && B == u32)
requires B == u16 || B == u64
{
    (a as u32) + (b as u32)
}
machine main() -> u32 {
    narrow_pair::<u8, u16>(7u8, 9u16)
}
"#;
    assert_all_accepted_and_runs_u32(intersected, 16);

    // Negative twin 2: `(u16, u32)` satisfies the first clause but violates the second.
    let intersected_bad = intersected.replace(
        "narrow_pair::<u8, u16>(7u8, 9u16)",
        "narrow_pair::<u16, u32>(7u16, 9u32)",
    );
    assert_type_predicate_rejected(&intersected_bad, "call outside intersected family");

    // 3. Mixed coupled and partial disjunction: `(A == u8 && B == u16) || B == u32`.
    // In the second alternative `A` remains rigid while `B` is fixed to `u32`.
    let mixed = r#"
machine pick_b<A, B>(a: A, b: B) -> u32
requires (A == u8 && B == u16) || B == u32
ensures result <= 100000u32
{
    transition {
        B == u16 -> (a as u32) + (b as u32),
        _ -> {
            transition {
                b <= 1000u32 -> b,
                _ -> 0u32
            }
        }
    }
}
machine main() -> u32 {
    pick_b::<u8, u16>(2u8, 8u16) + pick_b::<bool, u32>(true, 30u32)
}
"#;
    assert_all_accepted_and_runs_u32(mixed, 40);

    let mixed_bad = mixed.replace(
        "pick_b::<bool, u32>(true, 30u32)",
        "pick_b::<bool, u16>(true, 30u16)",
    );
    assert_type_predicate_rejected(
        &mixed_bad,
        "`<bool, u16>` outside `(A == u8 && B == u16) || B == u32`",
    );

    // 4. Contradictory disjunct eliminated cleanly:
    // `(A == u8 && A == u16) || (A == u16 && B == u32)` leaves `(u16, u32)`.
    let dropped_contradiction = r#"
machine only_second<A, B>(a: A, b: B) -> u32
requires (A == u8 && A == u16) || (A == u16 && B == u32)
{
    transition {
        b <= 1000u32 -> (a as u32) + b,
        _ -> 0u32
    }
}
machine main() -> u32 {
    only_second::<u16, u32>(11u16, 12u32)
}
"#;
    assert_all_accepted_and_runs_u32(dropped_contradiction, 23);

    let dropped_bad = dropped_contradiction.replace(
        "only_second::<u16, u32>(11u16, 12u32)",
        "only_second::<u8, u32>(11u8, 12u32)",
    );
    assert_type_predicate_rejected(
        &dropped_bad,
        "`<u8, u32>` outside `(A == u8 && A == u16) || (A == u16 && B == u32)`",
    );
}
