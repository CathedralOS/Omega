//! Stage 05 must write each `requires`, `ensures` and `crashes` clause as a
//! proposition over the formals and the result it names, keeping the
//! operand order, the strictness and the sign the author wrote, and the
//! lowered-form checker must judge every call and return by that
//! proposition alone. Each test reads the clause stage 05 wrote, then
//! changes the source or the lowered clause and requires the checker's
//! verdict to follow.
//!
//! The spec rules: a call proves the callee's `requires` at its own
//! arguments and its caller relies on the callee's `ensures`
//! (`wiki/spec/language/machines.md`, "Contracts"); `a != b` is false
//! exactly when `a == b` (`wiki/spec/language/expressions.md`); and a
//! guarded `crashes` clause names the cause and the formals of the machine
//! that may crash (`wiki/spec/language/effects.md`, "Guarded crashes").

#[path = "../../../../03_check/06_lowered-program-to-checked-program/tests/support/source_handoff.rs"]
mod program;

use program::Program;
use semantic_vocabulary::{IntegerValue, Proposition, ScalarTerm, ValueId};
use terminal_psi::{CrashRouteBucket, CrashRouteGuard, OperationKind, TerminalMachine};

fn formals(machine: &TerminalMachine) -> Vec<ValueId> {
    machine
        .contract
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect()
}

/// The value a scalar term reads, or the signed or unsigned integer it is.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Term {
    Value(ValueId),
    Integer(IntegerValue),
    Boolean(bool),
}

fn term(term: &ScalarTerm) -> Term {
    match term {
        ScalarTerm::Value { id, .. } => Term::Value(*id),
        ScalarTerm::Integer { value, .. } => Term::Integer(*value),
        ScalarTerm::Boolean(value) => Term::Boolean(*value),
        other => panic!("a clause operand that is not a value or a literal: {other:?}"),
    }
}

/// A comparison clause as `(operator, left, right)`.
fn comparison(proposition: &Proposition) -> (&'static str, Term, Term) {
    match proposition {
        Proposition::LessThan(left, right) => ("<", term(left), term(right)),
        Proposition::LessOrEqual(left, right) => ("<=", term(left), term(right)),
        Proposition::Equal(left, right) => ("==", term(left), term(right)),
        other => panic!("not a comparison: {other:?}"),
    }
}

fn result(machine: &TerminalMachine) -> ValueId {
    machine
        .contract
        .result
        .scalar()
        .expect("a scalar result")
        .id
}

const ORDERED: &str = "machine forward(first: u8, second: u8) -> u8 \
        requires first < second ensures (result < second) { first } \
    machine swapped(first: u8, second: u8) -> u8 \
        requires second < first ensures (result < first) { second } \
    machine inclusive(first: u8, second: u8) -> u8 \
        requires first <= second ensures (result <= second) { first }";

/// Each clause names the formals by the position the author wrote and
/// keeps `<` apart from `<=`, and `result` is the machine's result value.
/// `swapped` writes the same comparison with the formals exchanged.
#[test]
fn a_clause_names_its_formals_and_result_in_the_order_written() {
    let program = Program::of(ORDERED);
    let lowered = program.lower();
    for (path, requires, ensures) in [
        ("forward", ("<", 0, 1), ("<", 1)),
        ("swapped", ("<", 1, 0), ("<", 0)),
        ("inclusive", ("<=", 0, 1), ("<=", 1)),
    ] {
        let machine = lowered.machine(path);
        let formal = formals(machine);
        let [requirement] = machine.contract.requires.as_slice() else {
            panic!("{path}: one requirement")
        };
        assert_eq!(
            comparison(requirement),
            (
                requires.0,
                Term::Value(formal[requires.1]),
                Term::Value(formal[requires.2])
            ),
            "{path}"
        );
        let [guarantee] = machine.contract.ensures.as_slice() else {
            panic!("{path}: one guarantee")
        };
        assert_eq!(
            comparison(&guarantee.proposition),
            (
                ensures.0,
                Term::Value(result(machine)),
                Term::Value(formal[ensures.1])
            ),
            "{path}"
        );
    }
    program.judged(|_| {}).accepted();
}

fn forward_caller(arguments: &str) -> Program {
    Program::of(&format!(
        "machine forward(first: u8, second: u8) -> u8 requires first < second {{ first }} \
         machine caller() -> u8 {{ forward({arguments}) }}"
    ))
}

/// `forward(1u8, 2u8)` meets `first < second`; `forward(2u8, 1u8)` does not.
/// Exchanging the clause's two operands in the lowered program, as a stage
/// 05 that read the operands in the wrong order would, rejects the call
/// that meets the written clause, exactly as the source twin is rejected.
#[test]
fn a_call_is_judged_by_the_clause_in_its_written_order() {
    let program = forward_caller("1u8, 2u8");
    program.judged(|_| {}).accepted();
    let twin = forward_caller("2u8, 1u8").judged(|_| {}).rejected();
    assert_eq!(
        twin.unproved,
        ["CallRequirement { invocation: InvocationId(1), clause: 0 }"],
        "{twin:?}"
    );
    let exchanged = program
        .judged_in("forward", |machine| {
            let Proposition::LessThan(left, right) = &mut machine.contract.requires[0] else {
                unreachable!()
            };
            std::mem::swap(left, right);
        })
        .rejected();
    assert_eq!(exchanged.unproved, twin.unproved, "{exchanged:?}");
}

/// A negative bound keeps its sign whether it is grouped or not, and a
/// folded `1 - 2` lands as the one constant -1 of the formal's type, with
/// or without parentheses.
#[test]
fn a_negative_or_folded_bound_keeps_its_signed_value() {
    let program = Program::of(
        "public machine bounded(value: i8) -> i8 requires value >= (-128) \
             ensures result >= -1 { 0i8 } \
         machine grouped(x: i8) -> bool requires x > (1 - 2) { true } \
         machine plain(x: i8) -> bool requires x > 1 - 2 { true }",
    );
    let lowered = program.lower();
    let bounded = lowered.machine("bounded");
    assert_eq!(
        comparison(&bounded.contract.requires[0]),
        (
            "<=",
            Term::Integer(IntegerValue::Signed(-128)),
            Term::Value(formals(bounded)[0])
        )
    );
    assert_eq!(
        comparison(&bounded.contract.ensures[0].proposition),
        (
            "<=",
            Term::Integer(IntegerValue::Signed(-1)),
            Term::Value(result(bounded))
        )
    );
    for path in ["grouped", "plain"] {
        let machine = lowered.machine(path);
        assert_eq!(
            comparison(&machine.contract.requires[0]),
            (
                "<",
                Term::Integer(IntegerValue::Signed(-1)),
                Term::Value(formals(machine)[0])
            ),
            "{path}"
        );
    }
    program.judged(|_| {}).accepted();
}

/// An integer `a != b` is `a < b or b < a`, and `a == b` stays an equality.
/// A Boolean has no order to split on, so `result != false` is the negation
/// `!(result == false)`, the same clause the negation spells. The checker
/// proves `ensures result != false` for a body that returns `true` and
/// refuses it for one that returns `false`.
#[test]
fn equality_and_disequality_keep_their_own_meaning() {
    let program = Program::of(
        "machine equal(a: u8, b: u8) -> bool requires a == b ensures result == false { false } \
         machine unequal(a: u8, b: u8) -> bool requires a != b ensures result != false { true } \
         machine negated(a: u8, b: u8) -> bool ensures !(result == false) { true }",
    );
    let lowered = program.lower();
    let equal = lowered.machine("equal");
    let [a, b] = formals(equal)[..] else {
        panic!("two formals")
    };
    assert_eq!(
        comparison(&equal.contract.requires[0]),
        ("==", Term::Value(a), Term::Value(b))
    );
    assert_eq!(
        comparison(&equal.contract.ensures[0].proposition),
        ("==", Term::Value(result(equal)), Term::Boolean(false))
    );

    let unequal = lowered.machine("unequal");
    let [a, b] = formals(unequal)[..] else {
        panic!("two formals")
    };
    let Proposition::Disjunction(either) = &unequal.contract.requires[0] else {
        panic!("{:?}", unequal.contract.requires)
    };
    let either: Vec<_> = either.iter().map(comparison).collect();
    assert_eq!(
        either,
        [
            ("<", Term::Value(a), Term::Value(b)),
            ("<", Term::Value(b), Term::Value(a)),
        ]
    );
    let Proposition::Implication {
        premise,
        conclusion,
    } = &unequal.contract.ensures[0].proposition
    else {
        panic!("{:?}", unequal.contract.ensures)
    };
    assert_eq!(**conclusion, Proposition::Falsehood);
    assert_eq!(
        comparison(premise),
        ("==", Term::Value(result(unequal)), Term::Boolean(false))
    );
    assert_eq!(
        unequal.contract.ensures[0].proposition,
        lowered.machine("negated").contract.ensures[0].proposition
    );
    program.judged(|_| {}).accepted();

    let returns_false = Program::of(
        "machine unequal(a: u8, b: u8) -> bool requires a != b ensures result != false { false }",
    )
    .judged(|_| {})
    .rejected();
    assert_eq!(returns_false.unproved.len(), 1, "{returns_false:?}");
    assert!(
        returns_false.unproved[0].starts_with("NormalGuarantee {"),
        "{returns_false:?}"
    );
}

#[test]
fn a_boolean_equality_compares_its_short_circuit_operands() {
    let theorem = "machine and_comm(x: bool, y: bool) ensures (x && y) == (y && x) {}";
    let program = Program::of(theorem);
    let lowered = program.lower();
    let machine = lowered.machine("and_comm");
    let Proposition::Implication {
        premise,
        conclusion,
    } = &machine.contract.ensures[0].proposition
    else {
        panic!("the normalized contract must retain the conjunction it compares");
    };
    assert_eq!(premise, conclusion);
    let Proposition::Conjunction(inputs) = premise.as_ref() else {
        panic!("the theorem compares conjunctions");
    };
    let expected = formals(machine)
        .into_iter()
        .map(|id| ("==", Term::Value(id), Term::Boolean(true)))
        .collect::<Vec<_>>();
    assert_eq!(inputs.iter().map(comparison).collect::<Vec<_>>(), expected);
    program.judged(|_| {}).accepted();

    let wrong = Program::of(&theorem.replace("(y && x)", "(y || x)"))
        .judged(|_| {})
        .rejected();
    // The checker refutes the false equality outright: `x` true and `y`
    // false makes the left side false and the right side true.
    assert!(
        matches!((wrong.unproved.as_slice(), wrong.unproved_details.as_slice()),
            ([kind], [detail]) if kind.starts_with("NormalGuarantee") && detail == "the goal is false"),
        "{wrong:?}"
    );
}

#[test]
fn repeated_disjuncts_preserve_the_boolean_equality() {
    let source = "machine or_self(x: bool, y: bool) ensures (x || (x || y)) == (x || y) {}";
    Program::of(source).judged(|_| {}).accepted();
    let false_equality = source.replace("== (x || y)", "== y");
    let failure = Program::of(&false_equality).judged(|_| {}).rejected();
    assert!(
        matches!((failure.unproved.as_slice(), failure.unproved_details.as_slice()),
            ([kind], [detail]) if kind.starts_with("NormalGuarantee") && detail == "the goal is false"),
        "{failure:?}"
    );
}

#[test]
fn merging_disjuncts_still_checks_the_later_call_precondition() {
    let source = "machine positive(x: @i32) -> bool requires $x > 0i32 { $x > 0i32 }
        machine check(x: @i32) ensures ($x > 0i32 || positive(x)) == ($x > 0i32) {}";
    // Each clause call's precondition is checked from the premises before it
    // in source order, when the checker forms the clause applications.
    let refused = Program::of(source).judged(|_| {}).rejected();
    assert!(
        refused.violations.iter().any(|violation| violation
            .contains("called machine in a clause has an unproved precondition")),
        "the first alternative cannot establish a call precondition in the second: {refused:?}"
    );
}

#[test]
fn comparing_a_conjunction_still_checks_a_guarded_call_in_source_order() {
    let guarded = "machine big(x: @i32) -> bool requires $x > 0i32 { $x > 10i32 }
        machine same(x: @i32) ensures ($x > 0i32 && big(x)) == ($x > 0i32 && big(x)) {}";
    Program::of(guarded).judged(|_| {}).accepted();
    let swapped = guarded.replacen("($x > 0i32 && big(x))", "(big(x) && $x > 0i32)", 1);
    let refused = Program::of(&swapped).judged(|_| {}).rejected();
    assert!(
        refused.violations.iter().any(|violation| violation
            .contains("called machine in a clause has an unproved precondition")),
        "the right conjunct cannot justify the call on its left: {refused:?}"
    );
}

fn guarded_by(body: &str) -> Program {
    Program::of(&format!(
        "machine predicate() -> bool reaches none {{ {body} }} \
         machine guarded() requires predicate() {{}} \
         machine caller() {{ guarded(); }}"
    ))
}

/// `requires predicate()` calls a machine with no arguments that always
/// and cannot crash, so stage 05 replaces the call with the value
/// it returns: `true` makes the clause hold and the caller is accepted;
/// `false` makes it fail and the call is rejected.
#[test]
fn a_parameterless_predicate_clause_is_the_value_its_machine_returns() {
    let holds = guarded_by("true");
    assert_eq!(
        holds.lower().machine("guarded").contract.requires,
        [Proposition::Truth]
    );
    holds.judged(|_| {}).accepted();

    let fails = guarded_by("false");
    assert_eq!(
        fails.lower().machine("guarded").contract.requires,
        [Proposition::Falsehood]
    );
    let rejection = fails.judged(|_| {}).rejected();
    assert_eq!(
        rejection.unproved,
        ["CallRequirement { invocation: InvocationId(1), clause: 0 }"],
        "{rejection:?}"
    );
}

/// The routes as `(cause, guards)`, each guard either `"always"` or the
/// formal it compares with zero.
fn routes(machine: &TerminalMachine) -> Vec<(String, Vec<Option<ValueId>>)> {
    machine
        .contract
        .crash_routes
        .iter()
        .map(
            |CrashRouteBucket {
                 cause,
                 alternatives,
             }| {
                (
                    format!("{cause:?}"),
                    alternatives
                        .iter()
                        .map(|guard| match guard {
                            CrashRouteGuard::Truth => None,
                            CrashRouteGuard::Predicate(predicate) => {
                                let Proposition::Equal(ScalarTerm::Value { id, .. }, _) =
                                    predicate.proposition()
                                else {
                                    panic!("{predicate:?}")
                                };
                                Some(*id)
                            }
                        })
                        .collect(),
                )
            },
        )
        .collect()
}

/// A route without a guard may always be taken. Routes are grouped by
/// cause, so writing `crashes Trap` before or after `crashes Abort b == 0`
/// publishes the same contract, and `crashes none` publishes no route.
#[test]
fn routes_are_kept_per_cause_whatever_order_they_are_written_in() {
    let program = Program::of(
        "machine pick(a: u8, b: u8) -> u8 crashes? Abort b == 0 crashes? Trap { a } \
         machine swapped(a: u8, b: u8) -> u8 crashes? Trap crashes? Abort b == 0 { a } \
         machine never(a: u8, b: u8) -> u8 { a }",
    );
    let lowered = program.lower();
    let pick = lowered.machine("pick");
    let b = formals(pick)[1];
    assert_eq!(
        routes(pick),
        [
            ("Trap".to_owned(), vec![None]),
            ("Abort".to_owned(), vec![Some(b)])
        ]
    );
    assert_eq!(
        lowered.machine("swapped").contract.crash_routes,
        pick.contract.crash_routes
    );
    let never = lowered.machine("never");
    assert!(never.contract.crash_routes.is_empty());
    assert_eq!(never.contract.declared_crash_routes, Some(Vec::new()));
    program.judged(|_| {}).accepted();
}

fn generic(ceiling: &str) -> Program {
    Program::of(&format!(
        "machine keep<T>(value: T, count: u8) -> T crashes? Trap count == 0 {{ value }} \
         machine run(x: u8, n: u8) -> u8 {ceiling} {{ keep::<u8>(x, n) }}"
    ))
}

/// `keep::<u8>(x, n)` calls the `u8` instance of `keep`, which keeps the
/// route its declaration wrote over its own second formal, and passes `x`
/// and `n` in that order. `run` must cover the route: `crashes? Trap`
/// does, and omitting `crashes?` is rejected at the call.
#[test]
fn a_generic_instance_keeps_the_route_of_its_declaration() {
    let program = generic("crashes? Trap");
    let lowered = program.lower();
    let run = lowered.machine("run");
    let [(_, call)] = lowered.operations("run")[..] else {
        panic!("one call")
    };
    let OperationKind::Call {
        callee, arguments, ..
    } = &call.kind
    else {
        panic!("{call:?}")
    };
    assert_eq!(arguments.as_slice(), formals(run));
    let instance = lowered
        .elaboration
        .module
        .machines
        .iter()
        .find(|machine| machine.id == *callee)
        .unwrap();
    assert_eq!(
        routes(instance),
        [("Trap".to_owned(), vec![Some(formals(instance)[1])])]
    );
    program.judged(|_| {}).accepted();

    let uncovered = generic("").judged(|_| {}).rejected();
    assert_eq!(
        uncovered.unproved,
        ["CrashCoverage { site: Operation(OperationId(1)), cause: Trap }"],
        "{uncovered:?}"
    );
}

fn member(route: &str) -> Program {
    Program::of(&format!(
        "trait Step {{ machine next(v: u8) -> u8 {route}; }} \
         machine risky(v: u8) -> u8 {route} {{ v }} \
         Local satisfies Step {{ Step::next = risky; }} \
         machine use_step<const E: Step>(n: u8) -> u8 {{ E::next(n) }} \
         machine outer(a: u8) -> u8 {{ use_step::<Local>(a) }}"
    ))
}

/// `outer` promises no crash routes and reaches `risky` only through the
/// conformance `Local` supplies for `Step::next`. Without a route on
/// `risky` the program is accepted; with `crashes? Trap v == 0` the
/// selected member may trap on `outer`'s own argument, and the call is
/// rejected.
#[test]
fn a_conformance_member_brings_the_route_of_the_machine_it_selects() {
    member("").judged(|_| {}).accepted();
    let routed = member("crashes? Trap v == 0").judged(|_| {}).rejected();
    assert_eq!(
        routed.unproved,
        ["CrashCoverage { site: Operation(OperationId(1)), cause: Trap }"],
        "{routed:?}"
    );
}

#[test]
fn a_record_layout_invariant_uses_the_element_type_of_each_borrow() {
    let declarations = "data Buffer<T> requires self.bytes == size_of::<[T; 1]>() { bytes: u64; }";
    let both = format!(
        "{declarations}
        machine carry(words: @Buffer<u64>, bytes: @Buffer<u8>) -> bool
        ensures result == true {{
            words.bytes == size_of::<[u64; 1]>() && bytes.bytes == size_of::<[u8; 1]>()
        }}"
    );
    Program::of(&both).judged(|_| {}).accepted();

    let incorrect = format!(
        "{declarations}
        machine carry(words: @Buffer<u64>) -> u64
        ensures result == size_of::<[u8; 1]>() {{ words.bytes }}"
    );
    let rejection = Program::of(&incorrect).judged(|_| {}).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

#[test]
fn a_negated_integer_order_supplies_the_reverse_bound() {
    let program = Program::of(
        "machine inclusive(value: u8) -> u8 requires !(value > 5u8) { 5u8 - value }
         machine strict(value: u8) -> u8 requires !(value >= 5u8) { 4u8 - value }",
    );
    let lowered = program.lower();
    for (machine, order) in [("inclusive", "<="), ("strict", "<")] {
        let body = lowered.machine(machine);
        let (op, left, right) = comparison(&body.contract.requires[0]);
        assert_eq!(op, order);
        assert_eq!(left, Term::Value(formals(body)[0]));
        assert_eq!(right, Term::Integer(IntegerValue::Unsigned(5)));
    }
    program.judged(|_| {}).accepted();
}

#[test]
fn a_crash_route_guard_lowers_domain_membership() {
    let declarations = "domain u8::Zero requires self == 0u8;
machine guarded(x: u8) -> u8 crashes? Trap x in Zero { x }";

    let safe = format!(
        "{declarations}
machine caller(v: u8) -> u8 requires v > 0u8 {{ guarded(v) }}"
    );
    Program::of(&safe).judged(|_| {}).accepted();

    let uncovered = format!(
        "{declarations}
machine caller(v: u8) -> u8 {{ guarded(v) }}"
    );
    let rejection = Program::of(&uncovered).judged(|_| {}).rejected();
    assert_eq!(
        rejection.unproved,
        ["CrashCoverage { site: Operation(OperationId(1)), cause: Trap }"],
        "{rejection:?}"
    );
}

#[test]
fn generic_let_predicate_with_type_and_const_binders_in_contracts() {
    const FOUNDATION: &str =
        include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");
    let run = |source: &str| {
        Program::try_of(&[
            ("core/proof/foundation.omg", FOUNDATION),
            ("product/main.omg", source),
        ])
        .unwrap_or_else(|refusal| panic!("{refusal:?}"))
    };
    let declarations = "use {omega}/language/core/proof/foundation.omg as proof;
let terminal_relation<T, const Limit: u32>(value: T): |proof|::Strict<0> =
    Limit == 7;
let terminal_relation_alias<T, const Limit: u32>(value: T): |proof|::Strict<0> =
    terminal_relation::<T, Limit>(value);
let within<const Limit: u32>(value: u32): |proof|::Strict<0> =
    value <= Limit;
let within_alias<const Limit: u32>(value: u32): |proof|::Strict<0> =
    within::<Limit>(value);";

    let positive = format!(
        "{declarations}
machine forwarded() -> i32
requires terminal_relation_alias::<i32, 7>(7i32)
ensures terminal_relation_alias::<i32, 7>(7i32)
{{ 7i32 }}
machine forwarded_u64() -> u64
requires terminal_relation_alias::<u64, 7>(7u64)
ensures terminal_relation_alias::<u64, 7>(7u64)
{{ 7u64 }}
machine call_forwarded() -> i32 {{ forwarded() }}
machine call_forwarded_u64() -> u64 {{ forwarded_u64() }}
machine bounded(x: u32) -> u32
requires within_alias::<7>(x)
ensures result <= 7u32
{{ x }}
machine call_bounded() -> u32 {{ bounded(5u32) }}"
    );
    run(&positive).judged(|_| {}).accepted();

    // The proposition_surface probe itself checks cleanly.
    const PROPOSITION_SURFACE: &str = include_str!(
        "../../../../../../../../../samples/spec/verification/proposition_surface/main.omg"
    );
    run(PROPOSITION_SURFACE).judged(|_| {}).accepted();

    // Negative twin 1: wrong const argument fails ensures.
    let bad_const = format!(
        "{declarations}
machine bad() -> i32
ensures terminal_relation_alias::<i32, 8>(7i32)
{{ 7i32 }}"
    );
    let rejection = run(&bad_const).judged(|_| {}).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");

    // Negative twin 2: value outside forwarded const limit fails call requires.
    let bad_bound = format!(
        "{declarations}
machine bounded(x: u32) -> u32
requires within_alias::<7>(x)
ensures result <= 7u32
{{ x }}
machine call_bounded() -> u32 {{ bounded(8u32) }}"
    );
    let rejection = run(&bad_bound).judged(|_| {}).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");

    // Negative twin 3: unguarded division by const binder is still refused at formation.
    let bad_formation = "use {omega}/language/core/proof/foundation.omg as proof;
let unsafe_div<T, const Limit: u32>(value: T): |proof|::Strict<0> =
    10u32 / Limit > 0u32;
machine check() -> i32
requires unsafe_div::<i32, 2>(7i32)
{ 7i32 }";
    let rejection = run(bad_formation).judged(|_| {}).rejected();
    assert!(
        rejection
            .violations
            .iter()
            .any(|violation| violation.contains("contract arithmetic is not proved total")),
        "{rejection:?}"
    );
}

#[test]
fn inline_member_helper_pair() {
    const POSITIVE: &str = include_str!(
        "../../../../../../../../../samples/spec/language/inline_member_helper/local/main.omg"
    );
    const NEGATIVE: &str = include_str!(
        "../../../../../../../../../samples/spec/language/inline_member_helper/invalid_local/main.omg"
    );
    let pos = Program::of(POSITIVE);
    for (i, v) in pos
        .judged_all_with_policy(Default::default(), |_| {})
        .into_iter()
        .enumerate()
    {
        assert!(
            matches!(
                v,
                Ok(source_compiler::test_support::checking::RouteVerdict::Accepted(_))
            ),
            "positive verdict {i}: {v:?}"
        );
    }
    let neg = Program::of(NEGATIVE);
    let neg_verdicts = neg.judged_all_with_policy(Default::default(), |_| {});
    for (i, v) in neg_verdicts.iter().enumerate() {
        assert!(
            v.is_ok(),
            "negative verdict {i} had compiler refusal: {v:?}"
        );
    }
    let rejection = neg.judged(|_| {}).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

#[test]
fn exact_natural_conversions_keep_the_integer_contract_and_formation_rules() {
    // Checking the imported semiring proofs needs the compiler worker stack.
    std::thread::Builder::new()
        .stack_size(worker_budget::WORKER_STACK_BYTES)
        .spawn(check_natural_contracts)
        .unwrap()
        .join()
        .unwrap();
}

fn check_natural_contracts() {
    macro_rules! core_file {
        ($file:literal) => {
            (
                concat!("core/", $file),
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let lower = |source: &str| {
        Program::try_of(&[
            ("product/main.omg", source),
            core_file!("proof/foundation.omg"),
            core_file!("proof/algebra.omg"),
            core_file!("math/nat.omg"),
        ])
    };
    lower(include_str!(
        "../fixtures/natural_identity/contracts/sum/main.omg"
    ))
    .unwrap()
    .judged(|_| {})
    .accepted();
    let mismatch = lower(include_str!(
        "../fixtures/natural_identity/contracts/false_sum/main.omg"
    ))
    .unwrap()
    .judged(|_| {})
    .rejected();
    assert_eq!(mismatch.unproved.len(), 1, "{mismatch:?}");
    assert!(
        mismatch.unproved[0].starts_with("NormalGuarantee {"),
        "{mismatch:?}"
    );
    lower(include_str!(
        "../fixtures/natural_identity/contracts/square/main.omg"
    ))
    .unwrap()
    .judged(|_| {})
    .accepted();
    lower(include_str!(
        "../fixtures/natural_identity/contracts/product_gap/main.omg"
    ))
    .unwrap()
    .judged(|_| {})
    .accepted();
    let wrong = lower(include_str!(
        "../fixtures/natural_identity/contracts/false_gap/main.omg"
    ))
    .unwrap()
    .judged(|_| {})
    .rejected();
    assert!(
        wrong
            .unproved
            .iter()
            .any(|failure| failure.starts_with("NormalGuarantee {")),
        "{wrong:?}"
    );
    // Keep the proof machine out of the harness list of runtime entries.
    let other = Program::try_of(&[
        (
            "product/main.omg",
            include_str!("../fixtures/natural_identity/contracts/other_product/main.omg"),
        ),
        (
            "core/math/other.omg",
            include_str!("../fixtures/natural_identity/contracts/other_product/other.omg"),
        ),
        core_file!("proof/foundation.omg"),
        core_file!("proof/algebra.omg"),
        core_file!("math/nat.omg"),
    ])
    .err()
    .expect("a local mul is not core multiplication");
    assert!(
        other.message.contains("core addition and multiplication"),
        "{other:?}"
    );
    let failure = lower(include_str!(
        "../fixtures/natural_identity/contracts/signed/main.omg"
    ))
    .err()
    .expect("reflexivity must not justify conversion from a possibly negative value");
    assert!(failure.message.contains("nonnegativity"), "{failure:?}");
}
