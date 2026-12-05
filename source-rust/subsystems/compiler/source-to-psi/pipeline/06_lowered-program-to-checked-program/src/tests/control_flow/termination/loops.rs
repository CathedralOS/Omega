// Call cycles lowered as loops: a head's invariant is proved on every
// arrival and is all that is known about the head's parameters.

use crate::tests::*;

fn compare(operation: Strict, left: Expression, right: Expression) -> Expression {
    expression(
        ExpressionKind::Strict {
            operation,
            policy: None,
            left: Box::new(left),
            right: Box::new(right),
        },
        Some(ScalarType::Boolean),
    )
}

fn positive(slot_index: usize) -> Expression {
    compare(Strict::Greater, slot(slot_index, u32_type()), unsigned(0))
}

fn arrival(kind: &ObligationKind) -> bool {
    matches!(kind, ObligationKind::ArrivalInvariant { .. })
}

/// `machine countdown(remaining: u32) -> u32 <requires>
///  { remaining > 0 -> countdown(<next>); 0 }`
fn countdown(requires: Vec<Proposition>, next: Expression) -> Machine {
    Machine {
        requires,
        ..machine(
            vec![u32_type()],
            vec![
                guarded(positive(0), call(1, vec![next])),
                returns(unsigned(0)),
            ],
        )
    }
}

fn less_one() -> Expression {
    strict(Strict::Subtract, slot(0, u32_type()), unsigned(1))
}

#[test]
fn a_loop_body_is_proved_from_what_holds_on_its_own_path() {
    // `remaining - 1` is safe under the arm's guard, which is over the
    // head's parameter: the fact is this iteration's own.
    let (elaboration, result) = run(vec![countdown(Vec::new(), less_one())]);
    let [(obligation, Ok(Discharged::Certificate(evidence)))] =
        verdicts(&elaboration, &result, 1, safety)[..]
    else {
        panic!("the subtraction is discharged");
    };
    assert_kernel_accepted(&elaboration, 1, obligation, evidence);
    assert!(matches!(
        judge(lower(vec![countdown(Vec::new(), less_one())])).unwrap(),
        RouteVerdict::Accepted(_)
    ));
}

#[test]
fn a_heads_invariant_is_proved_on_the_entry_and_on_the_jump_back() {
    // requires remaining <= 9: the entry proves it from the machine's own
    // `requires`, the jump back from the invariant of the iteration it
    // leaves and the subtraction's result.
    let program = || vec![countdown(vec![at_most(1, 9)], less_one())];
    let (elaboration, result) = run(program());
    let arrivals = verdicts(&elaboration, &result, 1, arrival);
    assert_eq!(arrivals.len(), 2);
    for (obligation, verdict) in arrivals {
        let Ok(Discharged::Certificate(evidence)) = verdict else {
            panic!("the arrival is discharged: {verdict:?}");
        };
        assert_kernel_accepted(&elaboration, 1, obligation, evidence);
    }
    // The invariant is one knowledge row, over the head's parameter and
    // available from the head's entry.
    let tables = elaboration.tables.machines.get(id(1)).unwrap();
    let rows: Vec<_> = tables
        .knowledge
        .iter()
        .filter(|(_, row)| matches!(row.justification, Justification::BlockInvariant { .. }))
        .collect();
    let [(_, row)] = rows.as_slice() else {
        panic!("one invariant row");
    };
    assert_eq!(row.available_from, ProgramPoint::BlockEntry(id(2)));
    assert_eq!(
        row.justification,
        Justification::BlockInvariant { block: id(2) }
    );
    assert!(matches!(
        judge(lower(program())).unwrap(),
        RouteVerdict::Accepted(_)
    ));
}

/// The head retains a mathematical requirement under its fresh parameter IDs.
/// A backedge supplying an out-of-range constant still owes that requirement.
#[test]
fn a_mathematical_cycle_requirement_is_checked_on_every_arrival() {
    use semantic_vocabulary::{IntegerMathLiteral, IntegerMathTerm};

    let required = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::embed(formal(1, u32_type())).unwrap(),
        IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::new(false, 9).unwrap()),
    );
    let (elaboration, result) = run(vec![countdown(vec![required.clone()], unsigned(0))]);
    let arrivals = verdicts(&elaboration, &result, 1, arrival);
    assert_eq!(arrivals.len(), 2);
    for (obligation, verdict) in arrivals {
        assert_kernel_checked(&elaboration, 1, obligation, certificate(verdict));
    }
    let refused = rejected(vec![countdown(vec![required], unsigned(10))]);
    assert!(refused.iter().any(|row| arrival(&row.kind)), "{refused:?}");
}

#[test]
fn a_jump_back_that_does_not_keep_the_invariant_rejects_the_program() {
    // requires remaining <= 9, and the loop calls itself with
    // `remaining + 1`: from `remaining <= 9` the argument is only `<= 10`.
    let grows = strict(Strict::Add, slot(0, u32_type()), unsigned(1));
    let unproved = rejected(vec![countdown(vec![at_most(1, 9)], grows)]);
    let [refused] = unproved.as_slice() else {
        panic!("one unproved obligation: {unproved:?}");
    };
    assert!(matches!(
        refused.kind,
        ObligationKind::ArrivalInvariant { .. }
    ));
    assert_eq!(refused.cause, UnprovedCause::NoDerivation);
}

/// `machine left(n: u32) -> u32 requires n <= 9 { right(n) }`
/// `machine right(m: u32) -> u32 <requires> { m > 100 -> left(0); m + 4294967290 }`
fn mutual(right_requires: Vec<Proposition>) -> Vec<Machine> {
    vec![
        Machine {
            requires: vec![at_most(1, 9)],
            ..machine(
                vec![u32_type()],
                vec![returns(call(2, vec![slot(0, u32_type())]))],
            )
        },
        Machine {
            requires: right_requires,
            ..machine(
                vec![u32_type()],
                vec![
                    guarded(
                        compare(Strict::Greater, slot(0, u32_type()), unsigned(100)),
                        call(1, vec![unsigned(0)]),
                    ),
                    returns(strict(
                        Strict::Add,
                        slot(0, u32_type()),
                        unsigned(4_294_967_290),
                    )),
                ],
            )
        },
    ]
}

#[test]
fn what_a_caller_knows_about_an_argument_is_not_known_about_the_parameter() {
    // The receiver must prove its own addition for every admitted m.
    let (elaboration, result) = run(mutual(Vec::new()));
    assert!(verdicts(&elaboration, &result, 1, safety).is_empty());
    let [(_, verdict)] = verdicts(&elaboration, &result, 2, safety)[..] else {
        panic!("one addition in the loop");
    };
    assert_unproved(verdict);

    // Its own requirement now proves the addition. Left's ordinary call and
    // the corresponding transfer inside the loop must both establish m <= 5.
    let (elaboration, result) = run(mutual(vec![at_most(1, 5)]));
    assert!(matches!(
        verdicts(&elaboration, &result, 2, safety)[..],
        [(_, Ok(_))]
    ));
    assert!(matches!(
        verdicts(&elaboration, &result, 1, requirement)[..],
        [(_, Err(_))]
    ));
    // From right's own admissible entry, m > 100 cannot select left.
    let arrivals = verdicts(&elaboration, &result, 2, arrival);
    assert!(!arrivals.is_empty());
    assert!(arrivals.iter().all(|(_, proof)| proof.is_ok()));
}

#[test]
fn an_invariant_row_that_misses_an_arrival_refuses_the_machine() {
    let mut elaboration = lower(vec![countdown(vec![at_most(1, 9)], less_one())]).unwrap();
    elaboration.module.proofs.scalar_block_invariants[0]
        .arrivals
        .pop();
    let refusal = discharge(&mut elaboration, &mut Default::default()).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
}

#[test]
fn a_cycle_checks_the_entered_guarantee_at_each_members_return() {
    // Both machines take a turn at returning. Only the entered machine
    // promises the bound, which has to hold even when its partner returns.
    let program = |other_result| {
        let step = |next, result| {
            vec![
                guarded(positive(0), call(next, vec![less_one()])),
                returns(unsigned(result)),
            ]
        };
        vec![
            Machine {
                ensures: vec![at_most(2, 7)],
                ..machine(vec![u32_type()], step(2, 7))
            },
            machine(vec![u32_type()], step(1, other_result)),
        ]
    };
    let (elaboration, result) = run(program(6));
    let returns = verdicts(&elaboration, &result, 1, guarantee);
    assert_eq!(returns.len(), 2);
    for (obligation, verdict) in returns {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    let [(_, Ok(Discharged::EveryExit(exits)))] = verdicts(&elaboration, &result, 1, published)[..]
    else {
        panic!("the two returns establish the published guarantee");
    };
    assert_eq!(exits.len(), 2);
    assert!(
        elaboration
            .tables
            .machines
            .get(id(1))
            .unwrap()
            .invocations
            .is_empty()
    );

    let unproved = rejected(program(8));
    let [refusal] = unproved.as_slice() else {
        panic!("only the partner's return is unproved: {unproved:?}");
    };
    assert!(guarantee(&refusal.kind));
    assert_eq!(refusal.cause, UnprovedCause::NoDerivation);
}

#[test]
fn ensures_parameter_bounds_and_lengths_across_nested_transitions() {
    use crate::tests::build_purpose::judge_build;

    let positive_cases: &[(&str, &str)] = &[
        (
            "byte_view_length",
            r#"
machine scan_path(path: @[u8]) -> u64
ensures result <= path.length
{
    transition { _ -> scan(path, 0) }
    machine scan(p: @[u8], i: u64) -> u64
    terminates by p.length - i
    requires i <= p.length
    ensures result <= p.length
    {
        transition i == p.length {
            true -> i,
            false -> step(p, i + 1)
        }
    }
    machine step(p: @[u8], i: u64) -> u64
    terminates by p.length - i
    requires i <= p.length
    ensures result <= p.length
    {
        transition i == p.length {
            true -> i,
            false -> scan(p, i)
        }
    }
}
machine build_entry() -> u64 {
    let data: [u8; 4] = [1, 2, 3, 4];
    scan_path(@data[..])
}
"#,
        ),
        (
            "byte_view_length_unranked_with_silent_bounce",
            r#"
machine scan_path(path: @[u8]) -> u64
terminates?
ensures result <= path.length
{
    transition { _ -> scan(path, 0) }
    machine scan(p: @[u8], i: u64) -> u64
    terminates?
    requires i <= p.length
    ensures result <= p.length
    {
        transition i == p.length {
            true -> i,
            false -> bounce(p)
        }
    }
    machine bounce(p: @[u8]) -> u64
    terminates?
    ensures result <= p.length
    {
        transition { _ -> scan(p, 0) }
    }
}
machine build_entry() -> u64
terminates?
{
    let data: [u8; 4] = [1, 2, 3, 4];
    scan_path(@data[..])
}
"#,
        ),
        (
            "element_view_length_unranked",
            r#"
machine scan_vals(vals: @[u32]) -> u64
terminates?
ensures result <= vals.length
{
    transition { _ -> scan(vals, 0) }
    machine scan(p: @[u32], i: u64) -> u64
    terminates?
    requires i <= p.length
    ensures result <= p.length
    {
        transition i == p.length {
            true -> i,
            false -> step(p, i + 1)
        }
    }
    machine step(p: @[u32], i: u64) -> u64
    terminates?
    requires i <= p.length
    ensures result <= p.length
    {
        transition i == p.length {
            true -> i,
            false -> scan(p, i)
        }
    }
}
machine build_entry() -> u64
terminates?
{
    let data: [u32; 4] = [1, 2, 3, 4];
    scan_vals(@data[..])
}
"#,
        ),
        (
            "monotonic_increasing_lower_bound_skip_ws",
            r#"
machine skip_ws(buf: @[u8], s: u64, e: u64) -> u64
requires s <= e && e <= buf.length
ensures result >= s && result <= e
{
    transition { _ -> scan(buf, s, e) }
    machine scan(buf: @[u8], i: u64, e: u64) -> u64
    terminates by e - i
    requires i <= e && e <= buf.length
    ensures result >= i && result <= e
    {
        transition i == e {
            true -> i,
            false -> step(buf, i, e)
        }
    }
    machine step(buf: @[u8], i: u64, e: u64) -> u64
    terminates by e - i
    requires i < e && e <= buf.length
    ensures result >= i && result <= e
    {
        transition buf[i] == 32 {
            true -> scan(buf, i + 1, e),
            false -> i
        }
    }
}
machine build_entry() -> u64 {
    let data: [u8; 4] = [32, 32, 65, 66];
    skip_ws(@data[..], 0, 4)
}
"#,
        ),
        (
            "monotonic_decreasing_upper_bound_trim_right",
            r#"
machine trim_right(buf: @[u8], s: u64, e: u64) -> u64
requires s <= e && e <= buf.length
ensures result >= s && result <= e
{
    transition { _ -> scan(buf, s, e) }
    machine scan(buf: @[u8], s: u64, j: u64) -> u64
    terminates by j - s
    requires s <= j && j <= buf.length
    ensures result >= s && result <= j
    {
        transition s == j {
            true -> j,
            false -> step(buf, s, j)
        }
    }
    machine step(buf: @[u8], s: u64, j: u64) -> u64
    terminates by j - s
    requires s < j && j <= buf.length
    ensures result >= s && result <= j
    {
        transition buf[j - 1] == 32 {
            true -> scan(buf, s, j - 1),
            false -> j
        }
    }
}
machine build_entry() -> u64 {
    let data: [u8; 4] = [65, 66, 32, 32];
    trim_right(@data[..], 0, 4)
}
"#,
        ),
        (
            "monotonic_bound_through_callee_ensures",
            r#"
machine advance(buf: @[u8], i: u64, e: u64) -> u64
requires i < e && e <= buf.length
ensures result >= i && result <= e
{
    i + 1
}
machine skip_via_callee(buf: @[u8], s: u64, e: u64) -> u64
terminates?
requires s <= e && e <= buf.length
ensures result >= s && result <= e
{
    transition { _ -> scan(buf, s, e) }
    machine scan(buf: @[u8], i: u64, e: u64) -> u64
    terminates?
    requires i <= e && e <= buf.length
    ensures result >= i && result <= e
    {
        transition i == e {
            true -> i,
            false -> step(buf, i, e)
        }
    }
    machine step(buf: @[u8], i: u64, e: u64) -> u64
    terminates?
    requires i < e && e <= buf.length
    ensures result >= i && result <= e
    {
        let next: u64 = advance(buf, i, e);
        transition buf[i] == 32 {
            true -> scan(buf, next, e),
            false -> i
        }
    }
}
machine build_entry() -> u64
terminates?
{
    let data: [u8; 4] = [32, 32, 65, 66];
    skip_via_callee(@data[..], 0, 4)
}
"#,
        ),
    ];

    let mut failures = Vec::new();
    for (name, source) in positive_cases {
        let verdict = judge_build(source);
        if !matches!(verdict, Ok(RouteVerdict::Accepted(_))) {
            failures.push(format!("positive {name}: {verdict:?}"));
        }
    }

    // Negative twin 1: violates `ensures result <= path.length` on exit.
    let invalid_path_length = r#"
machine scan_path(path: @[u8]) -> u64
requires path.length < 100
ensures result <= path.length
{
    transition { _ -> scan(path, 0) }
    machine scan(p: @[u8], i: u64) -> u64
    terminates by p.length - i
    requires p.length < 100 && i <= p.length
    ensures result <= p.length
    {
        let over: u64 = i + 1;
        transition i == p.length {
            true -> over,
            false -> step(p, over)
        }
    }
    machine step(p: @[u8], i: u64) -> u64
    terminates by p.length - i
    requires p.length < 100 && i <= p.length
    ensures result <= p.length
    {
        transition i == p.length {
            true -> i,
            false -> scan(p, i)
        }
    }
}
machine build_entry() -> u64 {
    let data: [u8; 4] = [1, 2, 3, 4];
    scan_path(@data[..])
}
"#;
    let invalid_path_verdict = judge_build(invalid_path_length).unwrap();
    if !matches!(
        &invalid_path_verdict,
        RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| guarantee(&row.kind))
    ) {
        failures.push(format!(
            "negative invalid_path_length must reject on NormalGuarantee: {invalid_path_verdict:?}"
        ));
    }

    // Negative twin 2: violates `ensures result >= i` by stepping backwards.
    let invalid_lower_bound = r#"
machine bad_scan(buf: @[u8], s: u64, e: u64) -> u64
terminates?
requires s <= e && e <= buf.length
ensures result >= s && result <= e
{
    transition { _ -> scan(buf, s, e) }
    machine scan(buf: @[u8], i: u64, e: u64) -> u64
    terminates?
    requires i <= e && e <= buf.length
    ensures result >= i && result <= e
    {
        transition i == 0 {
            true -> i,
            false -> step(buf, i, e)
        }
    }
    machine step(buf: @[u8], i: u64, e: u64) -> u64
    terminates?
    requires i > 0 && i <= e && e <= buf.length
    ensures result >= i && result <= e
    {
        transition { _ -> scan(buf, i - 1, e) }
    }
}
machine build_entry() -> u64
terminates?
{
    let data: [u8; 4] = [32, 32, 65, 66];
    bad_scan(@data[..], 2, 4)
}
"#;
    let invalid_lower_verdict = judge_build(invalid_lower_bound).unwrap();
    if !matches!(
        &invalid_lower_verdict,
        RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| guarantee(&row.kind))
    ) {
        failures.push(format!(
            "negative invalid_lower_bound must reject on NormalGuarantee: {invalid_lower_verdict:?}"
        ));
    }

    // Negative twin 3: violates `ensures result <= j` by stepping upwards.
    let invalid_upper_bound = r#"
machine bad_trim(buf: @[u8], s: u64, e: u64) -> u64
terminates?
requires s <= e && e <= buf.length
ensures result >= s && result <= e
{
    transition { _ -> scan(buf, s, e) }
    machine scan(buf: @[u8], s: u64, j: u64) -> u64
    terminates?
    requires s <= j && j <= buf.length
    ensures result >= s && result <= j
    {
        transition j == buf.length {
            true -> j,
            false -> step(buf, s, j)
        }
    }
    machine step(buf: @[u8], s: u64, j: u64) -> u64
    terminates?
    requires s <= j && j < buf.length
    ensures result >= s && result <= j
    {
        transition { _ -> scan(buf, s, j + 1) }
    }
}
machine build_entry() -> u64
terminates?
{
    let data: [u8; 4] = [65, 66, 32, 32];
    bad_trim(@data[..], 0, 2)
}
"#;
    let invalid_upper_verdict = judge_build(invalid_upper_bound).unwrap();
    if !matches!(
        &invalid_upper_verdict,
        RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| guarantee(&row.kind))
    ) {
        failures.push(format!(
            "negative invalid_upper_bound must reject on NormalGuarantee: {invalid_upper_verdict:?}"
        ));
    }

    assert!(
        failures.is_empty(),
        "failed cases ({}):\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}
