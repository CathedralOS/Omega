// Range propagation through divide, remainder, shift and bitwise results.
// Each test binds `local = a <operation> operand` and then adds a literal to
// it: the add is representable exactly when the local's propagated bound is
// the one the operation's arithmetic gives, and one more is unproved.

use crate::tests::*;

/// `local = a <first> operand; return local <second> literal`, over two
/// formals of `scalar_type`.
fn after(
    scalar_type: ScalarType,
    requires: Vec<Proposition>,
    first: Strict,
    operand: Expression,
    second: Strict,
    literal_operand: IntegerValue,
) -> Machine {
    Machine {
        locals: vec![scalar_type],
        requires,
        result: scalar_type,
        ..machine(
            vec![scalar_type, scalar_type],
            vec![
                Statement::Bind {
                    slot: 2,
                    value: strict(first, slot(0, scalar_type), operand),
                },
                returns(strict(
                    second,
                    slot(2, scalar_type),
                    literal(scalar_type, literal_operand),
                )),
            ],
        )
    }
}

const MAX: u128 = u32::MAX as u128;

/// The add after `a <first> operand` is discharged with `local <= upper`
/// exactly: `MAX - upper` fits and one more does not.
fn assert_upper(requires: Vec<Proposition>, first: Strict, operand: Expression, upper: u128) {
    let program = |addend| {
        after(
            u32_type(),
            requires.clone(),
            first,
            operand.clone(),
            Strict::Add,
            IntegerValue::Unsigned(addend),
        )
    };
    let (elaboration, result) = run(vec![program(MAX - upper)]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    let (elaboration, result) = run(vec![program(MAX - upper + 1)]);
    let verdicts = verdicts(&elaboration, &result, 1, safety);
    assert_unproved(verdicts.last().unwrap().1);
}

#[test]
fn an_exact_cast_transports_the_guard_for_the_same_byte_slice() {
    let header = "machine run(bytes: @[u8], other: @[u8], size: u32) -> u64 {
        transition size <= bytes.length { true -> consume(bytes, size as u64), _ -> 0 }
        machine consume(bytes: @[u8], n: u64) -> u64 requires n <= bytes.length { n }
    }
    machine left(value: i32, limit: i64) -> i64 requires value < limit ensures result < limit { value as i64 }
    machine right(value: i32, floor: i64) -> i64 requires floor <= value ensures floor <= result { value as i64 }";
    let checked = match crate::tests::entryless::judged(header, false) {
        RouteVerdict::Accepted(checked) => checked,
        refused => panic!("a value-preserving cast keeps the guarded order: {refused:?}"),
    };
    let mut source = checked.elaboration.clone();
    let mut activity = crate::ProofSearchActivity::default();
    let mut replay = crate::prepare_replay(&mut source, &mut activity).unwrap();
    let mut proofs = 0;
    for (machine, discharge) in checked.discharge.machines.iter() {
        for (obligation, result) in discharge.verdicts.iter() {
            if let Ok(Discharged::Certificate(evidence)) = result {
                crate::reverify(
                    &mut replay,
                    machine,
                    obligation,
                    &evidence.certificate,
                    &mut activity,
                )
                .unwrap();
                proofs += 1;
            }
        }
    }
    assert!(proofs > 0);
    let shortened = header.replace("consume(bytes, size as u64)", "consume(other, size as u64)");
    // A wrapped size may be zero when the original size exceeds the slice.
    let truncated = "machine run(bytes: @[u8], wide: u64) -> u64 {
        let small: u32 = (wide & 0xFFFF_FFFF) as u32;
        transition small <= bytes.length { true -> consume(bytes, wide), _ -> 0 }
        machine consume(bytes: @[u8], n: u64) -> u64 requires n <= bytes.length { n }
    }";
    for invalid in [shortened.as_str(), truncated] {
        let RouteVerdict::Rejected { unproved, .. } =
            crate::tests::entryless::judged(invalid, false)
        else {
            panic!("the guard does not establish the actual argument's bound");
        };
        assert!(
            unproved
                .iter()
                .any(|row| row.statement.contains("requires contract for call consume")),
            "{unproved:?}"
        );
    }
}

#[test]
fn a_quotient_by_a_literal_is_bounded_by_the_dividends_bound() {
    // a / 2 over the whole carrier is at most MAX / 2.
    assert_upper(Vec::new(), Strict::Divide, unsigned(2), MAX / 2);
    // a <= 1000 gives a / 7 <= 142.
    assert_upper(vec![at_most(1, 1000)], Strict::Divide, unsigned(7), 142);
}

#[test]
fn a_remainder_by_a_literal_is_below_the_literal_and_no_larger_than_the_dividend() {
    assert_upper(Vec::new(), Strict::Remainder, unsigned(10), 9);
    assert_upper(vec![at_most(1, 4)], Strict::Remainder, unsigned(10), 4);
}

#[test]
fn an_unsigned_remainder_is_below_a_positive_divisor() {
    // 1 <= b <= 10 gives a % b <= 9.
    assert_upper(
        vec![at_least(2, 1), at_most(2, 10)],
        Strict::Remainder,
        slot(1, u32_type()),
        9,
    );
    // b - a % b is safe because a % b < b, a relation with no literal.
    let difference = Machine {
        requires: vec![at_least(2, 1)],
        ..machine(
            vec![u32_type(), u32_type()],
            vec![returns(strict(
                Strict::Subtract,
                slot(1, u32_type()),
                strict(Strict::Remainder, slot(0, u32_type()), slot(1, u32_type())),
            ))],
        )
    };
    let (elaboration, result) = run(vec![difference]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
}

#[test]
fn policy_remainder_is_below_its_own_positive_unsigned_divisor() {
    for policy in ["Wrapping", "Saturating"] {
        let source = format!(
            "use {{omega}}/language/core/numeric_policy/numeric_policy.omg;
             machine sample(a: u32 in |numeric_policy|::{policy}, divisor: u32 in |numeric_policy|::{policy}, other: u32) -> u32
             requires (divisor as - |numeric_policy|::{policy}) > 0 ensures result < (divisor as - |numeric_policy|::{policy}) {{
                 let dividend: u32 in |numeric_policy|::{policy} = a + 3u32;
                 transition {{ _ -> ((dividend % divisor) as - |numeric_policy|::{policy}) }}
             }}"
        );
        for relation in ["<", "<="] {
            let expected = source.replace(
                &format!("result < (divisor as - |numeric_policy|::{policy})"),
                &format!("result {relation} (divisor as - |numeric_policy|::{policy})"),
            );
            let accepted = crate::tests::entryless::judged(&expected, false);
            assert!(
                matches!(accepted, RouteVerdict::Accepted(_)),
                "{accepted:?}"
            );
        }

        let foreign = source.replace(
            &format!("ensures result < (divisor as - |numeric_policy|::{policy})"),
            "ensures result < other",
        );
        let unproved = match crate::tests::entryless::judged(&foreign, false) {
            RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved) => {
                unproved
            }
            verdict => panic!("a different divisor cannot justify the postcondition: {verdict:?}"),
        };
        assert!(unproved.iter().any(|row| {
            row.statement
                .contains("ensures contract for exit from sample")
        }));
    }
}

/// A guard `divisor >= 10` makes a policy quotient `divisor / 10` positive:
/// a literal divisor other than zero and `-1` cannot overflow, so the
/// Wrapping and Saturating quotients are the exact quotient. From
/// `divisor >= 9` the quotient may be zero, and the call stays refused.
#[test]
fn a_policy_quotient_by_a_literal_keeps_its_dividends_lower_bound() {
    for policy in ["Wrapping", "Saturating"] {
        let source = format!(
            "use {{omega}}/language/core/numeric_policy/numeric_policy.omg;
             public machine next(divisor: i32 in |numeric_policy|::{policy}) {{
                 transition divisor >= 10 {{ true -> step(divisor / 10), false -> done() }}
                 machine step(divisor: i32 in |numeric_policy|::{policy}) requires divisor > 0 {{ }}
                 machine done() {{ }}
             }}"
        );
        let accepted = crate::tests::entryless::judged(&source, false);
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{policy}: {accepted:?}"
        );

        let zero_quotient = source.replace("divisor >= 10", "divisor >= 9");
        let unproved = match crate::tests::entryless::judged(&zero_quotient, false) {
            RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved) => {
                unproved
            }
            verdict => panic!("{policy}: 9 / 10 is zero, not positive: {verdict:?}"),
        };
        assert!(
            unproved
                .iter()
                .any(|row| row.statement.contains("requires contract for call step")),
            "{policy}: {unproved:?}"
        );
    }
}

/// `local = a % b; return local <second> literal` over two i32 formals with
/// `-7 <= a <= 7` and `divisor`, a clause about `b`.
fn signed_remainder(divisor: Proposition, second: Strict, operand: i128) -> Machine {
    let signed = |value: i128| bound(i32_type(), IntegerValue::Signed(value));
    after(
        i32_type(),
        vec![
            Proposition::LessOrEqual(signed(-7), formal(1, i32_type())),
            Proposition::LessOrEqual(formal(1, i32_type()), signed(7)),
            divisor,
        ],
        Strict::Remainder,
        slot(1, i32_type()),
        second,
        IntegerValue::Signed(operand),
    )
}

#[test]
fn a_remainder_by_a_value_lies_between_zero_and_its_dividend() {
    // a <= 7 and 1 <= b give a % b <= 7; nothing bounds b from above, so
    // `a % b < b` gives no literal.
    assert_upper(
        vec![at_most(1, 7), at_least(2, 1)],
        Strict::Remainder,
        slot(1, u32_type()),
        7,
    );
    // -7 <= a <= 7 gives -7 <= a % b <= 7 for a divisor of either sign.
    let signed = |value: i128| bound(i32_type(), IntegerValue::Signed(value));
    let divisor = formal(2, i32_type());
    let maximum = i128::from(i32::MAX);
    for clause in [
        Proposition::LessOrEqual(signed(2), divisor.clone()),
        Proposition::LessOrEqual(divisor.clone(), signed(-2)),
    ] {
        for (second, fits) in [(Strict::Add, maximum - 7), (Strict::Subtract, maximum - 6)] {
            let (elaboration, result) = run(vec![signed_remainder(clause.clone(), second, fits)]);
            for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
                assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
            }
            let (elaboration, result) =
                run(vec![signed_remainder(clause.clone(), second, fits + 1)]);
            assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
        }
    }
}

#[test]
fn a_remainder_by_a_value_that_may_be_zero_or_minus_one_gets_no_bound() {
    let signed = |value: i128| bound(i32_type(), IntegerValue::Signed(value));
    let divisor = formal(2, i32_type());
    let fits = i128::from(i32::MAX) - 7;
    for clause in [
        // Admits zero.
        Proposition::LessOrEqual(signed(0), divisor.clone()),
        // Says nothing about the divisor.
        Proposition::Truth,
    ] {
        let (elaboration, result) = run(vec![signed_remainder(clause, Strict::Add, fits)]);
        assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
    }
    // A divisor that may be minus one excludes zero, and minus one
    // overflows only the dividend `i32::MIN`, which `-7 <= a` rules out:
    // `a % b` stays between -7 and 7 and the sum fits.
    let admits_minus_one = Proposition::LessOrEqual(divisor.clone(), signed(-1));
    let (elaboration, result) = run(vec![signed_remainder(admits_minus_one, Strict::Add, fits)]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    // Unsigned, with no `1 <= b`.
    let program = after(
        u32_type(),
        vec![at_most(1, 7)],
        Strict::Remainder,
        slot(1, u32_type()),
        Strict::Add,
        IntegerValue::Unsigned(MAX - 7),
    );
    let (elaboration, result) = run(vec![program]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
}

/// `return (a - a / b) - extra` over two u32 formals: the inner subtract is
/// in range exactly when `a / b <= a`, and the outer one, for `extra == 1`,
/// only if `a / b < a`.
fn dividend_less_quotient(requires: Vec<Proposition>, extra: Option<u128>) -> Machine {
    let quotient = strict(Strict::Divide, slot(0, u32_type()), slot(1, u32_type()));
    let difference = strict(Strict::Subtract, slot(0, u32_type()), quotient);
    let value = match extra {
        Some(extra) => strict(Strict::Subtract, difference, unsigned(extra)),
        None => difference,
    };
    Machine {
        requires,
        ..machine(vec![u32_type(), u32_type()], vec![returns(value)])
    }
}

#[test]
fn a_quotient_by_a_positive_value_is_at_most_its_nonnegative_dividend() {
    // 1 <= b gives a / b <= a, so a - a / b is in range: a relation between
    // two values, with no bound on either.
    let (elaboration, result) = run(vec![dividend_less_quotient(vec![at_least(2, 1)], None)]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    // The relation is `<=` and no more: a / b == a when b == 1, so one less
    // is not in range.
    let (elaboration, result) = run(vec![dividend_less_quotient(vec![at_least(2, 1)], Some(1))]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
    // Through the dividend's bound it bounds the quotient: signed, with
    // 0 <= a <= 1000 and 1 <= b, a / b <= 1000 exactly.
    let signed = |value: i128| bound(i32_type(), IntegerValue::Signed(value));
    let program = |lowest: i128, addend: i128| {
        after(
            i32_type(),
            vec![
                Proposition::LessOrEqual(signed(lowest), formal(1, i32_type())),
                Proposition::LessOrEqual(formal(1, i32_type()), signed(1000)),
                Proposition::LessOrEqual(signed(1), formal(2, i32_type())),
            ],
            Strict::Divide,
            slot(1, i32_type()),
            Strict::Add,
            IntegerValue::Signed(addend),
        )
    };
    let fits = i128::from(i32::MAX) - 1000;
    let (elaboration, result) = run(vec![program(0, fits)]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    let (elaboration, result) = run(vec![program(0, fits + 1)]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
    // A signed dividend in [-1, 1000] divided by b >= 1 still has quotient in
    // [-1, 1000], so adding `fits` stays in i32 range while `fits + 1` does not.
    let (elaboration, result) = run(vec![program(-1, fits)]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    let (elaboration, result) = run(vec![program(-1, fits + 1)]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
}

#[test]
fn a_quotient_by_a_value_that_may_be_zero_is_not_related_to_its_dividend() {
    for requires in [Vec::new(), vec![at_most(2, 10)]] {
        let (elaboration, result) = run(vec![dividend_less_quotient(requires, None)]);
        assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
    }
}

#[test]
fn a_mask_bounds_its_result_and_an_or_is_bounded_by_both_operands() {
    assert_upper(Vec::new(), Strict::BitwiseAnd, unsigned(15), 15);
    // a <= 8 gives a | 7 <= 15.
    assert_upper(vec![at_most(1, 8)], Strict::BitwiseOr, unsigned(7), 15);
}

#[test]
fn a_shift_by_a_literal_count_scales_the_bound() {
    assert_upper(Vec::new(), Strict::ShiftRight, unsigned(4), MAX >> 4);
    // a <= 25 gives a << 2 <= 100.
    assert_upper(vec![at_most(1, 25)], Strict::ShiftLeft, unsigned(2), 100);
}

#[test]
fn a_shift_by_a_count_a_requirement_fixes_scales_both_bounds() {
    // `25 <= a <= 25 && b == 2` gives `a << b` exactly 100, from the entry
    // requirement on the count, which no result equation fixes: so
    // `local - 100` is exact and `local - 101` is not.
    let count = Proposition::Equal(
        formal(2, u32_type()),
        bound(u32_type(), IntegerValue::Unsigned(2)),
    );
    let program = |subtrahend| {
        after(
            u32_type(),
            vec![at_least(1, 25), at_most(1, 25), count.clone()],
            Strict::ShiftLeft,
            slot(1, u32_type()),
            Strict::Subtract,
            IntegerValue::Unsigned(subtrahend),
        )
    };
    let (elaboration, result) = run(vec![program(100)]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    let (elaboration, result) = run(vec![program(101)]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
}

#[test]
fn a_shift_by_a_bounded_count_takes_the_counts_upper_bound() {
    // a <= 25 and b <= 2 give a << b <= 100.
    assert_upper(
        vec![at_most(1, 25), at_most(2, 2)],
        Strict::ShiftLeft,
        slot(1, u32_type()),
        100,
    );
}

#[test]
fn a_signed_quotient_by_a_negative_literal_reverses_its_bounds() {
    // a in [-10, 20] gives a / -2 in [-10, 5].
    let signed = |value: i128| bound(i32_type(), IntegerValue::Signed(value));
    let requires = || {
        vec![
            Proposition::LessOrEqual(signed(-10), formal(1, i32_type())),
            Proposition::LessOrEqual(formal(1, i32_type()), signed(20)),
        ]
    };
    let program = |second, operand| {
        after(
            i32_type(),
            requires(),
            Strict::Divide,
            literal(i32_type(), IntegerValue::Signed(-2)),
            second,
            IntegerValue::Signed(operand),
        )
    };
    let maximum = i128::from(i32::MAX);
    for (second, fits) in [(Strict::Add, maximum - 5), (Strict::Subtract, maximum - 9)] {
        let (elaboration, result) = run(vec![program(second, fits)]);
        for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
            assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
        }
        let (elaboration, result) = run(vec![program(second, fits + 1)]);
        assert_unproved(verdicts(&elaboration, &result, 1, safety).last().unwrap().1);
    }
}

/// `when <guard> -> <dead>; return <live>` over two u32 formals.
fn branching(requires: Vec<Proposition>, guard: Expression, dead: Expression) -> Machine {
    Machine {
        requires,
        ..machine(
            vec![u32_type(), u32_type()],
            vec![guarded(guard, dead), returns(unsigned(0))],
        )
    }
}

#[test]
fn an_obligation_on_a_branch_its_guard_rules_out_closes_by_contradiction() {
    // requires a >= 10; when a < 5 -> a - 100. Nothing bounds `a` by 100, but
    // no execution reaches the subtraction.
    let dead = || strict(Strict::Subtract, slot(0, u32_type()), unsigned(100));
    let guard = |limit| compare(Strict::Less, slot(0, u32_type()), unsigned(limit));
    let (elaboration, result) = run(vec![branching(vec![at_least(1, 10)], guard(5), dead())]);
    let (obligation, verdict) = verdicts(&elaboration, &result, 1, safety)[0];
    assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    // `a < 11` leaves `a == 10` reachable, where the subtraction underflows.
    let (elaboration, result) = run(vec![branching(vec![at_least(1, 10)], guard(11), dead())]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety)[0].1);
    // Without the requirement the branch is reachable.
    let (elaboration, result) = run(vec![branching(Vec::new(), guard(5), dead())]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety)[0].1);
}

#[test]
fn an_order_between_two_values_rules_out_the_guard_that_contradicts_it() {
    // requires a <= b; when b < a -> a - 100. Chaining the two orders gives
    // only `b < b`, which no kernel rule calls false without a literal. The
    // guard's own value does it: the arm knows `c == true`, and `c == false`
    // denotes `a <= b`, which is known, so `true == false` follows.
    let dead = || strict(Strict::Subtract, slot(0, u32_type()), unsigned(100));
    let guard = |operation| compare(operation, slot(1, u32_type()), slot(0, u32_type()));
    for (strict_requirement, operation) in [
        (false, Strict::Less),
        // `a < b` proves the negation `a <= b` of `b < a` by weakening.
        (true, Strict::Less),
        (true, Strict::LessOrEqual),
    ] {
        let requires = vec![relate(strict_requirement, 1, 2)];
        let (elaboration, result) = run(vec![branching(requires, guard(operation), dead())]);
        let (obligation, verdict) = verdicts(&elaboration, &result, 1, safety)[0];
        // Every step is a rule the mathematical core derives.
        assert_kernel_checked(&elaboration, 1, obligation, certificate(verdict));
    }
}

#[test]
fn a_guard_that_an_order_between_two_values_admits_leaves_its_arm_owing() {
    let dead = || strict(Strict::Subtract, slot(0, u32_type()), unsigned(100));
    let guard = |operation| compare(operation, slot(1, u32_type()), slot(0, u32_type()));
    for (requires, operation) in [
        // `a <= b` and `b <= a` hold together when the two are equal.
        (vec![relate(false, 1, 2)], Strict::LessOrEqual),
        // An order the other way agrees with `b < a`.
        (vec![relate(false, 2, 1)], Strict::Less),
        // With no requirement nothing contradicts it.
        (Vec::new(), Strict::Less),
    ] {
        let (elaboration, result) = run(vec![branching(requires, guard(operation), dead())]);
        assert_unproved(verdicts(&elaboration, &result, 1, safety)[0].1);
    }
}

fn sized(sign: IntegerSign, bits: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(sign, bits).unwrap())
}

fn cast(operand: Expression, target: ScalarType) -> Expression {
    expression(ExpressionKind::Cast(Box::new(operand)), Some(target))
}

/// `return (a as target) + addend`, over one formal of type `from`.
fn after_a_cast(
    from: ScalarType,
    requires: Vec<Proposition>,
    target: ScalarType,
    addend: IntegerValue,
) -> Machine {
    Machine {
        requires,
        result: target,
        ..machine(
            vec![from],
            vec![returns(strict(
                Strict::Add,
                cast(slot(0, from), target),
                literal(target, addend),
            ))],
        )
    }
}

#[test]
fn a_widening_cast_keeps_its_operands_bounds_in_the_wider_carrier() {
    // a: u8 gives (a as u32) <= 255: no obligation of its own, and the add
    // fits exactly up to MAX - 255.
    let u8_type = sized(IntegerSign::Unsigned, 8);
    let program = |addend| after_a_cast(u8_type, Vec::new(), u32_type(), addend);
    let (elaboration, result) = run(vec![program(IntegerValue::Unsigned(MAX - 255))]);
    let all = verdicts(&elaboration, &result, 1, safety);
    assert_eq!(all.len(), 1, "a widening owes nothing");
    assert_kernel_accepted(&elaboration, 1, all[0].0, certificate(all[0].1));
    let (elaboration, result) = run(vec![program(IntegerValue::Unsigned(MAX - 254))]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety)[0].1);
}

#[test]
fn a_narrowing_cast_owes_representability_and_carries_the_bound_across() {
    // requires a <= 200; (a as u8) + 55 fits u8 only because the cast's
    // result is still at most 200.
    let u8_type = sized(IntegerSign::Unsigned, 8);
    let program = |limit, addend| {
        after_a_cast(
            u32_type(),
            vec![at_most(1, limit)],
            u8_type,
            IntegerValue::Unsigned(addend),
        )
    };
    let (elaboration, result) = run(vec![program(200, 55)]);
    let all = verdicts(&elaboration, &result, 1, safety);
    assert_eq!(all.len(), 2, "the cast and the add each owe one");
    for (obligation, verdict) in all {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    // One more and the add can leave u8.
    let (elaboration, result) = run(vec![program(200, 56)]);
    let all = verdicts(&elaboration, &result, 1, safety);
    assert!(all[0].1.is_ok(), "the cast itself still fits");
    assert_unproved(all[1].1);
    // 256 is not a u8: the cast itself is unproved.
    let (elaboration, result) = run(vec![program(256, 0)]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety)[0].1);
}

#[test]
fn a_cast_across_signs_needs_the_missing_side_only() {
    // a: i32 as u32 needs 0 <= a; a: u32 as i32 needs a <= i32::MAX.
    let signed = |value: i128| bound(i32_type(), IntegerValue::Signed(value));
    let to_unsigned =
        |requires| after_a_cast(i32_type(), requires, u32_type(), IntegerValue::Unsigned(0));
    let (elaboration, result) = run(vec![to_unsigned(vec![Proposition::LessOrEqual(
        signed(0),
        formal(1, i32_type()),
    )])]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    let (elaboration, result) = run(vec![to_unsigned(Vec::new())]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety)[0].1);

    let to_signed =
        |requires| after_a_cast(u32_type(), requires, i32_type(), IntegerValue::Signed(0));
    let (elaboration, result) = run(vec![to_signed(vec![at_most(1, i32::MAX as u128)])]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    let (elaboration, result) = run(vec![to_signed(Vec::new())]);
    assert_unproved(verdicts(&elaboration, &result, 1, safety)[0].1);
}

#[test]
fn a_signed_remainder_by_a_divisor_its_bounds_fix_is_below_that_divisor() {
    // `a % b` with `0 <= a <= 100` and `16 <= b <= 16`: no result equation
    // states `b == 16`, so the bound comes from the remainder by the literal
    // spelled in place, carried through `b == 16` as proved from the bounds.
    let signed = |value: i128| bound(i32_type(), IntegerValue::Signed(value));
    let program = |addend: i128| {
        after(
            i32_type(),
            vec![
                Proposition::LessOrEqual(signed(0), formal(1, i32_type())),
                Proposition::LessOrEqual(formal(1, i32_type()), signed(100)),
                Proposition::LessOrEqual(signed(16), formal(2, i32_type())),
                Proposition::LessOrEqual(formal(2, i32_type()), signed(16)),
            ],
            Strict::Remainder,
            slot(1, i32_type()),
            Strict::Add,
            IntegerValue::Signed(addend),
        )
    };
    let top = i128::from(i32::MAX);
    let (elaboration, result) = run(vec![program(top - 15)]);
    for (obligation, verdict) in verdicts(&elaboration, &result, 1, safety) {
        assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
    }
    // One more would need the remainder to be at most 14.
    let (elaboration, result) = run(vec![program(top - 14)]);
    let verdicts = verdicts(&elaboration, &result, 1, safety);
    assert_unproved(verdicts.last().unwrap().1);
}

/// `a < b` gives `a + 1 <= b` with no literal bound on either value, as a
/// loop advancing a position below a length needs. The discreteness step is
/// the kernel's; `p <= n` leaves `n - (p + 1)` unproved when `p == n`.
#[test]
fn one_more_than_a_value_below_another_is_at_most_that_value() {
    let judged = |requires: &str| {
        let program = crate::tests::boundary_calls::typed(&format!(
            "machine entry(n: u64, p: u64) -> u64 requires {requires} {{ n - (p + 1) }}"
        ));
        let entry = crate::tests::boundary_calls::entry(&program);
        crate::tests::judge(crate::lowering::elaborate_closure(&program, entry)).unwrap()
    };
    let accepted = judged("p < n");
    assert!(
        matches!(accepted, crate::tests::RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let refused = judged("p <= n");
    assert!(
        matches!(refused, crate::tests::RouteVerdict::Rejected { .. }),
        "{refused:?}"
    );
}

#[test]
fn an_exact_polynomial_multiple_has_zero_remainder_and_refuses_odd_twins() {
    use crate::tests::build_purpose::judge_build;
    for (name, positive, negative) in [
        (
            "local",
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/local/main.omg"
            ),
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/invalid_local/main.omg"
            ),
        ),
        (
            "field",
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/field/main.omg"
            ),
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/invalid_field/main.omg"
            ),
        ),
        (
            "parameter",
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/parameter/main.omg"
            ),
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/invalid_parameter/main.omg"
            ),
        ),
        (
            "match_join",
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/match_join/main.omg"
            ),
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/invalid_match_join/main.omg"
            ),
        ),
        (
            "const_name",
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/const_name/main.omg"
            ),
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/invalid_const_name/main.omg"
            ),
        ),
        (
            "other_state",
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/other_state/main.omg"
            ),
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/invalid_other_state/main.omg"
            ),
        ),
        (
            "other_machine",
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/other_machine/main.omg"
            ),
            include_str!(
                "../../../../../../../../../samples/spec/language/integer_multiple_remainder/invalid_other_machine/main.omg"
            ),
        ),
    ] {
        let accepted = judge_build(&format!(
            "{positive}\nmachine build_entry() crashes? Trap {{ main(); }}\n"
        ))
        .unwrap();
        assert!(
            matches!(accepted, crate::tests::RouteVerdict::Accepted(_)),
            "{name} positive failed: {accepted:?}"
        );
        let rejected = judge_build(&format!(
            "{negative}\nmachine build_entry() crashes? Trap {{ main(); }}\n"
        ))
        .unwrap();
        assert!(
            matches!(rejected, crate::tests::RouteVerdict::Rejected { .. }),
            "{name} negative twin was not rejected: {rejected:?}"
        );
    }

    // Signed negative/positive multiples also have remainder zero, while
    // signed divisor `-1` and wrapping multiples are rejected.
    let signed_even = judge_build(
        r#"
data MultipleOfThree requires value % 3 == 0 { value: i16; }
machine build_entry(step: i32) requires step >= -100 && step <= 100 {
    let scaled: i16 = (step * 3 - 6) as i16;
    let _: MultipleOfThree = MultipleOfThree { value: scaled };
}
"#,
    )
    .unwrap();
    assert!(
        matches!(signed_even, crate::tests::RouteVerdict::Accepted(_)),
        "{signed_even:?}"
    );
    let signed_bad = judge_build(
        r#"
data NotMultiple requires value % 3 == 0 { value: i16; }
machine build_entry(step: i32) requires step >= -100 && step <= 100 {
    let scaled: i16 = (step * 3 - 5) as i16;
    let _: NotMultiple = NotMultiple { value: scaled };
}
"#,
    )
    .unwrap();
    assert!(
        matches!(signed_bad, crate::tests::RouteVerdict::Rejected { .. }),
        "{signed_bad:?}"
    );
}

#[test]
fn a_positive_gap_and_quotient_certify_an_interior_probe() {
    let source = "machine probe(lower: u64, upper: u64, divisor: u64) -> u64
        requires lower < upper && divisor > 1
        ensures lower <= result && result < upper
        { lower + (upper - lower) / divisor }
        machine advance(lower: u64, upper: u64, step: u64) -> u64
        requires lower < upper && step < upper - lower
        ensures result <= upper
        { let middle: u64 = lower + step; middle + 1 }
        machine read(data: @[u64], lower: u64, upper: u64, step: u64) -> u64
        requires lower < upper && upper <= data.length && step < upper - lower
        { let middle: u64 = lower + step; data[middle] }";
    let checked = match crate::tests::entryless::judged(source, false) {
        RouteVerdict::Accepted(checked) => checked,
        verdict => panic!("the probe must stay inside the open upper bound: {verdict:?}"),
    };
    let mut source = checked.elaboration.clone();
    let mut activity = crate::ProofSearchActivity::default();
    let mut replay = crate::prepare_replay(&mut source, &mut activity).unwrap();
    let mut proofs = 0;
    for (machine, discharge) in checked.discharge.machines.iter() {
        for (id, verdict) in discharge.verdicts.iter() {
            if let Ok(Discharged::Certificate(evidence)) = verdict {
                crate::reverify(
                    &mut replay,
                    machine,
                    id,
                    &evidence.certificate,
                    &mut activity,
                )
                .unwrap();
                proofs += 1;
            }
        }
    }
    assert!(proofs > 0);
}

#[test]
fn a_unit_divisor_can_hit_the_exclusive_end_of_a_slice() {
    let body = "machine read(data: @[u64], base: u64) -> u64
        requires base < data.length
        { let position: u64 = base + (data.length - base) / 1; data[position] }";
    let RouteVerdict::Rejected { unproved, .. } = crate::tests::entryless::judged(body, false)
    else {
        panic!("division by one lands at the end of the slice");
    };
    assert!(!unproved.is_empty());
    assert!(
        unproved.iter().all(|row| {
            matches!(row.kind, ObligationKind::CollectionRequirement { .. })
                && row.statement.contains("cannot prove operation safety")
        }),
        "{unproved:?}"
    );
}

#[test]
fn signed_and_narrow_slice_indices_prove_nonnegativity_and_bounds() {
    let valid = r#"
machine read_signed(items: @[u64], index: i32) -> u64
requires 0 <= index && index < items.length
{
    items[index]
}
machine read_narrow(items: @[u64], index: u16) -> u64
requires index < items.length
{
    items[index]
}
"#;
    let checked = match crate::tests::entryless::judged(valid, false) {
        RouteVerdict::Accepted(checked) => checked,
        verdict => panic!("bounded signed and narrow slice indices must accept: {verdict:?}"),
    };
    let mut source = checked.elaboration.clone();
    let mut activity = crate::ProofSearchActivity::default();
    let mut replay = crate::prepare_replay(&mut source, &mut activity).unwrap();
    for (machine, discharge) in checked.discharge.machines.iter() {
        for (id, verdict) in discharge.verdicts.iter() {
            if let Ok(Discharged::Certificate(evidence)) = verdict {
                crate::reverify(
                    &mut replay,
                    machine,
                    id,
                    &evidence.certificate,
                    &mut activity,
                )
                .unwrap();
            }
        }
    }

    let missing_lower = "machine read_signed(items: @[u64], index: i32) -> u64
        requires index < items.length
        { items[index] }";
    let RouteVerdict::Rejected { unproved, .. } =
        crate::tests::entryless::judged(missing_lower, false)
    else {
        panic!("signed slice index without nonnegativity must reject");
    };
    assert!(
        unproved
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. })),
        "missing lower bound must reject at exact conversion safety: {unproved:?}"
    );

    let missing_upper = "machine read_signed(items: @[u64], index: i32) -> u64
        requires 0 <= index && index <= items.length
        { items[index] }";
    let RouteVerdict::Rejected { unproved, .. } =
        crate::tests::entryless::judged(missing_upper, false)
    else {
        panic!("signed slice index at exclusive upper bound must reject");
    };
    assert!(
        unproved
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::CollectionRequirement { .. })),
        "out-of-bounds signed index must reject at collection requirement: {unproved:?}"
    );
}

#[test]
fn signed_range_endpoints_and_peer_arithmetic_hints_enforce_bounds_without_widening() {
    let valid = r#"
machine window_from_expr<'a>(items: @'a [u64; 4], index: i64) -> @'a [u64]
requires index == 0
ensures result.length == 2
{
    @items[0..index + 2]
}
machine window_ordered<'a>(items: @'a [u64], start: i32, end: i64) -> @'a [u64]
requires 0 <= start && start <= end && end <= items.length
{
    @items[start..end]
}
machine window_inclusive<'a>(items: @'a [u64], last: i32) -> @'a [u64]
requires 0 <= last && last < items.length
{
    @items[0..=last]
}
"#;
    match crate::tests::entryless::judged(valid, false) {
        RouteVerdict::Accepted(_) => {}
        verdict => panic!("bounded signed range windows must accept: {verdict:?}"),
    }

    let negative_start = "machine bad<'a>(items: @'a [u64], start: i32) -> @'a [u64]
        requires items.length == 4 && start <= 2
        { @items[start..2] }";
    assert!(
        matches!(
            crate::tests::entryless::judged(negative_start, false),
            RouteVerdict::Rejected { .. }
        ),
        "signed range start without nonnegativity must reject"
    );

    let negative_inclusive_end = "machine bad<'a>(items: @'a [u64], last: i32) -> @'a [u64]
        requires items.length == 4 && last < 4
        { @items[0..=last] }";
    assert!(
        matches!(
            crate::tests::entryless::judged(negative_inclusive_end, false),
            RouteVerdict::Rejected { .. }
        ),
        "signed inclusive range end without nonnegativity must reject"
    );

    let no_implicit_widening = "machine build_entry(index: i64) -> u64 requires index == 0 {
        let out: u64 = index + 2;
        out
    }";
    match crate::tests::build_purpose::judge_build(no_implicit_widening) {
        Ok(RouteVerdict::Accepted(_)) => {
            panic!("peer-preferred arithmetic hint must not widen `index + 2` from i64 to u64")
        }
        Ok(RouteVerdict::FallBack(refusal))
        | Err(crate::CompilationRefusal::Elaboration(refusal)) => {
            assert!(
                !refusal
                    .detail
                    .contains("integer arithmetic operand types differ"),
                "`index + 2` must land `2` in peer carrier i64 before refusing assignment to u64: {refusal:?}"
            );
        }
        Ok(RouteVerdict::Rejected { .. }) | Err(_) => {}
        other => panic!("expected refusal or rejection for i64 -> u64 assignment: {other:?}"),
    }
}
