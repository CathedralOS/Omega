//! Arithmetic values survive a join only through checked arrival predicates.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

const SOURCE: &str = include_str!(
    "../../../../../../../../../../../tests/fixtures/contracts/pass/contradictory_match_predecessor_join_exit/main.omg"
);

#[test]
fn an_arithmetic_match_arm_reaches_the_join_after_the_other_arm_is_ruled_out() {
    // Keep the fixture bytes intact. The test entry only selects its existing
    // main as a source-level compilation; ordinary Build/native proof is separate.
    let source = format!("{SOURCE}\nmachine build_entry() crashes? Trap {{ main(); }}\n");
    let verdict = judge_build(&source).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

fn assert_join_subtraction_refused(source: &str) {
    let source = format!("{source}\nmachine build_entry() crashes? Trap {{ main(); }}\n");
    let verdict = judge_build(&source).unwrap();
    let RouteVerdict::Rejected { unproved, .. } = verdict else {
        panic!("{verdict:?}");
    };
    assert!(
        unproved.iter().any(|row| {
            matches!(row.kind, ObligationKind::OperationSafety { .. })
                && row.cause == UnprovedCause::NoDerivation
                && row
                    .statement
                    .contains("machine `pick` state `entry` return value")
        }),
        "{unproved:?}"
    );
}

#[test]
fn picking_the_larger_alignment_requires_both_arms_to_respect_the_upper_bound() {
    let source = r#"
machine pick(left: u64, right: u64) -> u64
requires left >= 1 && left <= 16 && right >= 1 && right <= 16
ensures result >= 1 && result <= 16
{
    match left > right { true -> left, _ -> right }
}
"#;
    let positive = crate::tests::entryless::judged(source, false);
    assert!(
        matches!(positive, RouteVerdict::Accepted(_)),
        "{positive:?}"
    );
    let negative =
        crate::tests::entryless::judged(&source.replace("right <= 16", "right <= 17"), false);
    assert!(
        matches!(negative, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. })
            && row.statement.contains("exit from pick"))),
        "{negative:?}"
    );
}

#[test]
fn a_reachable_unsafe_predecessor_cannot_borrow_the_other_arms_arithmetic_value() {
    // The zero-valued arm is now reachable. Its actual arrival still owes
    // the post-join subtraction; the other arm cannot establish its bound.
    let source = SOURCE.replace("count >= 10", "count >= 0");
    assert_join_subtraction_refused(&source);
}

#[test]
fn overwriting_the_join_result_does_not_retain_its_previous_arithmetic_bound() {
    let source = SOURCE
        .replace("let chosen: u64", "mutable chosen: u64")
        .replace(
            "    chosen - 100u64",
            "    chosen = 0u64;\n    chosen - 100u64",
        );
    assert_join_subtraction_refused(&source);
}

/// `choose` returns `body`, under `requires true` so no caller's actual can
/// fix `x`, and promises `result <= bound`.
fn masked_choice(body: &str, bound: u64) -> RouteVerdict {
    let source = format!(
        "machine choose(x: u64, flag: bool) -> u64\nrequires true\n\
         ensures result <= {bound}u64\n{{\n{body}\n}}\n\
         machine build_entry() crashes? Trap {{ let chosen: u64 = choose(build_x(), true); }}\n\
         machine build_x() -> u64 {{ 466u64 }}\n"
    );
    judge_build(&source).unwrap()
}

/// The false promise stays unproved. Whether that is a rejection or an
/// `Incomplete` verdict is the goal-form reading of `prove/reach.rs`, which
/// a mask outside a join reaches as an operation the rules do not bound.
fn assert_ensures_unproved(verdict: RouteVerdict) {
    let unproved = match verdict {
        RouteVerdict::Rejected { unproved, .. } => unproved,
        RouteVerdict::Incomplete(undecided) => undecided,
        other => panic!("{other:?}"),
    };
    assert!(
        unproved.iter().any(|row| row
            .statement
            .contains("ensures contract for exit from choose")),
        "{unproved:?}"
    );
}

/// A guard over a call result, written with `&&`, which lowers to a join.
/// `subtrahend` is what the taken edge subtracts from the guarded value.
fn guarded_call_result(subtrahend: u64) -> String {
    format!(
        "public machine helper(val: u64) -> u64 {{ val }}
machine main() {{
    let s: u64 = helper(25u64);
    transition s >= 100u64 && s <= 200u64 {{
        true -> done(s - {subtrahend}u64),
        _ -> other()
    }}
    machine done(d: u64) {{}}
    machine other() {{}}
}}
machine build_entry() crashes? Trap {{ main(); }}
"
    )
}

#[test]
fn a_row_join_keeps_each_captured_boolean_call_result() {
    let source = r#"
machine take(bit: @mutable bool) -> bool {
    let saved: bool = $bit;
    $bit = false;
    saved
}
machine build_entry(bit: @mutable bool) -> u64 {
    transition (take(bit), take(bit)) {
        (true, true) -> answer(1u64),
        (true, false) if $bit -> answer(1u64),
        (true, false) -> answer(2u64),
        (false, true) -> answer(3u64),
        (false, false) -> answer(4u64),
    }
    machine answer(value: u64) -> u64 { value }
}
"#;
    let result = judge_build(source).unwrap();
    assert!(matches!(result, RouteVerdict::Accepted(_)), "{result:?}");
}

#[test]
fn a_guard_over_a_dominating_call_result_crosses_the_join() {
    // `s` is defined before the branch, so every arrival at the `&&` join
    // sees the same `s`. Before the join's scope admitted dominating values
    // its predicate fell to `Truth`, and `s - 100` was refused.
    let verdict = judge_build(&guarded_call_result(100)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn a_guard_over_a_call_result_still_proves_only_what_it_says() {
    let verdict = judge_build(&guarded_call_result(101)).unwrap();
    let RouteVerdict::Rejected { unproved, .. } = verdict else {
        panic!("`s >= 100` cannot pay for `s - 101`: {verdict:?}");
    };
    assert!(
        unproved.iter().any(|row| {
            matches!(row.kind, ObligationKind::OperationSafety { .. })
                && row.statement.contains("machine `main`")
        }),
        "{unproved:?}"
    );
}

#[test]
fn a_match_arms_masked_narrowing_keeps_its_bound_across_the_join() {
    // Each arm's bound comes from its own result equations (the mask, then
    // the casts); the join parameter only has those arms as unfolded
    // alternatives, so the arms' ranges must cross the join with them.
    let arms = |mask: u64, other: &str| {
        format!("match flag {{ true -> (x & {mask}u64) as u8 as u64, false -> {other}, }}")
    };
    for other in ["(x & 15u64) as u8 as u64", "x & 15u64", "3u64"] {
        let verdict = masked_choice(&arms(32, other), 32);
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{other}: {verdict:?}"
        );
        // `x & 32` may be 32 itself.
        assert_ensures_unproved(masked_choice(&arms(32, other), 31));
    }
    // The mask alone, without casts, crosses the same way.
    let verdict = masked_choice("match flag { true -> x & 32u64, false -> x & 15u64, }", 32);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    assert_ensures_unproved(masked_choice(
        "match flag { true -> x & 32u64, false -> x & 48u64, }",
        32,
    ));
}

#[test]
fn a_returned_masked_narrowing_is_summarized_by_its_bound() {
    // The summary's equation `result == (x & 32) as u8 as u64` casts a
    // term that is not a value, which has no canonical formation condition;
    // it is left out and the returned range is still proposed and proved.
    let verdict = masked_choice("(x & 32u64) as u8 as u64", 32);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    assert_ensures_unproved(masked_choice("(x & 32u64) as u8 as u64", 31));
}

#[test]
fn a_padding_match_keeps_its_strict_bound() {
    // Test the library's exact arithmetic. Zero and the calculated padding
    // must each be strictly below the same alignment.
    const SOURCE: &str = r#"
machine c_abi_padding(offset: u64, alignment: u64) -> u64
reaches none
requires alignment >= 1 && alignment <= 16
ensures result < alignment
{
    let remainder: u64 = offset % alignment;
    match remainder == 0 { true -> 0u64, _ -> alignment - remainder }
}
"#;
    let verdict = crate::tests::entryless::judged(SOURCE, false);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Returning alignment itself on the zero arm breaks the strict bound.
    let source = SOURCE.replace("true -> 0u64", "true -> alignment");
    let verdict = crate::tests::entryless::judged(&source, false);
    let RouteVerdict::Rejected { unproved, .. } = verdict else {
        panic!("{verdict:?}");
    };
    assert!(
        unproved.iter().any(|row| {
            matches!(row.kind, ObligationKind::NormalGuarantee { .. })
                && row.statement.contains("exit from c_abi_padding")
        }),
        "{unproved:?}"
    );
}

#[test]
fn a_join_keeps_the_strict_progress_of_an_addition() {
    const SOURCE: &str = r#"
machine choose(base: u64, increase: u64, fallback: u64, add: bool) -> u64
requires base <= 16 && increase >= 1 && increase <= 16 && fallback > base
ensures result > base
{ match add { true -> base + increase, _ -> fallback } }
"#;
    let verdict = crate::tests::entryless::judged(SOURCE, false);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    assert_ensures_unproved(crate::tests::entryless::judged(
        &SOURCE.replace("_ -> fallback", "_ -> base"),
        false,
    ));
}

#[test]
fn a_nonzero_computed_signed_difference_can_still_be_negative() {
    const SOURCE: &str = r#"
machine choose(offset: i64, limit: i64) -> i64
requires offset >= -4 && offset <= 4 && limit >= 1 && limit <= 16
ensures result < limit
{
    let delta: i64 = offset + 1;
    match delta == 0 { true -> 0i64, _ -> limit - delta }
}
"#;
    assert_ensures_unproved(crate::tests::entryless::judged(SOURCE, false));
}

#[test]
fn a_value_defined_in_one_arm_does_not_enter_the_join_scope() {
    // `s` is the join's own parameter here, chosen per arm; neither arm's
    // call result dominates the join, so neither arm's bound survives it.
    let source = "public machine helper(val: u64) -> u64 { val }
public machine pick(flag: bool) -> u64 {
    let s: u64 = match flag {
        true -> helper(150u64),
        false -> helper(5u64)
    };
    s - 100u64
}
machine main() { let r: u64 = pick(true); }
";
    assert_join_subtraction_refused(source);
}

#[test]
fn shift_count_literals_retain_their_own_integer_carrier() {
    for (body, expected) in [
        (
            "let value: i64 = 0i64 - 1i64; value >> 63u64",
            semantic_vocabulary::IntegerValue::Signed(-1),
        ),
        (
            "let value: u64 = 1u64; value << 3u8",
            semantic_vocabulary::IntegerValue::Unsigned(8),
        ),
    ] {
        let result_type = if matches!(expected, semantic_vocabulary::IntegerValue::Signed(_)) {
            "i64"
        } else {
            "u64"
        };
        let source = format!("machine build_entry() -> {result_type} {{ {body} }}");
        let positive = judge_build(&source).unwrap();
        let RouteVerdict::Accepted(accepted) = positive else {
            panic!("{positive:?}")
        };
        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        let status = instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(100))
            .unwrap();
        assert!(
            matches!(status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer { value, .. }
                )
            ) if value == expected),
            "{status:?}"
        );
    }
    let negative =
        judge_build("machine build_entry() -> u64 { let value: u64 = 1u64; value << 64u8 }")
            .unwrap();
    assert!(
        matches!(negative, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|proof| matches!(proof.kind, ObligationKind::OperationSafety { .. }))),
        "{negative:?}"
    );
}

#[test]
fn nested_conjunction_and_disjunction_guards_refute_untaken_boolean_join_arms() {
    const SOURCE: &str = r#"
public machine check(word: u64, size: u64, align: u64) -> u64 {
    transition word < 6u64 && ((size == 4u64 && align == 4u64) || (size == 8u64 && align == 8u64)) {
        true -> place(word, size, align),
        _ -> 7u64
    }
    machine place(word: u64, size: u64, align: u64) -> u64
    requires word < 6u64
    {
        transition (size == 4u64 || size == 8u64) && align == size {
            true -> finish(word),
            _ -> 7u64
        }
    }
    machine finish(word: u64) -> u64 { word }
}
machine build_entry() { let v: u64 = check(3u64, 8u64, 8u64); }
"#;
    let verdict = judge_build(SOURCE).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let invalid = SOURCE.replace("transition word < 6u64", "transition word <= 6u64");
    let verdict = judge_build(&invalid).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{verdict:?}"
    );
}

#[test]
fn bare_subject_bindings_return_the_dispatch_value() {
    for body in [
        "match next(counter) { observed -> observed }",
        "transition next(counter) { observed -> observed }",
        "match next(counter) { _ -> 37u32 }",
    ] {
        let source = format!(
            r#"data Counter {{ value: u32; }}
machine next(counter: @mutable Counter) -> u32 requires counter.value < 2 {{
    counter.value = counter.value + 1;
    37u32
}}
machine take(counter: @mutable Counter) -> u32 requires counter.value < 2 {{ {body} }}
machine build_entry() -> u32 {{
    mutable counter: Counter;
    let observed: u32 = take(@mutable counter);
    match counter.value == 1 {{ true -> observed, false -> 0u32 }}
}}"#
        );
        let verdict = judge_build(&source).unwrap();
        let RouteVerdict::Accepted(accepted) = verdict else {
            panic!("{source}: {verdict:?}");
        };
        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        let status = instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
            .unwrap();
        assert!(
            matches!(
                status,
                terminal_interpreter::TerminalExecutionStatus::Complete(
                    terminal_interpreter::TerminalExecutionResult::Scalar(
                        terminal_interpreter::TerminalScalarValue::Integer {
                            value: semantic_vocabulary::IntegerValue::Unsigned(37),
                            ..
                        }
                    )
                )
            ),
            "{source}: {status:?}"
        );
    }
}

#[test]
fn short_circuit_results_satisfy_their_boolean_contracts() {
    for op in ["&&", "||"] {
        let source = format!(
            "public machine evaluate(a: bool, b: bool) -> bool
            ensures result == (a {op} b) {{ a {op} b }}"
        );
        let accepted = crate::tests::entryless::judged(&source, false);
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{accepted:?}"
        );
        for wrong in [
            source.replace("ensures result ==", "ensures result !="),
            source.replace(&format!("{{ a {op} b }}"), "{ a }"),
        ] {
            let refused = crate::tests::entryless::judged(&wrong, false);
            let failures = match refused {
                RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved) => {
                    unproved
                }
                verdict => panic!("expected refusal of the opposite result: {verdict:?}"),
            };
            assert!(failures.iter().any(|failure| matches!(
                failure.kind,
                ObligationKind::NormalGuarantee { .. }
            )
                && failure.statement.contains("exit from evaluate")));
        }
    }
}

#[test]
fn bitwise_and_mask_bounds_survive_joins_and_reject_violated_verify_masked() {
    // 1. Unsigned runtime mask `x & mask` across a match join retains both
    // `0 <= result <= mask` and `result <= x`, including tightening against
    // whichever operand has the smaller upper bound.
    let runtime_mask = r#"
machine verify_masked(value: u64) -> u64
requires value <= 63u64
{
    63u64 - value
}
machine masked_join(x: u64, mask: u64, flag: bool) -> u64
requires mask <= 63u64
{
    let chosen: u64 = match flag {
        true -> x & mask,
        false -> x & 31u64,
    };
    verify_masked(chosen)
}
machine build_entry() -> u64 { masked_join(116u64, 63u64, true) }
"#;
    let verdict = judge_build(runtime_mask).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Tightening via `x` when `x <= 40` and `mask <= 63`.
    let tighter_lhs = r#"
machine verify_masked(value: u64) -> u64
requires value <= 40u64
{
    40u64 - value
}
machine masked_join(x: u64, mask: u64, flag: bool) -> u64
requires x <= 40u64 && mask <= 63u64
{
    let chosen: u64 = match flag {
        true -> x & mask,
        false -> x & 31u64,
    };
    verify_masked(chosen)
}
machine build_entry() -> u64 { masked_join(25u64, 63u64, true) }
"#;
    let verdict = judge_build(tighter_lhs).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Relational order `(x & mask) <= mask` across a join without a literal bound.
    let relational = r#"
machine masked_below_mask(x: u64, mask: u64, flag: bool) -> u64
requires true
ensures result <= mask
{
    match flag {
        true -> x & mask,
        false -> mask & x,
    }
}
"#;
    let verdict = crate::tests::entryless::judged(relational, false);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Negative twin: widening `mask <= 64u64` allows `chosen == 64`, violating
    // `verify_masked`'s `value <= 63u64`.
    let too_wide = runtime_mask.replace("requires mask <= 63u64", "requires mask <= 64u64");
    let verdict = judge_build(&too_wide).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })
                && row.statement.contains("verify_masked"))),
        "expected Rejected at verify_masked, got: {verdict:?}"
    );

    // Signed nonnegative literal mask across a join establishes `0 <= chosen <= 63`.
    let signed_mask = r#"
machine verify_masked(value: i64) -> i64
requires value >= 0i64 && value <= 63i64
{
    63i64 - value
}
machine masked_join(x: i64, flag: bool) -> i64
requires true
{
    let chosen: i64 = match flag {
        true -> x & 63i64,
        false -> x & 31i64,
    };
    verify_masked(chosen)
}
machine build_entry() -> i64 { masked_join(-5i64, true) }
"#;
    let verdict = judge_build(signed_mask).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Negative twin for signed mask: `x & 64i64` can reach 64 > 63.
    let signed_too_wide = signed_mask.replace("x & 63i64", "x & 64i64");
    let verdict = judge_build(&signed_too_wide).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })
                && row.statement.contains("verify_masked"))),
        "expected Rejected for signed mask 64, got: {verdict:?}"
    );

    // Exercise the `unsigned_64bit_bitwise_and_mask_bound` `verify_masked`
    // positive places and all four invalid twins repaired in #3429.
    for (name, positive_sample) in [
        (
            "local",
            include_str!(
                "../../../../../../../../../../../samples/spec/language/unsigned_64bit_bitwise_and_mask_bound/local/main.omg"
            ),
        ),
        (
            "field",
            include_str!(
                "../../../../../../../../../../../samples/spec/language/unsigned_64bit_bitwise_and_mask_bound/field/main.omg"
            ),
        ),
        (
            "call_result",
            include_str!(
                "../../../../../../../../../../../samples/spec/language/unsigned_64bit_bitwise_and_mask_bound/call_result/main.omg"
            ),
        ),
        (
            "match_join",
            include_str!(
                "../../../../../../../../../../../samples/spec/language/unsigned_64bit_bitwise_and_mask_bound/match_join/main.omg"
            ),
        ),
    ] {
        let positive = judge_build(&format!(
            "{positive_sample}\nmachine build_entry() crashes? Trap {{ main(); }}\n"
        ))
        .unwrap();
        assert!(
            matches!(positive, RouteVerdict::Accepted(_)),
            "{name}: {positive:?}"
        );
    }

    for (name, invalid_sample) in [
        (
            "invalid_local",
            include_str!(
                "../../../../../../../../../../../samples/spec/language/unsigned_64bit_bitwise_and_mask_bound/invalid_local/main.omg"
            ),
        ),
        (
            "invalid_field",
            include_str!(
                "../../../../../../../../../../../samples/spec/language/unsigned_64bit_bitwise_and_mask_bound/invalid_field/main.omg"
            ),
        ),
        (
            "invalid_call_result",
            include_str!(
                "../../../../../../../../../../../samples/spec/language/unsigned_64bit_bitwise_and_mask_bound/invalid_call_result/main.omg"
            ),
        ),
        (
            "invalid_match_join",
            include_str!(
                "../../../../../../../../../../../samples/spec/language/unsigned_64bit_bitwise_and_mask_bound/invalid_match_join/main.omg"
            ),
        ),
    ] {
        let invalid = judge_build(&format!(
            "{invalid_sample}\nmachine build_entry() crashes? Trap {{ main(); }}\n"
        ))
        .unwrap();
        assert!(
            matches!(invalid, RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })
                    && row.statement.contains("verify_masked"))),
            "expected Rejected at verify_masked for {name}, got: {invalid:?}"
        );
    }
}

#[test]
fn a_membership_guard_on_an_indexed_byte_reaches_only_its_selected_arm() {
    let source = r#"
domain u8::Marker requires self == 65;
data Input { bytes: [u8; 16]; position: u64; }
machine consume(value: u8 in Marker) -> u8 { value as -Marker }
machine guarded(input: @mutable Input) -> u8 requires input.position < 16 {
    let byte: u8 = input.bytes[input.position];
    transition byte in Marker {
        true -> consume(byte as +Marker),
        _ -> 0
    }
}
"#;
    let positive = crate::tests::entryless::judged(source, false);
    assert!(
        matches!(positive, RouteVerdict::Accepted(_)),
        "{positive:?}"
    );

    let other_arm = source.replace("true -> consume", "false -> consume");
    let negative = crate::tests::entryless::judged(&other_arm, false);
    assert!(
        matches!(negative, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| row.statement.contains("the value of this cast is in the domain it adds"))),
        "{negative:?}"
    );
}

/// A domain's comparison operators are machines, so `a + b >= 0 && a + b <
/// 200` calls them in different blocks and the `&&` join has to restate their
/// results through the callees' guarantees. The store then adds `a + b`
/// again: the second call returns a new value that the same guarantee
/// defines, and it must inherit the guard's bounds.
#[test]
fn domain_operator_guard_bounds_a_recomputed_index() {
    let source = r#"
domain i32::Wrap;
machine + Wrap::add(left: i32 in Wrap, right: i32 in Wrap) -> i32 in Wrap
ensures (result as -Wrap) == ((left as -Wrap) +% (right as -Wrap))
{ ((left as -Wrap) +% (right as -Wrap)) as +Wrap }
machine >= Wrap::ge(left: i32 in Wrap, right: i32) -> bool
ensures result == ((left as -Wrap) >= right)
{ (left as -Wrap) >= right }
machine < Wrap::lt(left: i32 in Wrap, right: i32) -> bool
ensures result == ((left as -Wrap) < right)
{ (left as -Wrap) < right }
public machine store(grid: @mutable [i32; 200], a: i32 in Wrap, b: i32 in Wrap) {
    match a + b >= 0 && a + b < 200 {
        true -> { grid[(a + b) as -Wrap] = 7; },
        false -> {},
    }
}
"#;
    let positive = crate::tests::entryless::judged(source, false);
    assert!(
        matches!(positive, RouteVerdict::Accepted(_)),
        "{positive:?}"
    );

    let unbounded = source.replace("a + b >= 0 && a + b < 200", "a + b >= 0");
    let negative = crate::tests::entryless::judged(&unbounded, false);
    assert!(
        matches!(
            negative,
            RouteVerdict::Rejected { ref unproved, .. } | RouteVerdict::Incomplete(ref unproved)
                if unproved.iter().any(|row| row.statement.contains("index"))
        ),
        "{negative:?}"
    );
}

#[test]
fn domain_removal_in_short_circuit_conjunction_preserves_guard_fact() {
    let source = r#"
domain u64::Tag;
machine my_add(a: u64, b: u64) -> u64 in Tag { (a +% b) as +Tag }
machine add(raw: @[u8], at: u64, acc: u64) -> u64 requires at < raw.length && acc < 100000 { raw[at] as u64 }
public machine walk(raw: @[u8], s: u64, i: u64, acc: u64) -> u64 {
    let at: u64 in Tag = my_add(s, i);
    transition i < 10u64 && (at as -Tag) < raw.length && acc < 100000 {
        true -> add(raw, at as -Tag, acc),
        false -> 0u64,
    }
}
"#;
    let positive = crate::tests::entryless::judged(source, false);
    assert!(
        matches!(positive, RouteVerdict::Accepted(_)),
        "{positive:?}"
    );

    let weakened = source.replace("(at as -Tag) < raw.length", "(at as -Tag) <= raw.length");
    let negative = crate::tests::entryless::judged(&weakened, false);
    assert!(
        matches!(
            negative,
            RouteVerdict::Rejected { ref unproved, .. } | RouteVerdict::Incomplete(ref unproved)
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))
        ),
        "{negative:?}"
    );
}

/// `probe` reads `counter` after a short-circuit whose right operand calls
/// `bump(@mutable counter)`, and passes it to a machine requiring 0.
fn counter_after_short_circuit(requires: &str, operator: &str) -> RouteVerdict {
    let source = format!(
        "machine bump(counter: @mutable u64) -> bool
        requires $counter <= 1000u64
        {{ $counter = $counter + 1u64; true }}
        machine untouched(counter: u64) -> u64
        requires counter == 0u64
        {{ counter }}
        public machine probe(ready: bool) -> u64
        requires {requires}
        {{
            mutable counter: u64 = 0u64;
            let first: bool = ready {operator} bump(@mutable counter);
            untouched(counter)
        }}"
    );
    crate::tests::entryless::judged(&source, false)
}

#[test]
fn a_local_keeps_its_value_when_the_arm_that_writes_it_cannot_run() {
    // `ready == false` makes the arrival from `bump` impossible, so the read
    // after the join sees the 0 the skipping arrival left there.
    for (requires, operator) in [("ready == false", "&&"), ("ready == true", "||")] {
        let accepted = counter_after_short_circuit(requires, operator);
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{requires} {operator}: {accepted:?}"
        );
    }
    // When `bump` runs, or may run, the read names no value and the call's
    // requirement stays unproved.
    for (requires, operator) in [
        ("ready == true", "&&"),
        ("ready == false", "||"),
        ("true", "&&"),
        ("true", "||"),
    ] {
        let refused = counter_after_short_circuit(requires, operator);
        let failures = match refused {
            RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved) => {
                unproved
            }
            verdict => panic!("{requires} {operator}: expected refusal: {verdict:?}"),
        };
        assert!(
            failures.iter().any(|failure| matches!(
                failure.kind,
                ObligationKind::CallRequirement { .. }
            ) && failure.statement.contains("untouched")),
            "{requires} {operator}: {failures:?}"
        );
    }
}

#[test]
fn non_literal_scalar_match_patterns_accept_negated_and_qualified_constants() {
    use source_provenance::DependencyScope;

    const LIMITS: &str = r#"
public const SEVEN: u32 = 7u32;
public const ENABLED: bool = true;
public const WIDE: u64 = 7u64;
"#;
    let judge_with_limits = |main: &str| {
        let typed =
            crate::prepare_fixture(crate::tests::build_purpose::frontier_with_product_files(
                &[("limits.omg", LIMITS), ("main.omg", main)],
                "machine build_entry() { }",
                DependencyScope::Product,
                &[],
            ));
        let entry = crate::tests::build_purpose::symbol(typed.trees(), "main_entry");
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::tests::build_purpose::roster(
                    &[entry],
                    &[Some(crate::tests::build_purpose::package())],
                    DependencyScope::Product,
                ),
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("fixture must lower to checker input")
            .program,
        );
        crate::tests::entryless::whole_subject_result(verdicts)
    };

    // 1. Imported qualified constants (`|limits|::SEVEN`, `|limits|::ENABLED`) and
    //    negative signed integer literals in `match`, including branch-fact propagation
    //    (`14u32 / x` proves `x != 0` on the `|limits|::SEVEN` arm) and Terminal Psi execution.
    let positive = r#"
use limits.omg;

machine classify_u32(x: u32) -> u32 ensures result <= 50u32 {
    match x {
        |limits|::SEVEN -> 14u32 / x,
        _ -> 1u32
    }
}
machine classify_i32(x: i32, y: u32) -> u32 ensures result <= 50u32 {
    match x {
        -1i32 if y > 0u32 -> 10u32,
        -1i32 -> 5u32,
        -4i32 -> 20u32,
        _ -> 3u32
    }
}
machine classify_bool(flag: bool) -> u32 ensures result <= 50u32 {
    match flag {
        |limits|::ENABLED -> 8u32,
        _ -> 2u32
    }
}
machine main_entry() -> u32 {
    classify_u32(7u32)
        + classify_u32(0u32)
        + classify_i32(-1i32, 2u32)
        + classify_i32(-1i32, 0u32)
        + classify_i32(-4i32, 0u32)
        + classify_i32(9i32, 0u32)
        + classify_bool(true)
        + classify_bool(false)
}
"#;
    // 2 + 1 + 10 + 5 + 20 + 3 + 8 + 2 = 51.
    let verdict = judge_with_limits(positive).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("expected non-literal scalar match patterns to be accepted: {verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(51),
                        ..
                    }
                )
            )
        ),
        "expected Terminal Psi result 51: {status:?}"
    );

    // 2. Negative twin: dividing by `x` in the `_` fallback arm (where `x == 7` does
    //    not hold) must be rejected as unproved.
    let negative_fallback = positive.replace("_ -> 1u32", "_ -> 14u32 / x");
    let rejected = judge_with_limits(&negative_fallback).unwrap();
    assert!(
        matches!(rejected, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "division in fallback arm must be rejected: {rejected:?}"
    );

    // 3. Negative twin: a qualified constant of a different integer carrier (`u64` on `u32`)
    //    must be rejected.
    let wrong_carrier = r#"
use limits.omg;
machine bad(x: u32) -> u32 {
    match x {
        |limits|::WIDE -> 1u32,
        _ -> 0u32
    }
}
machine main_entry() -> u32 { bad(7u32) }
"#;
    let wrong_verdict = judge_with_limits(wrong_carrier).unwrap();
    assert!(
        matches!(wrong_verdict, RouteVerdict::Rejected { ref violations, .. } if !violations.is_empty()),
        "wrong-carrier qualified constant match pattern must be rejected: {wrong_verdict:?}"
    );
}

#[test]
fn remaining_length_bounds_follow_the_same_slice_position_and_count() {
    let judge = |requirement: &str, body: &str| {
        let source = format!(
            "machine need(bytes: @mutable [u8], position: u64, count: u64)
                requires position <= bytes.length && count <= bytes.length - position
                reaches none {{}}
            machine forward(bytes: @mutable [u8], other: @mutable [u8], position: u64, count: u64)
                requires {requirement}
                reaches none {{ {body} }}"
        );
        crate::tests::entryless::judged(&source, false)
    };
    let room = "count <= bytes.length && position <= bytes.length - count";
    for (requirement, call) in [
        (room, "need(bytes, position, count);"),
        (
            room,
            "let end: u64 = position + count; need(bytes, position, count);",
        ),
        (
            "16 <= bytes.length && position <= bytes.length - 16",
            "need(bytes, position, 16);",
        ),
    ] {
        let verdict = judge(requirement, call);
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{call} gave {verdict:?}"
        );
    }
    for call in [
        "need(other, position, count);",
        "need(bytes, position, count + 1);",
        "mutable cursor: u64 = position; cursor = bytes.length; need(bytes, cursor, count);",
    ] {
        // The first argument's position bound and the increment itself are
        // safe. Only the requested remaining length lacks evidence.
        let verdict = judge(
            &format!("{room}, position <= other.length, count < 32"),
            call,
        );
        assert!(
            matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
            "{call} gave {verdict:?}"
        );
    }
}

#[test]
fn guarded_subtraction_requires_the_original_boolean_value() {
    let source = r#"
        machine take(bits: u64, left: u64, right: u64) -> u64 {
            let enabled: bool = bits % 2u64 == 1u64;
            match enabled && right > left {
                true -> 0,
                false -> match enabled { true -> left - right, false -> left }
            }
        }
    "#;
    for valid in [
        source.to_owned(),
        source
            .replace("bits: u64", "input: bool")
            .replace("bits % 2u64 == 1u64", "input"),
        source.replace("right > left", "left < right"),
        "machine add(bits: u64, total: u64, delta: u64) -> u64 {
            let odd: bool = bits % 2u64 == 1u64;
            let room: u64 = 18446744073709551615u64 - total;
            match odd && delta > room {
                true -> 0,
                false -> match odd { true -> total + delta, false -> total }
            }
        }"
        .to_owned(),
    ] {
        let verdict = crate::tests::entryless::judged(&valid, false);
        assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    }
    for invalid in [
        source.replace("match enabled {", "match bits % 3u64 == 1u64 {"),
        source.replace("let enabled", "mutable enabled").replace(
            "false -> match enabled { true -> left - right, false -> left }",
            "false -> { enabled = true; match enabled { true -> left - right, false -> left } }",
        ),
    ] {
        let verdict = crate::tests::entryless::judged(&invalid, false);
        assert!(
            matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. }))),
            "{invalid} gave {verdict:?}"
        );
    }
}
