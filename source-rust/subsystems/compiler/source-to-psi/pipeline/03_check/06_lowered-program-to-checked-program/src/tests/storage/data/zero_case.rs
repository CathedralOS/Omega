//! What zero storage of a sum means, asked by a contract. data_and_literals.md:
//! "The ordinary zero representation of a sum selects the first declared
//! case and a recursively zeroed payload." codecs.md calls a clause that
//! relies on it a home-representation obligation: "A layout that violates an
//! authored representation obligation rejects where that obligation is
//! declared." `core/option.omg` states one for `Optional<T>`.

use super::erased_fields::verdict;

const MAYBE: &str = "data Maybe<T> { case None; case Some(value: T); }\n";

/// The first declared case holds of the zero value, at any type argument.
#[test]
fn the_zero_value_of_a_sum_is_in_its_first_declared_case() {
    assert_eq!(
        verdict(&format!(
            "{MAYBE}machine zero_is_none<T>() ensures zero_value::<Maybe<T>>() in Maybe::None {{}}
machine main() {{}}"
        )),
        "accepted"
    );
}

/// The twin names the second case, one input apart. The clause is false, so
/// the machine that declares it cannot establish it.
#[test]
fn the_zero_value_of_a_sum_is_in_no_later_case() {
    let refused = verdict(&format!(
        "{MAYBE}machine zero_is_some<T>() ensures zero_value::<Maybe<T>>() in Maybe::Some {{}}
machine main() {{}}"
    ));
    assert!(refused.starts_with("unproved:"), "{refused}");
}

#[test]
fn zero_value_expression_constructs_scalars_records_sums_and_arrays_and_rejects_invalid() {
    use crate::tests::*;
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let positive = r#"
domain i64::NonNegative requires self >= 0i64;
data Pair { left: u64; right: u64; }
data Choice {
    case First(value: u64);
    case Second(other: u64);
}
machine check_erased() -> u64 ensures result == 0u64 {
    let z [erased]: u64 = zero_value::<u64>();
    zero_value::<u64>()
}
machine main() -> u64 {
    let scalar: u64 = zero_value::<u64>();
    let flag: bool = zero_value::<bool>();
    let non_neg: i64 in NonNegative = zero_value::<i64 in NonNegative>();
    let pair: Pair = zero_value::<Pair>();
    let choice: Choice = zero_value::<Choice>();
    let arr: [u64; 3] = zero_value::<[u64; 3]>();
    let tag_val: u64 = match choice {
        Choice::First { value } -> value +% 10u64,
        Choice::Second { .. } -> 99u64,
    };
    let bool_val: u64 = match flag {
        false -> 5u64,
        true -> 50u64,
    };
    let non_neg_plain: i64 = non_neg as -NonNegative;
    let nn_val: u64 = match non_neg_plain {
        0i64 -> 7u64,
        _ -> 70u64,
    };
    scalar +% pair.left +% pair.right +% arr[1] +% tag_val +% bool_val +% nn_val +% check_erased()
}
"#;
    let typed = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(positive),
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
    .expect("zero_value expressions must lower");
    let verdicts = crate::judge_compilation(prepared.program);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "{verdicts:?}"
    );
    let Ok(RouteVerdict::Accepted(accepted)) = &verdicts[0] else {
        unreachable!();
    };
    let publication = accepted.publish_invocation().unwrap();
    let program = TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let actual = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    // 0 + 0 + 0 + 0 + 10 + 5 + 7 + 0 = 22.
    assert!(
        matches!(
            actual,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer {
                    value: semantic_vocabulary::IntegerValue::Unsigned(22),
                    ..
                }
            ))
        ),
        "expected 22, got {actual:?}"
    );

    // Negative twin 1: domain predicate that zero violates (`self > 0`).
    let unproved_domain = r#"
domain u64::Positive requires self > 0u64;
machine main() -> u64 in Positive {
    zero_value::<u64 in Positive>()
}
"#;
    let refused = verdict(unproved_domain);
    assert!(
        refused.starts_with("unproved:"),
        "zero cannot satisfy Positive: {refused}"
    );

    // Negative twin 2: data invariant that zero violates (`a > 0`).
    let unproved_invariant = r#"
data PositivePair requires a > 0u64 { a: u64; }
machine main() -> PositivePair {
    zero_value::<PositivePair>()
}
"#;
    let refused = verdict(unproved_invariant);
    assert!(
        refused.contains("zeroed storage of a gated type"),
        "zero cannot satisfy PositivePair invariant: {refused}"
    );

    // Negative twin 3: rigid type parameter cannot construct zero_value::<T>().
    let rigid_zero = r#"
machine entry<T>() -> T {
    zero_value::<T>()
}
"#;
    let typed = crate::tests::boundary_calls::typed(rigid_zero);
    let entry = crate::tests::boundary_calls::entry(&typed);
    let refusal = crate::lowering::elaborate_generic(&typed, entry)
        .expect_err("zero_value::<T>() on rigid T must reject");
    assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
}
