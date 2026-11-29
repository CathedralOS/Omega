use super::fuel_recursion::judged;
use super::*;

const COMPOSITION: &str =
    include_str!("../../tests/fixtures/named_mathematical_definitions/pass/composition/main.omg");

#[test]
fn named_functions_keep_their_result_types_through_partial_application() {
    let verdicts = judged(COMPOSITION, &[]);
    assert!(
        verdicts
            .iter()
            .all(|v| matches!(v, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))),
        "{verdicts:?}"
    );
    assert!(
        verdicts
            .iter()
            .any(|v| matches!(v, RouteVerdict::Laws(s) if s.declarations >= 3))
    );
}

#[test]
fn a_named_function_cannot_return_a_different_carrier_even_when_unused() {
    let source = COMPOSITION
        .split("let then_apply")
        .next()
        .unwrap()
        .replace("f(g(x))", "g(x)");
    let verdicts = judged(&source, &[]);
    assert!(
        verdicts.iter().any(|v| matches!(v, RouteVerdict::UnprovedLaws(laws)
            if laws.iter().any(|law| law.machine == "compose" && law.cause == terminal_check_tables::UnprovedCause::KernelRefused))),
        "{verdicts:?}"
    );
}

#[test]
fn mapping_a_finite_sum_checks_the_result_at_the_output_element_type() {
    let source = include_str!(
        "../../tests/fixtures/named_mathematical_definitions/pass/option_map/main.omg"
    );
    let verdicts = judged(source, &[]);
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))),
        "{verdicts:?}"
    );
    assert!(verdicts.iter().any(
        |verdict| matches!(verdict, RouteVerdict::Laws(judgment) if judgment.declarations != 0)
    ));

    let wrong = source.replace("value: f(value)", "value: value");
    let verdicts = judged(&wrong, &[]);
    assert!(
        verdicts.iter().any(|verdict| matches!(verdict, RouteVerdict::UnprovedLaws(laws)
            if laws.iter().any(|law| law.machine == "map" && law.cause == terminal_check_tables::UnprovedCause::KernelRefused))),
        "{verdicts:?}"
    );
}
