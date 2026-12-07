use crate::tests::fuel_recursion::judged;
use crate::tests::*;

const COMPOSITION: &str = include_str!(
    "../../../tests/fixtures/named_mathematical_definitions/pass/composition/main.omg"
);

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
        "../../../tests/fixtures/named_mathematical_definitions/pass/option_map/main.omg"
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

    let (declarations, _) = source.split_once("let map").unwrap();
    let choose = "let choose<A>(x: Option<A>, y: Option<A>): Option<A> = match (x, y) {
        (Option::Some { value }, Option::None) -> y,
        (_, _) -> x
    };";
    let verdicts = judged(&format!("{declarations}{choose}"), &[]);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            RouteVerdict::Rejected { violations, .. }
                if violations
                    .iter()
                    .any(|violation| violation.statement.contains("mathematical match needs one inductive subject"))
        )),
        "{verdicts:?}"
    );
}

const LEVELS: &str = "use {omega}/language/core/proof/foundation.omg as proof;
    let keep<u: |proof|::Level, v: |proof|::Level, T: |proof|::Type<max(u, succ(v))>>(x: T): T = x;
    let use_keep<u: |proof|::Level, v: |proof|::Level, T: |proof|::Type<max(succ(v), u)>>(x: T): T =
        keep::<u, v, T>(x);
    let first<w: |proof|::Level, A: |proof|::Type<w>, B: |proof|::Type<w>>(x: A, y: B): A = x;
    let infer<u: |proof|::Level, v: |proof|::Level, A: |proof|::Type<max(u,v)>,
              B: |proof|::Type<max(v,u)>>(x: A, y: B): A = first::<A, B>(x, y);";

#[test]
fn named_sorts_accept_compound_universe_levels() {
    let verdicts = judged(LEVELS, &[]);
    assert!(
        verdicts
            .iter()
            .all(|v| matches!(v, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))),
        "{verdicts:?}"
    );
    assert!(
        verdicts
            .iter()
            .any(|v| matches!(v, RouteVerdict::Laws(s) if s.declarations >= 2))
    );
    let different_level = LEVELS.replace("max(succ(v), u)", "max(v, u)");
    let verdicts = judged(&different_level, &[]);
    assert!(verdicts.iter().any(|v| matches!(v, RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law| law.machine == "use_keep" && law.cause == terminal_check_tables::UnprovedCause::KernelRefused))), "{verdicts:?}");
}

#[test]
fn preorder_transitivity_uses_the_two_edges_at_their_exact_endpoints() {
    let source = include_str!(
        "../../../tests/fixtures/named_mathematical_definitions/pass/preorder/main.omg"
    );
    let good = judged(source, &[]);
    assert!(
        good.iter()
            .all(|v| matches!(v, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))),
        "{good:?}"
    );
    assert!(
        good.iter()
            .any(|v| matches!(v, RouteVerdict::Laws(l) if l.declarations >= 2))
    );
    for (original, replacement, owner) in [
        (
            "transitive(a, b, c, ab, bc)",
            "transitive(a, b, c, ab, ab)",
            "use_trans",
        ),
        ("): r(a, c) = order", "): r(c, a) = order", "project_trans"),
    ] {
        let bad = judged(&source.replace(original, replacement), &[]);
        assert!(bad.iter().any(|v| matches!(v, RouteVerdict::UnprovedLaws(laws)
            if laws.iter().any(|law| law.machine == owner && law.cause == terminal_check_tables::UnprovedCause::KernelRefused))), "{bad:?}");
    }
}

#[test]
fn projecting_a_generic_stored_field_retains_its_declared_type_and_bounds() {
    let source = include_str!(
        "../../../tests/fixtures/named_mathematical_definitions/pass/stored_fields/main.omg"
    );
    let verdicts = judged(source, &[]);
    assert!(
        verdicts
            .iter()
            .all(|v| matches!(v, RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))),
        "{verdicts:?}"
    );
    assert!(
        verdicts
            .iter()
            .any(|v| matches!(v, RouteVerdict::Laws(laws) if laws.declarations >= 3)),
        "{verdicts:?}"
    );

    let verdicts = judged(&source.replace("= a.key;", "= a.payload;"), &[]);
    assert!(verdicts.iter().any(|v| matches!(v, RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law| law.machine == "key" && law.cause == terminal_check_tables::UnprovedCause::KernelRefused))), "{verdicts:?}");

    for (bounded, unbounded, owner) in [
        ("let key<K [copy]", "let key<K", "key"),
        ("let forward<T [copy]", "let forward<T", "forward"),
    ] {
        let verdicts = judged(&source.replace(bounded, unbounded), &[]);
        assert!(verdicts.iter().any(|v| matches!(v,
            RouteVerdict::Rejected { violations, .. } if violations.iter().any(|violation|
                violation.statement.contains("binder requires `[copy]`")
                    && violation.statement.contains(&format!("mathematical definition of `{owner}`"))))),
            "{verdicts:?}");
    }
}
