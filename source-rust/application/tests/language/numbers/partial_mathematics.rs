// Tests partial mathematical definitions, proof-body sequence retention, and
// pointwise strict-goal citations under `--check --verify`.

use super::program::invoke;

const SAMPLE: &str = include_str!("../../fixtures/partial_mathematics/pass/sample/main.omg");

#[test]
fn partial_mathematical_definition_preserves_the_bound_sequence() {
    let (output, report) = invoke(SAMPLE, &["--check", "--verify"]);
    assert!(output.status.success(), "{report}");

    let other = SAMPLE
        .replace("agrees(source:", "agrees(other: |cauchy|::Samples, source:")
        .replace("apply(sample(source)", "apply(sample(other)");
    let (output, report) = invoke(&other, &["--check", "--verify"]);
    assert!(
        !output.status.success() && report.contains("cannot prove ensures"),
        "{report}"
    );
}

#[test]
fn partial_mathematical_definition_checks_the_remaining_parameter() {
    let wrong = SAMPLE
        .replace("index: |nat|::Nat):", "index: |rat|::Rat):")
        .replace("= |cauchy|::sample(source, index);", "= index;");
    let (output, report) = invoke(&wrong, &["--check", "--verify"]);
    assert!(
        !output.status.success() && report.contains("does not match the required function type"),
        "{report}"
    );
}

#[test]
fn partial_mathematics_in_a_proof_body_retains_the_supplied_sequence() {
    let sample = include_str!("../../fixtures/partial_mathematics/pass/body/main.omg");
    let (output, report) = invoke(sample, &["--check", "--verify"]);
    assert!(output.status.success(), "{report}");
    let changed = sample
        .replace("agrees(source:", "agrees(other: |cauchy|::Samples, source:")
        .replace("read(source, index)", "read(other, index)");
    let (output, report) = invoke(&changed, &["--check", "--verify"]);
    assert!(
        !output.status.success() && report.contains("cannot prove ensures"),
        "{report}"
    );
}

#[test]
fn pointwise_citation_opens_a_stored_premise_only_for_its_strict_goal() {
    let sample = include_str!("../../fixtures/partial_mathematics/pass/strict/main.omg");
    let (output, report) = invoke(sample, &["--check", "--verify"]);
    assert!(output.status.success(), "{report}");
    let relevant = sample.replace(
        "|proof|::Squash::<|real|::Positive(input.samples)>",
        "|real|::Positive(input.samples)",
    );
    let unrelated = sample
        .replace("retains(input:", "retains(other: |cauchy|::Samples, input:")
        .replace("input.samples", "other");
    for rejected in [relevant, unrelated] {
        let (output, report) = invoke(&rejected, &["--check", "--verify"]);
        assert!(
            !output.status.success() && report.contains("cannot prove ensures"),
            "{report}"
        );
    }
}

#[test]
fn proof_definitions_check_unused_bodies_against_the_declared_result() {
    const IMPLICATION: &str =
        include_str!("../../fixtures/partial_mathematics/pass/implication/main.omg");
    for arguments in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(IMPLICATION, arguments);
        assert!(output.status.success(), "{report}");

        for (name, valid, invalid) in [
            ("retain", "): Premise = witness", "): Other = witness"),
            ("compose", "finish(step(initial))", "finish(initial)"),
            ("via_helper", "retain(P, Q, p)", "retain(Q, P, p)"),
            (
                "at_level",
                "): Goal = evidence_of_goal",
                "): Other = evidence_of_goal",
            ),
            ("at_point", "at_level::<v>", "at_level::<u>"),
            ("evaluate", "function(value)", "value"),
            ("via_inference", "evaluate::<A, B>", "evaluate::<B, A>"),
        ] {
            let (output, report) = invoke(&IMPLICATION.replace(valid, invalid), arguments);
            assert_eq!(output.status.code(), Some(1), "{report}");
            assert!(
                report.contains(&format!(
                    "mathematical declaration `{name}` is not well formed"
                )) && report.contains("TypeMismatch"),
                "{report}"
            );
        }
    }
}

#[test]
fn named_argument_refusals_preserve_the_call_site_and_dependent_types() {
    let source =
        include_str!("../../fixtures/partial_mathematics/fail/dependent_argument/main.omg");
    let valid = source.replace("h: P(y)", "h: P(x)");
    let unary = source
        .replace("(a: X) -> P(a) -> P(a)", "P(x) -> P(x)")
        .replace("move(x, h)", "move(h)");
    let middle = source
        .replace("P(a) -> P(a)", "P(a) -> P(a) -> P(a)")
        .replace("move(x, h)", "move(x, h, h)");
    let nested = source.replace("move(x, h)", "move(x, move(x, h))");
    let shadow = source.replace("(a: X) -> P(a) -> P(a)", "(y: X) -> P(y) -> P(y)");
    // The second declaration uses the same term handles with x and y reversed.
    let separate = format!(
        "{valid}public let other<u: |proof|::Level, p: |proof|::Level, X: |proof|::Type<u>>(
    P: X -> |proof|::Strict<p>, y: X, x: X,
    send: (a: X) -> P(a) -> P(a), h: P(x)
): P(y) = send(y, h);"
    );
    // Q(a) and R(b) have identical indices in different scopes of one declaration.
    let shared = source.replace("move: (a: X) -> P(a) -> P(a), h: P(y)",
        "first: (a: X) -> (Q: X -> |proof|::Strict<p>) -> Q(a),\n    second: (b: P(y)) -> (R: X -> |proof|::Strict<p>) -> R(b), h: P(x)")
        .replace("move(x, h)", "h");
    for flags in [&["--check"][..], &["--check", "--verify"]] {
        let (output, report) = invoke(&valid, flags);
        assert!(output.status.success(), "{report}");
        for (program, location, argument, expected, actual) in [
            (source, "5:19", "2 of move", "P(x)", "P(y)"),
            (&unary, "5:16", "1 of move", "P(x)", "P(y)"),
            (&middle, "5:19", "2 of move", "P(x)", "P(y)"),
            (&nested, "5:27", "2 of move", "P(x)", "P(y)"),
            (&shadow, "5:19", "2 of move", "P(x)", "P(y)"),
            (&separate, "9:19", "2 of send", "P(y)", "P(x)"),
            (&shared, "5:60", "1 of R", "X", "P(y)"),
        ] {
            let (output, report) = invoke(program, flags);
            assert_eq!(output.status.code(), Some(1), "{report}");
            assert!(report.contains(&format!("main.omg:{location}")), "{report}");
            assert!(report.contains("ArgumentTypeMismatch"), "{report}");
            assert!(
                report.contains(&format!("argument {argument} ")),
                "{report}"
            );
            assert!(
                report.contains(&format!("Expected {expected}, found {actual}")),
                "{report}"
            );
            assert!(!report.contains("arena_index"), "{report}");
        }
    }
}
