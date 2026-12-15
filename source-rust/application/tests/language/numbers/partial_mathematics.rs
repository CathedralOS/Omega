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
