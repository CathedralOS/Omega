// We check that subjectless `match` arms evaluate guards in authored order, prove exhaustive ladders and complementary guards, and reject coverage gaps (`wiki/spec/language/patterns.md`).

#[path = "../../support/observations.rs"]
mod observations;
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;

fn fixture(tier: &str, case: &str) -> String {
    let path = support::repository_root()
        .join("source-rust/application/tests/fixtures/patterns")
        .join(tier)
        .join(case)
        .join("main.omg");
    std::fs::read_to_string(path).unwrap()
}

/// Run `omega` on a copy of one source file, so nothing the compiler writes
/// lands in the checkout.
fn project(source: &str) -> TemporaryDirectory {
    let scratch = TemporaryDirectory::create("subjectless-match", false).unwrap();
    std::fs::write(scratch.path().join("main.omg"), source).unwrap();
    std::fs::write(
        scratch.path().join("build.omg"),
        include_str!("../../fixtures/patterns/run/subjectless_match/build.omg"),
    )
    .unwrap();
    scratch
}

const INPUTS: &[&str] = &[
    "--build-input",
    "main.omg",
    "--build-input",
    "build.omg",
    "build.omg",
];

// Regression guard: the parser used to read `{` as the match subject and refuse the arms.
#[test]
fn a_match_without_a_subject_runs_natively_and_in_psi() {
    observations::assert_silent_return(|| project(&fixture("run", "subjectless_match")), INPUTS);
}

#[test]
fn the_last_guard_must_cover_the_remaining_inputs() {
    let complete = fixture("run", "subjectless_match_ladder");
    observations::assert_silent_return(|| project(&complete), INPUTS);
    let gap = complete.replace("a <= b -> b", "a < b -> b");
    assert_ne!(gap, complete);
    let (output, report) = observations::run(&project(&gap), &["--check"], INPUTS);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove the last guard covers every remaining arrival"),
        "{report}"
    );
    assert!(report.contains("main.omg:3:"), "{report}");
}

#[test]
fn complementary_guards_cover_values_and_transitions() {
    let source = fixture("run", "complementary_guards");
    observations::assert_silent_return(|| project(&source), INPUTS);
    for uncovered in [
        source.replace("a != b -> 7", "a != 0 -> 7"),
        source
            .replace("let seen: bool8 = read_then_clear(@mutable flag);", "")
            .replace("seen ==", "read_then_clear(@mutable flag) ==")
            .replace("seen !=", "read_then_clear(@mutable flag) !="),
    ] {
        assert_ne!(uncovered, source);
        let (output, report) = observations::run(&project(&uncovered), &["--check"], INPUTS);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("cannot prove the last guard covers every remaining arrival"),
            "{report}"
        );
    }
}

#[test]
fn a_value_pattern_and_its_equality_guard_use_the_same_entry_fact() {
    let source = r#"machine select(value: u64) -> u64
requires value == 7u64 {
    let chosen: u64 = match value { 7u64 -> 31u64 };
    chosen
}
machine main() crashes? Trap {
    let result: u64 = select(7u64);
    transition result == 31u64 { true -> {}, false -> { crash Trap; } }
}
"#;
    for complete in [
        source.to_owned(),
        source.replace("match value { 7u64", "match { value == 7u64"),
    ] {
        observations::assert_silent_return(|| project(&complete), INPUTS);
    }
    let uncovered = source.replace("7u64 -> 31u64", "6u64 -> 31u64");
    let (output, report) = observations::run(&project(&uncovered), &["--check"], INPUTS);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove the last guard covers every remaining arrival")
            && report.contains("main.omg:3:"),
        "{report}"
    );
}
