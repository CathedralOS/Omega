//! A positional pattern, `(first, ..)`, and a `let` pattern that names its
//! record, `let Pair { first as _, second } = pair;`, select fields in the
//! same way in the interpreter and in compiled code.
//!
//! Each program under `fixtures/patterns/run` ends in a comparison of the
//! values its patterns bound with the values the record was built from, and
//! crashes when they differ. So a pattern that bound another field than the
//! one its place or name selects changes the program’s exit status.
//! `wiki/spec/language/patterns.md`, "Data and case decomposition" and
//! "Irrefutable data bindings", is the rule: a positional pattern binds
//! fields by their place in declaration order, has exact arity unless it
//! ends in `..`, and a `let` pattern must not be able to fail.
//!
//! Each program has a twin under `fixtures/patterns/fail` that differs in
//! the pattern alone and is refused. `expected.txt` beside the twin holds
//! the refusal and the line and column it must point at.

#[path = "support/program.rs"]
mod program;
#[path = "support/project.rs"]
mod project;
mod support;

/// The forms, each a directory under `run` and under `fail`.
///
/// - `positional_binding`: `let (_, operation) = command;`, the spec's own
///   example, binding a sum the record holds and then matching its case.
///   The twin has one component for two fields and no `..`.
/// - `positional_rest`: `let (first, ..) = triple;`. The twin writes the
///   `..` first.
/// - `positional_arm`: `(first, ..) -> ...` and `(_, second) -> ...` in a
///   `match`, and `(first, second) -> ...` in a `transition`. The twin
///   writes a positional arm over a sum, which has no fields to place.
/// - `headed_binding`: `let Pair { first as _, second } = pair;`. The twin
///   names another record with the same fields.
/// - `field_subject`: `let (_, high) = outer.inner;` and
///   `let { low, high as _ } = outer.inner;`, whose subject is a field that
///   holds a record. The twin decomposes the scalar field `outer.tag`.
/// - `computed_subject`: a call changes its input while returning a record.
///   Both fields come from the same invocation. Its twin requests a third field.
/// - `applied_head`: a pattern names the same applied record as its subject.
///   Its twin names the same record with a different field type.
/// - `const_head`: the const argument distinguishes records with identical fields.
/// - `lifetime_head`: the pattern must name the lifetime of its own subject.
/// - `record_decisions`: a field test, a guard, and a fallback select distinct
///   results in both dispatch forms. Removing the fallback leaves a coverage gap.
/// - `guarded_case`: a guard can fall through to another arm for the same
///   case. Dropping that arm leaves some payload values uncovered.
/// - `inferred_subject`: positional fields come from the instantiated result
///   of a call, including a transition with inferred type arguments.
const FORMS: [&str; 12] = [
    "positional_binding",
    "positional_rest",
    "positional_arm",
    "headed_binding",
    "field_subject",
    "computed_subject",
    "applied_head",
    "const_head",
    "lifetime_head",
    "record_decisions",
    "guarded_case",
    "inferred_subject",
];

fn invoke(arguments: &[&str], tier: &str, form: &str) -> (bool, String) {
    let project = support::repository_root()
        .join("source-rust/application/tests/fixtures/patterns")
        .join(tier)
        .join(form);
    let output = project::observe(&project, &[arguments, &["main.omg"][..]].concat());
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let _ = std::fs::remove_dir_all(project.join("build"));
    let _ = std::fs::remove_file(project.join("omega.lock"));
    (output.status.success(), report)
}

#[test]
fn each_pattern_form_binds_the_fields_it_selects_when_interpreted_and_built() {
    for form in FORMS {
        for command in ["run", "build"] {
            let (success, report) = invoke(&[command], "run", form);
            assert!(success, "{form}: {report}");
        }
    }
}

#[test]
fn each_twin_is_refused_at_its_pattern() {
    for form in FORMS {
        let expected = std::fs::read_to_string(
            support::repository_root()
                .join("source-rust/application/tests/fixtures/patterns/fail")
                .join(form)
                .join("expected.txt"),
        )
        .unwrap();
        let (success, report) = invoke(&["--check"], "fail", form);
        assert!(!success, "{form}: {report}");
        assert!(
            !report.contains("Psi exit"),
            "{form}: a refused program must not run: {report}"
        );
        for line in expected.lines().filter(|line| !line.is_empty()) {
            assert!(
                report.contains(line),
                "{form}: expected `{line}` in {report}"
            );
        }
    }
}

const MULTI_SUBJECT: &str = include_str!("fixtures/patterns/run/multi_subject_transition/main.omg");

#[test]
fn transition_rows_test_captured_subjects_and_pass_only_selected_payloads() {
    program::assert_silent_return(MULTI_SUBJECT);
}

#[test]
fn a_case_in_one_column_cannot_cover_the_other_column() {
    let arm = "(Choice::Item { value }, Choice::Empty) -> answer(value),";
    assert_eq!(MULTI_SUBJECT.matches(arm).count(), 1);
    let uncovered = MULTI_SUBJECT.replace(arm, "");
    let (output, report) = program::invoke(&uncovered, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("transition pattern matrix in `choose::entry` is not exhaustive"),
        "{report}"
    );
}

#[test]
fn selecting_one_subject_cannot_establish_another_subjects_payload() {
    let arm = "(Choice::Item { value }, Choice::Empty) -> answer(value)";
    assert_eq!(MULTI_SUBJECT.matches(arm).count(), 1);
    let unproved = MULTI_SUBJECT.replace(
        arm,
        "(Choice::Item { value }, Choice::Empty) -> answer(right.value)",
    );
    let (output, report) = program::invoke(&unproved, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove selected case for payload access"),
        "{report}"
    );
}

#[test]
fn a_final_value_pattern_still_uses_its_own_subject_type() {
    let program = |second, argument| {
        format!(
            r#"machine choose(flag: bool, other: {second}) {{
    transition (flag, other) {{
        (true, _) -> {{}},
        (false, _) -> {{}},
        (_, true) -> {{}},
    }}
}}
machine main() {{ choose(true, {argument}); }}
"#
        )
    };
    let (valid, report) = program::invoke(&program("bool", "false"), &["--check"]);
    assert!(valid.status.success(), "{report}");
    let (invalid, report) = program::invoke(&program("u64", "0u64"), &["--check"]);
    assert!(!invalid.status.success(), "{report}");
    assert!(
        report.contains("built-in equality cannot compare u64 with bool")
            && report.contains("main.omg:5:13"),
        "{report}"
    );
}
