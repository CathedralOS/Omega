// We verify positional, headed, multi-subject, borrowed, and case-headed data pattern bindings across Psi and native execution, with one-change `--check` negative twins (`wiki/spec/language/patterns.md`).

#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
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

fn pattern_fixture(tier: &str, form: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/patterns")
        .join(tier)
        .join(form)
}

#[test]
fn each_pattern_form_binds_the_fields_it_selects_when_interpreted_and_built() {
    for form in FORMS {
        program::assert_fixture_silent_return(&pattern_fixture("run", form));
    }
}

#[test]
fn each_twin_is_refused_at_its_pattern() {
    for form in FORMS {
        let fixture = pattern_fixture("fail", form);
        let expected = std::fs::read_to_string(fixture.join("expected.txt")).unwrap();
        let (output, report) = program::check_fixture(&fixture);
        assert!(!output.status.success(), "{form}: {report}");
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

const MULTI_SUBJECT: &str =
    include_str!("../../fixtures/patterns/run/multi_subject_transition/main.omg");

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
            r#"machine choose(flag: bool8, other: {second}) {{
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
    let (valid, report) = program::invoke(&program("bool8", "false"), &["--check"]);
    assert!(valid.status.success(), "{report}");
    let (invalid, report) = program::invoke(&program("u64", "0u64"), &["--check"]);
    assert!(!invalid.status.success(), "{report}");
    assert!(
        report.contains("built-in equality cannot compare u64 with bool")
            && report.contains("main.omg:5:13"),
        "{report}"
    );
}

#[test]
fn inactive_return_payloads_keep_their_case_evidence() {
    const SOURCE: &str =
        include_str!("../../fixtures/patterns/run/inactive_return_payloads/main.omg");
    program::assert_silent_return(SOURCE);

    // The same joins must also carry a real borrow when an exit supplies one.
    let borrowed = SOURCE
        .replace("line: @[u8]", "line: @'rows[u8]")
        .replace(
            "action: Action::Idle",
            "action: Action::Read { rows: line }",
        )
        .replace("describe(execution) == 2", "describe(execution) == 3");
    program::assert_silent_return(&borrowed);

    let escaping = borrowed
        .replace(
            "transition line.length",
            "mutable local: [u8; 3] = [1, 2, 3]; transition line.length",
        )
        .replace("rows: line", "rows: @local[..]");
    let (output, report) = program::invoke(&escaping, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("does not outlive the call"), "{report}");
}

#[test]
fn borrowed_variant_field_preserves_the_payload_lifetime() {
    const SOURCE: &str =
        include_str!("../../fixtures/patterns/run/borrowed_variant_field/main.omg");
    program::assert_silent_return(SOURCE);

    let exclusive = SOURCE.replace("@envelope.event", "@mutable envelope.event");
    let (output, report) = program::invoke(&exclusive, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot borrow immutable or shared storage mutably"),
        "{report}"
    );
}

#[test]
fn a_returned_borrow_preserves_only_the_selected_payload() {
    const SOURCE: &str =
        include_str!("../../fixtures/patterns/run/returned_borrowed_case/main.omg");
    program::assert_silent_return(SOURCE);

    let wrong = SOURCE.replace("selected(@value)", "selected(@result.error)");
    let (output, report) = program::invoke(&wrong, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove selected case for payload access"),
        "{report}"
    );
}

#[test]
fn a_value_match_reads_a_borrowed_case_only_on_the_selected_row() {
    const COMMAND: &str =
        include_str!("../../fixtures/patterns/run/borrowed_command_match/main.omg");
    program::assert_silent_return(COMMAND);
    let last = "(_, Command::Operation::CountUsers) -> 1u64,";
    assert_eq!(COMMAND.matches(last).count(), 1);
    let uncovered = COMMAND.replace(last, "");
    let (output, report) = program::invoke(&uncovered, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove the last guard covers every remaining arrival")
            && report.contains("main.omg:11:9"),
        "{report}"
    );
}

#[test]
fn dispatch_in_a_value_and_a_transition_evaluates_the_same_subjects_once() {
    let source = MULTI_SUBJECT
        .replace("transition (", "let selected: u64 = match (")
        .replace(
            "    }\n    machine answer(v: u64) -> u64 { v }",
            "    };\n    selected",
        )
        .replace(
            "    }\n    machine answer(value: u64) -> u64 { value }",
            "    };\n    selected",
        );
    program::assert_silent_return(&source.replace("answer(", "("));
}

#[test]
fn scalar_transition_preserves_guard_facts_after_a_mutable_call() {
    program::assert_silent_return(
        r#"
data Counter {
    count: u64;
}
machine reset(counter: @mutable Counter) {
    counter.count = 90;
}
machine increment(counter: @mutable Counter)
    requires counter.count < 32u64 {
    counter.count = counter.count + 1;
}
machine advance(counter: @mutable Counter, flag: bool8) {
    match flag {
        true -> reset(counter),
        false -> {}
    };
    transition !flag && counter.count < 32u64 {
        true -> increment(counter),
        _ -> {}
    }
}
public machine main()
    crashes? Trap {
    mutable counter: Counter;
    advance(@mutable counter, false);
    let first: u64 = counter.count;
    advance(@mutable counter, true);
    transition first == 1 && counter.count == 90 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#,
    );
}

#[test]
fn scalar_transition_evaluates_its_subject_once_before_testing_arms() {
    program::assert_silent_return(
        r#"
machine consume(
    seen: @mutable bool8
) -> u64 {
    let outcome: u64 = match $seen {
        true -> 0,
        false -> {
            $seen = true;
            1
        }
    };
    outcome
}

public machine main()
    crashes? Trap {
    mutable seen: bool8 = false;
    let consumed: u64 = consume(@mutable seen);
    transition consumed {
        0 -> { crash Trap; },
        1 -> {},
        _ -> { crash Trap; }
    }
}
"#,
    );
}

#[test]
fn wildcard_transition_still_evaluates_its_scalar_subject() {
    program::assert_silent_return(
        r#"
machine touch(
    seen: @mutable bool8
) -> u64 {
    $seen = true;
    42
}

public machine main()
    crashes? Trap {
    mutable seen: bool8 = false;
    let touched: u64 = touch(@mutable seen);
    transition touched {
        _ -> verify(seen)
    }

    machine verify(observed: bool8) crashes? Trap {
        transition observed {
            true -> {},
            false -> { crash Trap; }
        }
    }
}
"#,
    );
}

#[test]
fn each_computed_subject_releases_its_owner_after_the_selected_value() {
    const SOURCE: &str =
        include_str!("../../fixtures/patterns/run/computed_case_subjects/main.omg");
    program::assert_silent_return(SOURCE);
    let remaining = "(_, Flag::Off) -> 17u32,";
    assert_eq!(SOURCE.matches(remaining).count(), 1);
    let uncovered = SOURCE.replace(remaining, "(Flag::Off, Flag::Off) -> 17u32,");
    let (output, report) = program::invoke(&uncovered, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove the last guard covers every remaining arrival"),
        "{report}"
    );
}

#[test]
fn record_domain_patterns_test_membership_in_both_dispatch_forms() {
    let source = include_str!("../../fixtures/patterns/run/record_domain/main.omg");
    program::assert_silent_return(source);
    let wrong_carrier = source.replace("Header::Selected ->", "Other::Selected ->");
    let (output, report) = program::invoke(&wrong_carrier, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(report.contains("requires carrier `Other`"), "{report}");
}

#[test]
fn case_headed_let_patterns_run_when_live_facts_prove_irrefutability_and_refuse_otherwise() {
    const POSITIVE: &str = r#"
data Shape [copy] {
    case Circle(radius: u64);
    case Square(radius: u64);
    case Empty;
}

machine from_requires(shape: Shape) -> u64
requires shape in Shape::Circle
{
    let Shape::Circle { radius } = shape;
    radius
}

machine from_borrowed(shape: @Shape) -> u64
requires shape in Shape::Square
{
    let Shape::Square { radius } = shape;
    radius
}

machine from_guard(shape: Shape) -> u64 {
    transition shape in Shape::Circle {
        true -> extract(shape),
        false -> 0u64,
    }
    machine extract(proved: Shape) -> u64
    requires proved in Shape::Circle
    {
        let Shape::Circle { radius as r } = proved;
        let Shape::Circle { radius as _ } = proved;
        r
    }
}

machine from_empty(shape: Shape) -> u64
requires shape in Shape::Empty
{
    let Shape::Empty {} = shape;
    7u64
}

machine main() crashes? Trap {
    let c: Shape = Shape::Circle { radius: 11u64 };
    let Shape::Circle { radius as fresh } = c;
    let s: Shape = Shape::Square { radius: 19u64 };
    let e: Shape = Shape::Empty;
    let ok: bool8 = fresh == 11u64
        && from_requires(c) == 11u64
        && from_borrowed(@s) == 19u64
        && from_guard(c) == 11u64
        && from_empty(e) == 7u64;
    transition ok {
        true -> done(),
        false -> bad(),
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(POSITIVE);

    // Negative twin 1: binding a payload field without a fact proving the case.
    const UNPROVED_BIND: &str = r#"
data Shape [copy] {
    case Circle(radius: u64);
    case Empty;
}
machine read(shape: Shape) -> u64 {
    let Shape::Circle { radius } = shape;
    radius
}
machine main() { let _: u64 = read(Shape::Empty); }
"#;
    let (output, report) = program::invoke(UNPROVED_BIND, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("case `let` pattern requires live facts")
            || report.contains("cannot prove selected case"),
        "{report}"
    );

    // Negative twin 2: waiving all payload fields still requires live facts proving the case.
    const UNPROVED_WAIVE: &str = r#"
data Shape [copy] {
    case Circle(radius: u64);
    case Empty;
}
machine check(shape: Shape) -> u64 {
    let Shape::Circle { radius as _ } = shape;
    1u64
}
machine main() { let _: u64 = check(Shape::Empty); }
"#;
    let (output, report) = program::invoke(UNPROVED_WAIVE, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("case `let` pattern requires live facts"),
        "{report}"
    );

    // Negative twin 3: payload-free case without a fact proving the case.
    const UNPROVED_EMPTY: &str = r#"
data Shape [copy] {
    case Circle(radius: u64);
    case Empty;
}
machine check(shape: Shape) -> u64 {
    let Shape::Empty {} = shape;
    1u64
}
machine main() { let _: u64 = check(Shape::Circle { radius: 1u64 }); }
"#;
    let (output, report) = program::invoke(UNPROVED_EMPTY, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("case `let` pattern requires live facts"),
        "{report}"
    );
}
