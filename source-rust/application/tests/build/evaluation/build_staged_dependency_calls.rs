// Integration tests for staged Build dependency waits (`Build::prepare_dependency`), verifying preserved locals, loans, proof facts, open file cursors, host-issued tokens, reflection descriptors, and unused-declaration warnings across resumption.

#[path = "../../support/project.rs"]
mod project;

const CHECK_MAIN_ARGS: &[&str] = &["--check", "main.omg"];
const CHECK_BUILD_ARGS: &[&str] = &["--check", "build.omg"];
const CHECK_LINUX_BUILD_ARGS: &[&str] = &["--check", "--target", "linux_x86_64", "build.omg"];

fn host_target_name() -> &'static str {
    target::TargetProfile::host_if_supported()
        .expect("a hosted test target")
        .target_name()
}

fn host_target_name_if_supported() -> Option<&'static str> {
    target::TargetProfile::host_if_supported().map(|profile| profile.target_name())
}

fn fixture_for_host_target(fixture_source: &str) -> String {
    fixture_source.replace(
        "linux_x86_64::ProgramEntry",
        &format!("{}::ProgramEntry", host_target_name()),
    )
}

fn assert_report_contains_all(report: &str, expected_fragments: &[&str]) {
    for expected_fragment in expected_fragments {
        assert!(
            report.contains(expected_fragment),
            "missing expected fragment `{expected_fragment}`:\n{report}"
        );
    }
}

/// Render a staged-dependency `build.omg` that registers `"dep"` as `"kit"` and binds
/// the host `ProgramEntry` on completion.
fn staged_kit_build(
    product_name: &str,
    extra_header: &str,
    body_statements: &str,
    extra_declarations: &str,
) -> String {
    let target_name = host_target_name();
    format!(
        "use main.omg as app;\nuse counts.omg as counts;\n{extra_header}use {{omega}}/build/dependency.omg;\nmachine build(builder: @mutable BuildPlan) suspends? {{\n    builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n    mutable request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"dep\" }});\n    |dependency|::with_alias(@mutable request, \"kit\");\n    let registered: DependencyRegistration = Build::dependency(builder, request);\n{body_statements}\n    machine finish(builder: @mutable BuildPlan) {{ Build::bind(builder, {target_name}::ProgramEntry, |app|::main); }}\n    machine wrong(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Unselected; }}\n}}\n{extra_declarations}"
    )
}

/// Check code on both sides of a Product dependency wait. The local Build helper
/// supplies `helper_value` independently of the package whose preparation we await.
fn check_staged_wait(
    case_name: &str,
    before_wait: &str,
    after_wait: &str,
    helper_value: i32,
) -> (bool, String) {
    check_with_dependency_build(
        case_name,
        before_wait,
        after_wait,
        helper_value,
        "",
        CHECK_MAIN_ARGS,
    )
}

fn check_with_dependency_build(
    case_name: &str,
    before_wait: &str,
    after_wait: &str,
    helper_value: i32,
    dependency_body: &str,
    arguments: &[&str],
) -> (bool, String) {
    let target_name = host_target_name();
    let build_source = format!(
        "use main.omg as app;
use support/support.omg as amounts;

use {{omega}}/build/dependency.omg;
use {{omega}}/build/filesystem.omg as fs;
machine build(builder: @mutable BuildPlan)
suspends?
blocks?
{{
    builder.tests.disabled = true;
    mutable kit_request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"dep\" }});
    |dependency|::with_alias(@mutable kit_request, \"kit\");
    let kit_registered: DependencyRegistration = register(builder, kit_request);
{before_wait}
    suspends? Build::prepare_dependency(builder, kit_registered);
{after_wait}
    machine carried(builder: @mutable BuildPlan) {{
        Build::bind(builder, {target_name}::ProgramEntry, |app|::main);
    }}
    machine wrong(builder: @mutable BuildPlan) {{
        builder.product = BuildProduct::Unselected;
    }}
}}
machine register<'storage>(builder: @mutable BuildPlan<'storage>, request: DependencyDescription<'storage>) -> DependencyRegistration {{
    builder.product = BuildProduct::Application {{ name: \"staged\" }};
    Build::dependency(builder, request)
}}
machine needs_seven(value: i32)
requires value == 7
{{ }}
machine choose_amount(flag: bool8) -> i32
ensures result >= 7 && result <= 9
{{ transition flag {{ true -> 9, _ -> 7 }} }}
machine needs_range(value: i32) requires value >= 7 && value <= 9 {{ }}
machine initial_amount(builder: @mutable BuildPlan) -> i32 {{
    builder.tests.disabled = !builder.tests.disabled;
    3
}}
"
    );
    let helper_source = format!("public machine value() -> i32 {{ {helper_value} }}");
    check_project_with_support(
        case_name,
        &build_source,
        helper_value,
        dependency_body,
        Some(&helper_source),
        arguments,
    )
}

fn check_project(
    case_name: &str,
    build_source: &str,
    helper_value: i32,
    dependency_body: &str,
    arguments: &[&str],
) -> (bool, String) {
    check_project_with_support(
        case_name,
        build_source,
        helper_value,
        dependency_body,
        None,
        arguments,
    )
}

fn check_project_with_support(
    case_name: &str,
    build_source: &str,
    helper_value: i32,
    dependency_body: &str,
    support_source: Option<&str>,
    arguments: &[&str],
) -> (bool, String) {
    let counts_source = format!(
        "public data Number {{ value: i32; }}\npublic machine value() -> i32 {{ {helper_value} }}"
    );
    let dependency_build = format!(
        "machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: \"kit_package\" }};
{dependency_body}
}}
"
    );
    let dependency_main = format!(
        "public data Number {{ value: i32; }}
public machine v() -> i32 {{ {helper_value} }}
machine hidden() -> i32 {{ 7 }}
"
    );
    let scratch_directory = project::stage(
        case_name,
        &[
            ("main.omg", "machine main() { }\n"),
            ("build.omg", build_source),
            ("counts.omg", &counts_source),
            ("dep/build.omg", &dependency_build),
            ("dep/main.omg", &dependency_main),
        ],
    );
    if let Some(support_contents) = support_source {
        project::write(
            scratch_directory.path(),
            &[("support/support.omg", support_contents)],
        );
    }
    let output = if arguments.contains(&"--build-dir") {
        project::omega(scratch_directory.path(), arguments)
    } else {
        project::observe(scratch_directory.path(), arguments)
    };
    (output.status.success(), project::combined_output(&output))
}

fn assert_run_and_build_project(case_name: &str, build_source: &str, helper_value: i32) {
    for subcommand in ["run", "build"] {
        let (succeeded, report) = check_project(
            case_name,
            build_source,
            helper_value,
            "",
            &[subcommand, "build.omg"],
        );
        assert!(succeeded, "{report}");
    }
}

fn assert_run_and_build_wait(
    case_name: &str,
    before_wait: &str,
    after_wait: &str,
    helper_value: i32,
) {
    for subcommand in ["run", "build"] {
        let (succeeded, report) = check_with_dependency_build(
            case_name,
            before_wait,
            after_wait,
            helper_value,
            "",
            &[subcommand, "build.omg"],
        );
        assert!(succeeded, "{report}");
    }
}

fn assert_wait_check_succeeds(
    case_name: &str,
    before_wait: &str,
    after_wait: &str,
    helper_value: i32,
) {
    let (succeeded, report) = check_staged_wait(case_name, before_wait, after_wait, helper_value);
    assert!(succeeded, "{report}");
}

fn assert_wait_check_refused(
    case_name: &str,
    before_wait: &str,
    after_wait: &str,
    helper_value: i32,
    expected_fragments: &[&str],
) -> String {
    let (succeeded, report) = check_staged_wait(case_name, before_wait, after_wait, helper_value);
    assert!(!succeeded, "expected refusal:\n{report}");
    assert_report_contains_all(&report, expected_fragments);
    report
}

fn assert_project_refused(
    case_name: &str,
    build_source: &str,
    helper_value: i32,
    arguments: &[&str],
    expected_fragments: &[&str],
) -> String {
    let (succeeded, report) = check_project(case_name, build_source, helper_value, "", arguments);
    assert!(!succeeded, "expected refusal:\n{report}");
    assert_report_contains_all(&report, expected_fragments);
    report
}

/// The statements after the wait: call `callee`, and bind the entry only if
/// it returned 7 and the setting made before the wait is still set.
fn check_seven_and_disabled(callee: &str) -> String {
    format!(
        "    let seven: i32 = {callee}();
    transition seven == 7 && builder.tests.disabled {{
        true -> carried(builder),
        _ -> wrong(builder)
    }}"
    )
}

#[test]
fn an_anonymous_build_selects_its_own_constant() {
    let build_source = format!(
        r#"use main.omg as app;
const CHOSEN: bool8 = false;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "constant_custody" }};
    builder.tests.disabled = CHOSEN;
    Build::bind(builder, {}::ProgramEntry, |app|::main);
}}"#,
        host_target_name(),
    );
    let scratch_directory = project::stage(
        "anonymous-constant",
        &[
            ("build.omg", &build_source),
            ("main.omg", "machine main() {}"),
        ],
    );
    project::assert_omega_succeeds(scratch_directory.path(), CHECK_MAIN_ARGS);
}

#[test]
fn a_build_keeps_its_setting_while_it_waits_for_a_product_dependency() {
    assert_wait_check_succeeds(
        "called",
        "",
        &check_seven_and_disabled("|amounts|::value"),
        7,
    );
}

#[test]
fn the_build_uses_the_value_its_local_helper_returns_after_the_wait() {
    assert_wait_check_refused(
        "other-value",
        "",
        &check_seven_and_disabled("|amounts|::value"),
        8,
        &[
            "project role",
            "while resuming the Build after dependency preparation",
        ],
    );
}

#[test]
fn preparation_keeps_the_registration_and_its_live_shared_loan() {
    // The initializer registers the project role. Repeating it fails even
    // when it supplies the same name. The second wait authenticates the token.
    assert_wait_check_succeeds(
        "captured-registration",
        "    let held: @DependencyRegistration = @kit_registered;",
        "    suspends? Build::prepare_dependency(builder, $held);
    let seven: i32 = |amounts|::value();
    transition seven == 7 {
        true -> carried(builder),
        _ -> wrong(builder)
    }",
        7,
    );
}

#[test]
fn a_mutable_loan_still_names_the_original_local_after_a_wait() {
    assert_wait_check_succeeds(
        "mutable-local",
        "    mutable amount: i32 = 3;
    let loan: @mutable i32 = @mutable amount;",
        "    $loan = 7;
    transition amount == 7 {
        true -> carried(builder),
        _ -> wrong(builder)
    }",
        7,
    );
}

#[test]
fn a_build_uses_its_loan_and_local_helper_after_a_product_wait() {
    assert_wait_check_succeeds(
        "loan-and-import",
        "    let message: @[u8] = \"prepared\";
    let amount: i32 = 7;
    let held: @i32 = @amount;",
        &format!(
            "    builder.tests.disabled = $held == 7;\n    BuildLog::write_line(@mutable builder.log, message);\n{}",
            check_seven_and_disabled("|amounts|::value")
        ),
        7,
    );
}

#[test]
fn a_wait_preserves_the_proof_for_an_already_resolved_call() {
    assert_wait_check_succeeds(
        "retained-proof",
        "    let amount: i32 = 7;",
        &format!(
            "    needs_seven(amount);\n{}",
            check_seven_and_disabled("|amounts|::value")
        ),
        7,
    );
}

#[test]
fn a_prepared_call_and_an_earlier_borrow_are_visible_together() {
    assert_run_and_build_wait(
        "live-loan-and-package",
        r#"    mutable amount: i32 = initial_amount(builder);
    amount = 7;
    let held: @i32 = @amount;"#,
        r#"    let seven: i32 = |amounts|::value();
    needs_seven($held);
    transition seven == $held && !builder.tests.disabled {
        true -> carried(builder),
        _ -> wrong(builder)
    }"#,
        7,
    );
}

#[test]
fn a_write_through_the_loan_invalidates_the_value_proved_before_preparation() {
    assert_wait_check_refused(
        "overwritten-frame-fact",
        "    mutable amount: i32 = 7;\n    let held: @mutable i32 = @mutable amount;",
        r#"    let seven: i32 = |amounts|::value();
    $held = 8;
    needs_seven(amount);
    carried(builder);"#,
        7,
        &["cannot prove requires contract for call needs_seven"],
    );
}

#[test]
fn preparation_preserves_only_the_proved_range_of_a_local() {
    // At execution the flag selects 7. The checker has only the range from
    // the call, so only the first of these two contracts may use the value.
    for (callee, allowed) in [("needs_range", true), ("needs_seven", false)] {
        let (compiled, report) = check_staged_wait(
            callee,
            "    let amount: i32 = choose_amount(builder.optimizations.human_report != 0u8);",
            &format!(
                r#"    let seven: i32 = |amounts|::value();
    {callee}(amount);
    carried(builder);"#
            ),
            7,
        );
        assert_eq!(compiled, allowed, "{report}");
        if !allowed {
            assert_report_contains_all(
                &report,
                &["cannot prove requires contract for call needs_seven"],
            );
        }
    }
}

#[test]
fn build_helpers_are_checked_at_the_call_site_in_both_file_layouts() {
    let target_name = host_target_name();
    let helper_definitions = r"machine seven() -> i32 { read_count() }
    machine read_count() -> i32 { |counts|::value() }";
    for (layout, import_line, call_expr, nested_helpers, support_file, file_marker) in [
        (
            "nested",
            "use counts.omg as counts;",
            "seven()",
            helper_definitions,
            None,
            "build.omg:",
        ),
        (
            "imported",
            "use support/support.omg as support;",
            r"|support|::seven()",
            "",
            Some(format!(
                "use counts.omg as counts;\npublic {helper_definitions}"
            )),
            "support.omg:",
        ),
    ] {
        let build_source = format!(
            r#"use main.omg as app;
{import_line}
use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {{
    announce(builder);
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "dep" }});
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    let expected: i32 = 7;
    suspends? Build::prepare_dependency(builder, registered);
    let actual: i32 = {call_expr};
    transition actual == expected {{ true -> bind(builder), _ -> wrong(builder) }}
    machine announce(builder: @mutable BuildPlan) {{ set_role(builder); }}
    machine set_role(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Application {{ name: "staged" }}; }}
    machine bind(builder: @mutable BuildPlan) {{ Build::bind(builder, {target_name}::ProgramEntry, |app|::main); }}
    machine wrong(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Unselected; }}
    {nested_helpers}
}}
"#
        );
        for subcommand in ["run", "build"] {
            let run_case = |case_suffix: &str, build_text: &str, support_text: Option<&str>| {
                check_project_with_support(
                    &format!("helpers-{layout}-{case_suffix}"),
                    build_text,
                    7,
                    "",
                    support_text,
                    &[subcommand, "build.omg"],
                )
            };
            let (succeeded, output) = run_case("after", &build_source, support_file.as_deref());
            assert!(succeeded, "{layout}: {output}");

            let early_build = build_source.replace(
                "set_role(builder);",
                &format!("let early: i32 = {call_expr}; set_role(builder);"),
            );
            let (succeeded, output) = run_case("before", &early_build, support_file.as_deref());
            assert!(succeeded, "{layout}: {output}");

            // The helper file supplies both the type and the constructor from the start.
            for (form, expression) in [
                (
                    "annotation",
                    r"let item: |counts|::Number = |counts|::Number { value: 7 }; item.value",
                ),
                ("constructor", r"(|counts|::Number { value: 7 }).value"),
            ] {
                let rewrite_counts = |text: &str| text.replace(r"|counts|::value()", expression);
                let type_support = support_file.as_deref().map(rewrite_counts);
                for (timing, source_text) in [("after", &build_source), ("before", &early_build)] {
                    let (succeeded, output) = run_case(
                        &format!("{form}-{timing}"),
                        &rewrite_counts(source_text),
                        type_support.as_deref(),
                    );
                    assert!(succeeded, "{layout} {form}: {output}");
                }
            }

            for (case_suffix, unused_decl, call_unused, diagnostic) in [
                (
                    "unused-name",
                    r"machine unused() { let bad: i32 = |missing|::v(); }",
                    "unused(); ",
                    "no visible declaration in its source scope",
                ),
                (
                    "unused-overflow",
                    "machine unused(n: u64) -> u64 { n + 1u64 }",
                    "_ = unused(1u64); ",
                    "may overflow `u64`",
                ),
            ] {
                let declarations = format!("{helper_definitions}\n    {unused_decl}");
                let invalid_build = build_source.replace(helper_definitions, &declarations);
                // The entry file checks every declaration (including uncalled ones);
                // imported Build helper files enter through their demanded declarations.
                let invalid_support = support_file.as_ref().map(|body| {
                    body.replace(helper_definitions, &declarations).replace(
                        "|counts|::value()",
                        &format!("{call_unused}|counts|::value()"),
                    )
                });
                let (succeeded, output) =
                    run_case(case_suffix, &invalid_build, invalid_support.as_deref());
                assert!(
                    !succeeded
                        && output.contains(diagnostic)
                        && output.contains("unused`")
                        && output.contains(file_marker)
                        && !output.contains("while resuming"),
                    "{layout}: {output}"
                );
            }
        }
    }
}

#[test]
fn resumed_calls_use_proved_relations_between_the_captured_locals() {
    let extra_machines =
        "machine choose_amount(flag: bool8) -> i32 ensures result >= 7 && result <= 9 {
    transition flag { true -> 9, _ -> 7 }
}
machine next(n: i32) -> i32 requires n <= 9 ensures result > n { n + 1 }
machine require_related(a: i32, b: i32, larger: i32, flag: bool8, second: bool8, enabled: bool8)
requires a == b && a < larger && flag == second && enabled { }";
    // Both flags happen to be false at run time. Only copying the original
    // result establishes equality for every possible input.
    for (case_name, other_expr, accepted) in [
        ("copied-local", "amount", true),
        (
            "independent-local",
            "choose_amount(builder.optimizations.human_report != 0u8)",
            false,
        ),
    ] {
        let body_statements = format!(
            "    builder.tests.disabled = true;
    let flag: bool8 = builder.optimizations.human_report != 0u8;
    let second: bool8 = flag;
    let enabled: bool8 = true;
    let amount: i32 = choose_amount(!builder.tests.disabled);
    let expected: i32 = {other_expr};
    let larger: i32 = next(amount);
    suspends? Build::prepare_dependency(builder, registered);
    let seven: i32 = |counts|::value();
    require_related(amount, expected, larger, flag, second, enabled);
    suspends? Build::prepare_dependency(builder, registered);
    finish(builder);"
        );
        let build_source = staged_kit_build("staged", "", &body_statements, extra_machines);
        for subcommand in ["run", "build"] {
            let (succeeded, output) =
                check_project(case_name, &build_source, 7, "", &[subcommand, "build.omg"]);
            assert_eq!(succeeded, accepted, "{output}");
            if !accepted {
                assert_report_contains_all(
                    &output,
                    &["cannot prove requires contract for call require_related"],
                );
            }
        }
    }
}

#[test]
fn a_write_after_the_wait_conflicts_with_a_shared_loan_of_its_destination() {
    assert_wait_check_refused(
        "live-loan-conflict-in-extended-scope",
        "    mutable amount: i32 = 3;\n    let held: @i32 = @amount;",
        r#"    amount = |amounts|::value();
    transition $held == 3 { true -> carried(builder), _ -> wrong(builder) }"#,
        7,
        &["storage is changed while a conflicting reference remains live"],
    );
}

#[test]
fn a_live_loan_also_prevents_writes_before_preparation() {
    assert_wait_check_refused(
        "live-loan-conflict-in-prefix",
        "    mutable amount: i32 = 3;\n    let held: @i32 = @amount;\n    amount = 7;",
        r#"    let seven: i32 = |amounts|::value();
    transition $held == seven { true -> carried(builder), _ -> wrong(builder) }"#,
        7,
        &["storage is changed while a conflicting reference remains live"],
    );
}

#[test]
fn a_resumed_mutable_loan_updates_its_own_home() {
    assert_run_and_build_wait(
        "two-live-homes",
        r#"    let other: i32 = 3;
    mutable amount: i32 = 1;
    let held: @mutable i32 = @mutable amount;"#,
        r#"    let seven: i32 = |amounts|::value();
    $held = seven;
    transition amount == 7 && other == 3 { true -> carried(builder), _ -> wrong(builder) }"#,
        7,
    );
}

#[test]
fn registration_and_a_mutable_local_survive_the_same_preparation() {
    let after_wait = format!(
        "    $held = 7;\n    builder.tests.disabled = amount == 7;\n    suspends? Build::prepare_dependency(builder, kit_registered);\n{}",
        check_seven_and_disabled("|amounts|::value")
    );
    assert_run_and_build_wait(
        "registration-and-mutable-local",
        "    mutable amount: i32 = 3;\n    let held: @mutable i32 = @mutable amount;",
        &after_wait,
        7,
    );
}

#[test]
fn a_local_helper_can_run_before_the_build_releases_its_live_borrow() {
    assert_run_and_build_wait(
        "call-with-live-borrow",
        "    mutable amount: i32 = 3;\n    let held: @mutable i32 = @mutable amount;",
        "    let seven: i32 = |amounts|::value();\n    $held = seven;\n    suspends? Build::prepare_dependency(builder, kit_registered);\n    transition amount == 7 {\n        true -> carried(builder),\n        _ -> wrong(builder)\n    }",
        7,
    );
}

#[test]
fn a_build_keeps_the_byte_its_helper_read_before_preparation() {
    let build_source = staged_kit_build(
        "staged_byte_read",
        "machine middle(bytes: @[u8]) -> u8 requires bytes.length == 3 { bytes[1] }\n",
        r#"    let byte: u8 = middle("kit");
    suspends? Build::prepare_dependency(builder, registered);
    let seven: i32 = |counts|::value();
    transition byte == 105u8 && seven == 7 {
        true -> finish(builder),
        _ -> wrong(builder)
    }"#,
        "",
    );
    assert_run_and_build_project("byte-before-wait", &build_source, 7);
}

#[test]
fn a_field_borrow_survives_preparing_a_product_dependency() {
    let build_source = fixture_for_host_target(include_str!(
        "../../fixtures/build/run/borrowed_field_after_mount/build.omg"
    ));
    let conflict_source = build_source.replace("$held = seven;", "gauge.amount = seven;");
    for subcommand in ["run", "build"] {
        let (succeeded, report) = check_project(
            "borrowed-field",
            &build_source,
            7,
            "",
            &[subcommand, "build.omg"],
        );
        assert!(succeeded, "{report}");
        assert_project_refused(
            "borrowed-field-conflict",
            &conflict_source,
            7,
            CHECK_MAIN_ARGS,
            &["conflicting loans", "build.omg:21:11"],
        );
    }
}

#[test]
fn a_suspending_helper_returns_its_local_value_after_preparation() {
    let original = fixture_for_host_target(
        &include_str!("../../fixtures/build/run/borrowed_field_after_mount/build.omg")
            .replace("\r\n", "\n"),
    );
    let wait_statement = "suspends? Build::prepare_dependency(builder, registration);";
    let mut build_source = original.replace(
        &format!("{wait_statement}\n    let seven: i32 = helper_value();"),
        "let seven: i32 = suspends? ready(builder, registration);",
    );
    assert_ne!(build_source, original);
    build_source.push_str(&format!(
        "\nmachine ready(builder: @mutable BuildPlan, registration: DependencyRegistration) -> i32 suspends? {{\n    {wait_statement}\n    helper_value()\n}}\n"
    ));
    let wrong_source = build_source.replace(
        "machine helper_value() -> i32 { 7 }",
        "machine helper_value() -> i32 { 8 }",
    );
    assert_ne!(wrong_source, build_source);
    for subcommand in ["run", "build"] {
        let (succeeded, report) = check_project(
            "suspending-helper-result",
            &build_source,
            7,
            "",
            &[subcommand, "build.omg"],
        );
        assert!(succeeded, "{report}");
        assert_project_refused(
            "wrong-suspending-helper-result",
            &wrong_source,
            7,
            CHECK_MAIN_ARGS,
            &["project role"],
        );
    }
}

#[test]
fn a_transition_can_use_the_result_of_a_suspending_build_helper() {
    let template = staged_kit_build(
        "ready_subject",
        "",
        "    SUBJECT {\n        true -> finish(builder),\n        _ -> wrong(builder)\n    }",
        "machine ready(builder: @mutable BuildPlan, item: DependencyRegistration) -> bool8 suspends? {\n    suspends? Build::prepare_dependency(builder, item);\n    |counts|::value() == 7\n}\n",
    );
    let call_expr = "suspends? ready(builder, registered)";
    let direct_source = template.replace("SUBJECT", &format!("transition {call_expr}"));
    assert_project_refused(
        "unbound-subject",
        &direct_source,
        7,
        CHECK_MAIN_ARGS,
        &["transition-subject-call", "bind its result before dispatch"],
    );
    let bound_source = template.replace(
        "SUBJECT",
        &format!("let ready_now: bool8 = {call_expr};\n    transition ready_now"),
    );
    let local_source = bound_source
        .replace("transition ready_now", "match ready_now")
        .replace("    }\n    machine finish", "    };\n    machine finish");
    // The second subject can only be evaluated after the first one returns.
    let pair_source = template
        .replace(
            "SUBJECT",
            &format!("let ready_now: bool8 = {call_expr};\n    let count: i32 = |counts|::value();\n    transition (ready_now, count)"),
        )
        .replace("true ->", "(_, 7) ->")
        .replace("_ ->", "(_, _) ->");
    for (case_name, source_text) in [
        ("bound-subject", &bound_source),
        ("local-subject", &local_source),
        ("subsequent-subject", &pair_source),
    ] {
        assert_run_and_build_project(case_name, source_text, 7);
    }
    assert_project_refused(
        "false-subject",
        &local_source,
        8,
        CHECK_MAIN_ARGS,
        &["project role"],
    );
}

#[test]
fn a_helper_prepares_a_package_with_the_callers_borrow_still_live() {
    let original = fixture_for_host_target(include_str!(
        "../../fixtures/build/run/borrowed_field_after_mount/build.omg"
    ));
    let wait_statement = "suspends? Build::prepare_dependency(builder, registration);";
    for (case_name, calls_local) in [("helper-wait", false), ("helper-calls-local", true)] {
        let mut build_source =
            original.replace(wait_statement, "suspends? ready(builder, registration);");
        let body = if calls_local {
            "builder.tests.disabled = helper_value() == 7;"
        } else {
            ""
        };
        build_source.push_str(&format!(
            "\nmachine ready(builder: @mutable BuildPlan, registration: DependencyRegistration) suspends? {{\n    {wait_statement}\n    {body}\n}}\n"
        ));
        assert_run_and_build_project(case_name, &build_source, 7);
    }
}

#[test]
fn a_build_helper_can_use_its_imported_type_on_both_sides_of_a_wait() {
    let scratch_directory = project::stage(
        "prepared-helper-type",
        &[
            (
                "vendor/build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "scores" };
    }"#,
            ),
            ("types.omg", "public data Score = i32;"),
            ("vendor/main.omg", "public data Exported = i32;"),
            ("main.omg", "machine main() {}"),
            (
                "support/helpers.omg",
                r#"use types.omg as types;
public machine score() -> i32 {
    let seven: |types|::Score = 7;
    seven
}"#,
            ),
        ],
    );
    let project_root = scratch_directory.path();
    let build_source = r#"use main.omg as app;
use support/helpers.omg as support;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "prepared_type" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "vendor" });
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    suspends? Build::prepare_dependency(builder, registered);
    let score: i32 = |support|::score();
    transition score == 7 { true -> finish(builder), _ -> wrong(builder) }
    machine finish(builder: @mutable BuildPlan) { Build::bind(builder, HOST::ProgramEntry, |app|::main); }
    machine wrong(builder: @mutable BuildPlan) { builder.product = BuildProduct::Unselected; }
}"#
    .replace("HOST", host_target_name());
    let wait_line = "    suspends? Build::prepare_dependency(builder, registered);\n";
    let call_line = "    let score: i32 = |support|::score();\n";
    let early_build = build_source.replace(
        &format!("{wait_line}{call_line}"),
        &format!("{call_line}{wait_line}"),
    );
    assert_ne!(early_build, build_source);
    for subcommand in ["run", "build"] {
        for program in [&build_source, &early_build] {
            project::write(project_root, &[("build.omg", program)]);
            let output = project::observe(project_root, &[subcommand, "build.omg"]);
            project::assert_output_succeeds(&output, subcommand);
        }
    }
}

#[test]
fn each_transition_arm_can_prepare_its_own_dependency() {
    let scratch_directory = project::stage(
        "alternative-preparations",
        &[("app/main.omg", "machine main() {}")],
    );
    let app_root = scratch_directory.path().join("app");
    for (directory, package_name, value) in
        [("left_vendor", "alpha", 7), ("right_vendor", "beta", 13)]
    {
        let module_source = format!("public machine value() -> i32 {{ {value} }}");
        let package_build = format!(
            "machine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: \"{package_name}\" }}; }}"
        );
        project::write(
            scratch_directory.path(),
            &[
                (&format!("app/{package_name}.omg"), &module_source),
                (&format!("{directory}/build.omg"), &package_build),
                (&format!("{directory}/main.omg"), &module_source),
            ],
        );
    }
    let build_template = r#"use main.omg as app;
use alpha.omg as alpha;
use beta.omg as beta;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "alternatives" };
    builder.tests.disabled = FLAG;
    transition builder.tests.disabled {
        true -> suspends? left(builder),
        _ -> suspends? right(builder)
    }
    machine left(builder: @mutable BuildPlan) suspends? {
        let item: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../left_vendor" }));
        suspends? Build::prepare_dependency(builder, item);
        let actual: i32 = |alpha|::value();
        transition actual == 7 { true -> done(builder), _ -> wrong(builder) }
    }
    machine right(builder: @mutable BuildPlan) suspends? {
        let item: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../right_vendor" }));
        suspends? Build::prepare_dependency(builder, item);
        let actual: i32 = |beta|::value();
        transition actual == 13 { true -> done(builder), _ -> wrong(builder) }
    }
    machine done(builder: @mutable BuildPlan) { Build::bind(builder, HOST::ProgramEntry, |app|::main); }
    machine wrong(builder: @mutable BuildPlan) { builder.product = BuildProduct::Unselected; }
}"#
    .replace("HOST", host_target_name());
    for (flag, inject_unused_error) in [("true", false), ("false", false), ("true", true)] {
        let mut selected_build = build_template.replace("FLAG", flag);
        if inject_unused_error {
            selected_build.push_str("\nmachine unused(n: u64) -> u64 { n + 1u64 }\n");
        }
        project::write(&app_root, &[("build.omg", &selected_build)]);
        for subcommand in ["run", "build"] {
            let output = project::observe(&app_root, &[subcommand, "build.omg"]);
            if inject_unused_error {
                project::assert_output_refused(&output, &["may overflow", "unused"], subcommand);
            } else {
                project::assert_output_succeeds(&output, subcommand);
            }
        }
    }
}

#[test]
fn resumption_preserves_arithmetic_and_float_contracts() {
    let build_source = staged_kit_build(
        "staged_proofs",
        "",
        "    let start: i32 = pick(builder.tests.disabled);
    let after: i32 = increment(start);
    let measured: f64 = reading(builder.optimizations.human_report != 0u8);
    suspends? Build::prepare_dependency(builder, registered);
    let value: i32 = |counts|::value();
    require_step(start, after);
    require_small(measured);
    finish(builder);",
        "machine pick(flag: bool8) -> i32 ensures result >= 7 && result <= 9 { transition flag { true -> 7, _ -> 9 } }
machine increment(value: i32) -> i32 requires value <= 9 ensures result == value + 1 { value + 1 }
machine require_step(start: i32, after: i32) requires start <= 9 && after == start + 1 {}
machine reading(flag: bool8) -> f64 ensures result >= 0.0 && result <= 0.5 { transition flag { true -> 0.25, _ -> 0.5 } }
machine require_small(x: f64) requires x >= 0.0 && x <= 0.5 {}
",
    );
    for subcommand in ["run", "build"] {
        let (succeeded, report) = check_project(
            "staged-proof",
            &build_source,
            7,
            "",
            &[subcommand, "build.omg"],
        );
        assert!(succeeded, "{report}");
        for (case_name, before_snippet, after_snippet, contract_name) in [
            (
                "staged-proof-arithmetic",
                "increment(start)",
                "increment(pick(builder.optimizations.human_report != 0u8))",
                "require_step",
            ),
            (
                "staged-proof-float",
                "reading(builder.optimizations.human_report != 0u8)",
                "0.75",
                "require_small",
            ),
        ] {
            let expected = format!("cannot prove requires contract for call {contract_name}");
            assert_project_refused(
                case_name,
                &build_source.replace(before_snippet, after_snippet),
                7,
                &[subcommand, "build.omg"],
                &[&expected],
            );
        }
    }
}

#[test]
fn only_the_selected_transition_arm_waits_for_its_dependency() {
    let build_template = staged_kit_build(
        "conditional",
        "const CHOSEN: bool8 = FLAG;\n",
        "    builder.tests.disabled = CHOSEN;
    transition builder.tests.disabled {
        true -> suspends? ready(builder, registered),
        _ -> finish(builder)
    }
    machine ready(builder: @mutable BuildPlan, registered: DependencyRegistration) suspends? {
        suspends? Build::prepare_dependency(builder, registered);
        let value: i32 = |counts|::value();
        transition value == 7 { true -> finish(builder), _ -> wrong(builder) }
    }",
        "",
    );
    for (flag, helper_value) in [("true", 7), ("false", 8)] {
        assert_run_and_build_project(
            &format!("conditional-wait-{flag}"),
            &build_template.replace("FLAG", flag),
            helper_value,
        );
    }
    let wrong_local = build_template.replace("FLAG", "false").replace(
        r"let value: i32 = |counts|::value();",
        r"let value: i32 = |counts|::value(); let wrong_type: i32 = true;",
    );
    assert_project_refused(
        "conditional-skip-known-type",
        &wrong_local,
        8,
        CHECK_MAIN_ARGS,
        &["wrong_type", "requires `i32`"],
    );
    let unchecked = format!(
        "{}\nmachine unused(n: u64) -> u64 {{ n + 1u64 }}",
        build_template.replace("FLAG", "false")
    );
    assert_project_refused(
        "conditional-skip-unused",
        &unchecked,
        8,
        CHECK_MAIN_ARGS,
        &["may overflow", "unused"],
    );
    assert_project_refused(
        "conditional-wait-bad",
        &build_template.replace("FLAG", "true"),
        8,
        CHECK_MAIN_ARGS,
        &["project role"],
    );
}

#[test]
fn an_open_reader_and_writer_keep_their_cursor_and_staged_bytes_across_preparation() {
    let before_wait = r#"    let opened: |fs|::OpenResult = blocks? |fs|::open("support/support.omg");
    let reader: |fs|::File = extract_file(opened);
    mutable first: [u8; 1] = [0u8];
    let first_read: |fs|::IoResult = blocks? |fs|::read(reader, @mutable first[..], 1u64);
    let saw_first: bool8 = read_is_one(first_read) && first[0] == 112u8;
    let promised: RequiredOutput = Build::require_artifact(builder, "joined.txt");
    let output: BuildPath = Build::output_path(builder, "joined.txt");
    _ = blocks? |fs|::write_all("joined.txt", "machine joined() -> i32 { 7i32 }");"#;
    let after_wait = r#"    let selected: i32 = |amounts|::value();
    mutable second: [u8; 1] = [0u8];
    let second_read: |fs|::IoResult = blocks? |fs|::read(reader, @mutable second[..], 1u64);
    _ = blocks? |fs|::close(reader);
    let ready: bool8 = selected == 7 && saw_first && read_is_one(second_read) && second[0] == 117u8;
    let completion: OutputCompletion = Build::complete_artifact(builder, promised, output);
    transition completion {
        OutputCompletion::Sealed { receipt } -> checked(builder, ready),
        OutputCompletion::Retry { obligation, file } -> failed(builder, obligation)
    }
    machine extract_file(result: |fs|::OpenResult) -> |fs|::File {
        transition result {
            |fs|::OpenResult::Ok { file } -> file,
            |fs|::OpenResult::Error { kind } -> invalid_file()
        }
    }
    machine invalid_file() -> |fs|::File {
        |fs|::File { handle: 0u64 }
    }
    machine read_is_one(result: |fs|::IoResult) -> bool8 {
        transition result {
            |fs|::IoResult::Ok { count } -> (count == 1u64),
            |fs|::IoResult::Error { kind } -> false
        }
    }
    machine failed(builder: @mutable BuildPlan, obligation: RequiredOutput) {
        Build::fail_artifact(builder, obligation, "staged bytes did not settle");
    }
    machine checked(builder: @mutable BuildPlan, ready: bool8) {
        transition ready {
            true -> carried(builder), _ -> wrong(builder)
        }
    }"#;
    let forged_after = after_wait.replace("promised, output);", "promised, BuildPath {});");
    for subcommand in ["run", "build"] {
        let (succeeded, report) = check_with_dependency_build(
            "open-files-across-mount",
            before_wait,
            after_wait,
            7,
            "",
            &[subcommand, "build.omg"],
        );
        assert!(succeeded, "{report}");
        let output_directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "open-writer-completed-output",
            false,
        )
        .unwrap();
        let (built, report) = check_with_dependency_build(
            "open-files-export",
            before_wait,
            after_wait,
            7,
            "",
            &[
                "build",
                "--build-dir",
                output_directory.path().to_str().unwrap(),
                "build.omg",
            ],
        );
        assert!(built, "{report}");
        let completed_root = report
            .lines()
            .find_map(|line| line.strip_prefix("published completed build outputs to "))
            .expect("the Build must export the file it completed");
        assert_eq!(
            std::fs::read(std::path::Path::new(completed_root).join("files/joined.txt")).unwrap(),
            b"machine joined() -> i32 { 7i32 }",
        );

        let (succeeded, report) = check_with_dependency_build(
            "unissued-output-path-after-mount",
            before_wait,
            &forged_after,
            7,
            "",
            CHECK_BUILD_ARGS,
        );
        assert!(
            !succeeded && report.contains("filesystem value was not issued by this activation"),
            "{report}"
        );
    }
}

#[test]
fn an_issued_output_keeps_its_borrowed_path_and_obligation_across_preparation() {
    let build_source = fixture_for_host_target(include_str!(
        "../../fixtures/build/run/required_output_after_mount/build.omg"
    ));
    let forged_source = build_source.replace("obligation, checked);", "obligation, BuildPath {});");
    assert_ne!(forged_source, build_source);
    for subcommand in ["run", "build"] {
        let (succeeded, report) = check_project(
            "issued-output-after-wait",
            &build_source,
            7,
            "",
            &[subcommand, "build.omg"],
        );
        assert!(succeeded, "{report}");

        // Settling the same obligation with a fresh, guest-constructed path must fail.
        let report = assert_project_refused(
            "unissued-output-after-wait",
            &forged_source,
            7,
            CHECK_BUILD_ARGS,
            &[
                "Build filesystem value was not issued by this activation",
                "build.omg:17:",
            ],
        );
        assert!(
            !report.contains("ExecutionSite") && !report.contains("EffectRejected"),
            "{report}"
        );
    }
}

#[test]
fn copies_of_an_issued_registration_still_name_the_same_request_after_a_wait() {
    assert_wait_check_succeeds(
        "copied-registration-after-mount",
        "    let copy: DependencyRegistration = kit_registered;\n    let held: @DependencyRegistration = @copy;",
        &format!(
            "    builder.tests.disabled = |amounts|::value() == 7;\n    suspends? Build::prepare_dependency(builder, $held);\n    suspends? Build::prepare_dependency(builder, kit_registered);\n{}",
            check_seven_and_disabled("|amounts|::value"),
        ),
        7,
    );
}

#[test]
fn a_local_call_after_a_wait_does_not_end_a_live_shared_borrow() {
    let report = assert_wait_check_refused(
        "conflict-after-mounted-call",
        "    mutable amount: i32 = 3;\n    let held: @i32 = @amount;",
        "    let seven: i32 = |amounts|::value();\n    amount = seven;\n    builder.tests.disabled = $held == 7;",
        7,
        &[
            "storage is changed while a conflicting reference remains live",
            "build.omg:18:14",
        ],
    );
    assert!(
        !report.contains("while resuming the Build after dependency preparation"),
        "{report}"
    );
}

#[test]
fn a_user_record_named_dependency_registration_keeps_its_own_fields() {
    let target_name = host_target_name();
    let build_source = format!(
        r#"use main.omg as app;
use counts.omg as counts;
use support/support.omg as issued;
data DependencyRegistration [copy] {{ mark: u32; }}
use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {{
    builder.product = BuildProduct::Application {{ name: "staged" }};
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "dep" }});
    |dependency|::with_alias(@mutable request, "kit");
    let shadow: DependencyRegistration = DependencyRegistration {{ mark: 7u32 }};
    let real: |issued|::IssuedRegistration = Build::dependency(builder, request);
    suspends? Build::prepare_dependency(builder, real);
    builder.tests.disabled = shadow.mark == 7u32;
    let seven: i32 = |counts|::value();
    transition seven == 7 && builder.tests.disabled {{
        true -> carried(builder), _ -> wrong(builder)
    }}
    machine carried(builder: @mutable BuildPlan) {{ Build::bind(builder, {target_name}::ProgramEntry, |app|::main); }}
    machine wrong(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Unselected; }}
}}
"#
    );
    let (succeeded, report) = check_project_with_support(
        "same-spelled-user-record",
        &build_source,
        7,
        "",
        Some("public data IssuedRegistration = DependencyRegistration;"),
        CHECK_MAIN_ARGS,
    );
    assert!(succeeded, "{report}");
}

#[test]
fn resumption_cannot_turn_a_guest_value_into_an_issued_registration() {
    let fake_registration = "    let fake: DependencyRegistration = DependencyRegistration {};\n    let held: @DependencyRegistration = @fake;";
    let replaced_registration = "    mutable slot: DependencyRegistration = kit_registered;\n    slot = DependencyRegistration {};\n    let held: @DependencyRegistration = @slot;";
    let mounted_call = "    builder.tests.disabled = |amounts|::value() == 7;\n";
    for (case_name, before_wait, use_dependency) in [
        ("forged-registration", fake_registration, ""),
        ("forged-after-mount", fake_registration, mounted_call),
        (
            "overwritten-before-mount",
            replaced_registration,
            mounted_call,
        ),
    ] {
        assert_wait_check_refused(
            case_name,
            before_wait,
            &format!("{use_dependency}    suspends? Build::prepare_dependency(builder, $held);"),
            7,
            &["requires a registration this activation issued"],
        );
    }
}

#[test]
fn a_write_conflicting_with_a_loan_that_crosses_a_wait_is_refused() {
    assert_wait_check_refused(
        "conflicting-write",
        "    mutable amount: i32 = 3;
    let loan: @i32 = @amount;",
        "    amount = 7;
    transition $loan == 3 {
        true -> carried(builder),
        _ -> wrong(builder)
    }",
        7,
        &["storage is changed while a conflicting reference remains live"],
    );
}

#[test]
fn a_preparation_refuses_shadowing_before_the_first_build_effects() {
    assert_wait_check_refused(
        "duplicate-local",
        "    builder.product = BuildProduct::Application { name: \"second_role\" };
    let seven: i32 = 1;",
        &check_seven_and_disabled("|amounts|::value"),
        7,
        &[
            "an earlier local with this name is still visible",
            "build.omg:17:9",
        ],
    );
}

#[test]
fn a_local_resolution_error_after_a_wait_is_reported_before_the_dependency_runs() {
    let (compiled, report) = check_with_dependency_build(
        "duplicate-after-wait",
        "    let amount: i32 = 7;",
        "    let seven: i32 = 7;
    let seven: i32 = 9;
    needs_seven(amount);",
        7,
        "    unknown_in_dependency();",
        CHECK_MAIN_ARGS,
    );
    assert!(!compiled, "{report}");
    assert_report_contains_all(&report, &["duplicate local data `seven`"]);
    assert!(
        !report.contains("while resuming") && !report.contains("while preparing the dependency"),
        "{report}"
    );
}

#[test]
fn a_build_can_call_its_local_helper_before_and_after_a_product_wait() {
    assert_wait_check_succeeds(
        "helper-before-and-after",
        "    let early: i32 = |amounts|::value();",
        "    let late: i32 = |amounts|::value();
    transition early == 7 && early == late { true -> carried(builder), _ -> wrong(builder) }",
        7,
    );
}

#[test]
fn a_product_dependency_is_not_selectable_from_the_build() {
    let report = assert_wait_check_refused(
        "product-dependency",
        "    mutable lib_request: DependencyDescription = |dependency|::from_source(Source::Path { location: \"dep\" });
    |dependency|::with_alias(@mutable lib_request, \"lib\");
    let lib_registered: DependencyRegistration = Build::dependency(builder, lib_request);",
        &check_seven_and_disabled("|lib|::v"),
        7,
        &[
            concat!(
                "this call has no visible declaration in its source scope: ",
                "an unknown machine name is an error wherever it appears, ",
                "in a statement that never executes as in any other"
            ),
            "while reading the signature of `build`",
        ],
    );
    let location = report.lines().map(str::trim).find_map(|line| {
        line.strip_prefix("at ")
            .and_then(|position| position.strip_suffix(":18:22"))
    });
    // `project::stage` names the directory `omega-<name>-<pid>-<sequence>`.
    let staged_prefix = format!("omega-product-dependency-{}-", std::process::id());
    let in_staged_project = |path_text: &str| {
        let path = std::path::Path::new(path_text);
        path.file_name() == Some("build.omg".as_ref())
            && path
                .parent()
                .and_then(std::path::Path::file_name)
                .and_then(std::ffi::OsStr::to_str)
                .is_some_and(|directory| {
                    directory
                        .strip_prefix(&staged_prefix)
                        .is_some_and(|sequence| sequence.parse::<u64>().is_ok())
                })
    };
    assert!(
        location.is_some_and(in_staged_project),
        "the refusal identifies the call through a Product-only dependency: {report}"
    );
}

#[test]
fn a_dependency_build_error_reports_the_childs_source() {
    let (compiled, report) = check_with_dependency_build(
        "invalid-dependency-build",
        "",
        &check_seven_and_disabled("|amounts|::value"),
        7,
        "    unknown();",
        CHECK_MAIN_ARGS,
    );
    assert!(!compiled, "{report}");
    let prefix = "machine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"kit_package\" };\n    ";
    let expected_span = format!(
        "source bytes {}..{}",
        prefix.len(),
        prefix.len() + "unknown".len()
    );
    let expected_path = format!(
        "{}:3:5",
        std::path::Path::new("dep").join("build.omg").display()
    );
    assert_report_contains_all(
        &report,
        &[
            "this call has no visible declaration in its source scope",
            "during lowered-form checking while preparing the dependency",
            &expected_span,
            &expected_path,
        ],
    );
}

#[test]
fn preparation_makes_a_product_dependency_ready_only_for_its_product() {
    let Some(target_name) = host_target_name_if_supported() else {
        return;
    };
    let scratch_directory = project::stage(
        "prepared-product-scope",
        &[
            (
                "vendor/build.omg",
                r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "kit" }; }"#,
            ),
            ("vendor/main.omg", "public machine value() -> i32 { 7 }"),
            (
                "main.omg",
                r#"use {kit}/main.omg as kit;
machine main() crashes? Trap {
    match |kit|::value() == 7 {
        true -> pass(),
        _ -> wrong()
    };
}
machine pass() {}
machine wrong() crashes? Trap { crash Trap; }
"#,
            ),
        ],
    );
    let project_root = scratch_directory.path();
    let build_source = r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "prepared_product" };
    let registered: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "vendor" }));
    suspends? Build::prepare_dependency(builder, registered);
    Build::bind(builder, HOST_TARGET::ProgramEntry, |app|::main);
}
"#
    .replace("HOST_TARGET", target_name);
    let leaked_build = format!(
        "use {{kit}}/main.omg as kit;\n{}",
        build_source.replace(
            "    Build::bind",
            "    let leaked: i32 = |kit|::value();\n    Build::bind"
        )
    );
    let unknown_build = leaked_build
        .replace(
            "use {kit}/main.omg as kit;",
            "use {kitchen}/main.omg as kitchen;",
        )
        .replace("|kit|::value()", "|kitchen|::value()");
    for subcommand in ["run", "build"] {
        project::write(project_root, &[("build.omg", &build_source)]);
        project::assert_output_succeeds(
            &project::observe(project_root, &[subcommand, "build.omg"]),
            subcommand,
        );
        for (rejected_source, missing_import) in [
            (
                &leaked_build,
                "Build import `{kit}/main.omg as kit` has no supplied source",
            ),
            (
                &unknown_build,
                "Build import `{kitchen}/main.omg as kitchen` has no supplied source",
            ),
        ] {
            project::write(project_root, &[("build.omg", rejected_source)]);
            project::assert_output_refused(
                &project::observe(project_root, &[subcommand, "build.omg"]),
                &[missing_import, "build.omg:1:5"],
                subcommand,
            );
        }
    }
}

#[test]
fn build_compares_bytes_and_payload_free_cases_for_inequality() {
    let build_source = r#"data Status { case Ready; case Empty; }
machine build(builder: @mutable BuildPlan) crashes? Trap {
    builder.product = BuildProduct::Package { name: "comparison" };
    let current: Status = Status::Ready;
    transition "alpha" != "beta" && "alpha" == "alpha" && ("alpha" != "alpha") == false
        && current != Status::Empty && current == Status::Ready && (current != Status::Ready) == false {
        true -> done(), false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    let (succeeded, report) = check_project(
        "structural-inequality",
        build_source,
        7,
        "",
        CHECK_BUILD_ARGS,
    );
    assert!(succeeded, "{report}");
}

#[test]
fn reflection_retains_the_selected_requirement_and_record_member() {
    let build_source = r#"use {kit}/main.omg as api;
use {omega}/language/core/types/reflect.omg as describe;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) crashes? Trap {
    builder.product = BuildProduct::Package { name: "descriptors" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable request, "kit");
    _ = Build::dependency(builder, request);
    let table: |describe|::ParameterInfo = |describe|::parameter(|api|::Query::invoke::table);
    let field: |describe|::FieldInfo = |describe|::field(|api|::Table::invoke);
    transition table.declaration_position == 1u64 && field.declaration_position == 1u64
        && field.name == "invoke" && table.requirement_application != ""
        && table.parameter_identity != "" && table.qualified_type != ""
        && field.owner_application != "" && field.member_identity != ""
        && table.parameter_identity != field.member_identity
        && table.source_revision != "" && table.source_revision == field.source_revision {
        true -> done(), false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    let declarations = r#"public data Table { padding: u64; invoke: address; }
public boundary trait Query {
    machine invoke(seed: u64, table: @Table) -> u64 reaches none;
}"#;
    let run_reflection = |case_name: &str, plan_source: &str, dep_source: &str| {
        project::check(
            case_name,
            &[
                ("build.omg", plan_source),
                ("main.omg", "machine main() {}"),
                (
                    "dep/build.omg",
                    r#"machine build(builder: @mutable BuildPlan) {
                    builder.product = BuildProduct::Package { name: "kit" };
                }"#,
                ),
                ("dep/main.omg", dep_source),
            ],
            CHECK_BUILD_ARGS,
        )
    };
    let (succeeded, report) = run_reflection("direct-members", build_source, declarations);
    assert!(succeeded, "{report}");

    let wrong_selector = build_source.replace("Query::invoke::table", "Table::invoke");
    let (succeeded, report) = run_reflection("field-is-not-formal", &wrong_selector, declarations);
    assert!(!succeeded && report.contains("names no formal"), "{report}");

    let private_declarations = declarations.replace("public boundary", "boundary");
    let (succeeded, report) =
        run_reflection("private-requirement", build_source, &private_declarations);
    assert!(!succeeded && report.contains("not visible"), "{report}");
}

#[test]
fn reflection_can_describe_a_product_file_without_a_host_import() {
    let build_source = r#"use {kit}/main.omg as api;
use {omega}/language/core/types/reflect.omg as describe;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) crashes? Trap {
    builder.product = BuildProduct::Package { name: "query" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable request, "kit");
    _ = Build::dependency(builder, request);
    let field: |describe|::FieldInfo = |describe|::field(|api|::Number::value);
    transition field.name == "value" && field.declaration_position == 0u64 {
        true -> done(), false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    let check_inputs = [
        "--check",
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    let (succeeded, report) =
        check_project("described-product-file", build_source, 7, "", &check_inputs);
    assert!(succeeded, "{report}");
    let host_call_build =
        build_source.replace("    let field:", "    _ = |api|::v();\n    let field:");
    assert_project_refused(
        "described-file-is-not-host-code",
        &host_call_build,
        7,
        &check_inputs,
        &["Build import `{kit}/main.omg as api` has no supplied source"],
    );
}

#[test]
fn an_unused_unbound_import_warns_once_at_the_authored_name() {
    let build_source = "use {absent}/helper.omg as missing;\nuse later.omg;\nuse main.omg as present;\nuse main.omg as entry;\nmachine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Application { name: \"never_used\" }; Build::bind(builder, linux_x86_64::ProgramEntry, |entry|::main); }\n";
    let scratch_directory = project::stage(
        "unused-file-import",
        &[
            ("main.omg", "machine main() {}"),
            ("build.omg", build_source),
        ],
    );
    let report = project::assert_omega_succeeds(scratch_directory.path(), CHECK_LINUX_BUILD_ARGS);
    for expected_name in ["missing", "later", "present"] {
        assert_eq!(
            report
                .matches(&format!("unused file import `{expected_name}`"))
                .count(),
            1,
            "{report}"
        );
    }
    assert!(
        !report.contains("unused file import `entry`") && report.contains("build.omg:1:5"),
        "{report}"
    );
}

#[test]
fn a_wait_cannot_add_a_library_to_the_checked_build() {
    let Some(target_name) = host_target_name_if_supported() else {
        return;
    };
    let build_source = r#"use main.omg as app;
use {kit}/main.omg as chosen;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "fixed_imports" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    suspends? Build::prepare_dependency(builder, registered);
    let value: i32 = |chosen|::v();
    Build::bind(builder, HOST::ProgramEntry, |app|::main);
}"#
    .replace("HOST", target_name);
    let check_case = |case_name, source_text: &str| {
        check_project_with_support(
            case_name,
            source_text,
            7,
            "",
            Some("public machine v() -> i32 { 7 }"),
            CHECK_MAIN_ARGS,
        )
    };
    let (succeeded, report) = check_case(
        "local-helper",
        &build_source.replace("{kit}/main.omg", "support/support.omg"),
    );
    assert!(succeeded, "{report}");
    for (case_name, source_text) in [
        ("product-only", build_source.clone()),
        (
            "self-registration",
            build_source.replace("Build::dependency(", "Build::build_dependency("),
        ),
    ] {
        let (succeeded, report) = check_case(case_name, &source_text);
        assert!(!succeeded, "{report}");
        assert_report_contains_all(
            &report,
            &[
                "Build import `{kit}/main.omg as chosen` has no supplied source",
                "build.omg:2:5",
            ],
        );
    }
}

#[test]
fn a_build_binds_its_products_file_without_being_able_to_call_it() {
    let Some(target_name) = host_target_name_if_supported() else {
        return;
    };
    let scratch_directory = project::stage(
        "product-file-operand",
        &[
            (
                "vendor/build.omg",
                r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "kit" }; }"#,
            ),
            ("vendor/entry.omg", "public machine start() {}"),
            (
                "main.omg",
                "machine unreachable() crashes Trap { crash Trap; }",
            ),
        ],
    );
    let project_root = scratch_directory.path();
    let build_source = r#"use {kit}/entry.omg as selected;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "product_file" };
    let registered: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "vendor" }));
    suspends? Build::prepare_dependency(builder, registered);
    Build::bind(builder, HOST::ProgramEntry, |selected|::start);
}"#
    .replace("HOST", target_name);
    let with_unused = format!("use {{absent}}/other.omg as unused;\n{build_source}");
    let called_build = build_source.replace(
        "    Build::bind",
        "    |selected|::start();\n    Build::bind",
    );
    for subcommand in ["run", "build"] {
        project::write(project_root, &[("build.omg", &build_source)]);
        project::assert_output_succeeds(
            &project::observe(project_root, &[subcommand, "build.omg"]),
            subcommand,
        );

        project::write(project_root, &[("build.omg", &with_unused)]);
        let report = project::assert_output_succeeds(
            &project::observe(project_root, CHECK_BUILD_ARGS),
            "unused import warning check",
        );
        assert!(
            report.matches("unused file import `unused`").count() == 1
                && !report
                    .contains("Build import `{kit}/entry.omg as selected` has no supplied source"),
            "{report}"
        );

        project::write(project_root, &[("build.omg", &called_build)]);
        project::assert_output_refused(
            &project::observe(project_root, CHECK_BUILD_ARGS),
            &[
                "Build import `{kit}/entry.omg as selected` has no supplied source",
                "build.omg:1:5",
            ],
            "called product file refusal",
        );
    }
}

#[test]
fn unused_private_declarations_warn_once_and_preserve_used_roots() {
    let build_source = r#"use main.omg as app;

machine used_build_helper() -> u32 { 1u32 }
machine dead_build_helper() -> u32 { 2u32 }

machine build(builder: @mutable BuildPlan) {
    let _: u32 = used_build_helper();
    builder.product = BuildProduct::Application { name: "unused_decl_check" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let main_source = r#"const USED_CONST: u32 = 1u32;
const DEAD_CONST: u32 = 2u32;

data UsedData [copy] { value: u32; }
data DeadData [copy] { value: u32; }

domain u32::UsedDomain requires self > 0u32;
domain u32::DeadDomain requires self > 0u32;

machine used_generic<T>(x: T) -> T { x }
machine dead_generic<T>(x: T) -> T { x }

machine used_helper(x: u32 in UsedDomain) -> u32 { x as -UsedDomain }
machine dead_helper() -> u32 { 7u32 }

machine island_a() -> u32 { island_b() }
machine island_b() -> u32 { 3u32 }

machine contract_only(x: u32) -> bool8 { x > 0u32 }
machine guarded(x: u32) -> u32 requires contract_only(x) { x }

machine helper_for_public() -> u32 { 9u32 }
public machine exported_api() -> u32 { helper_for_public() }

machine main() {
    let item: UsedData = UsedData { value: USED_CONST };
    let val: u32 = used_generic::<u32>(item.value);
    let first: u32 = used_helper(USED_CONST as +UsedDomain);
    let second: u32 = guarded(USED_CONST);
    let _: u32 = val;
}
"#;
    let scratch_directory = project::stage(
        "unused-private-declarations",
        &[("main.omg", main_source), ("build.omg", build_source)],
    );
    let report = project::assert_omega_succeeds(scratch_directory.path(), CHECK_LINUX_BUILD_ARGS);
    for expected_warning in [
        "unused machine `dead_build_helper`",
        "unused const `DEAD_CONST`",
        "unused data `DeadData`",
        "unused domain `u32::DeadDomain`",
        "unused machine `dead_generic`",
        "unused machine `dead_helper`",
        "unused machine `island_a`",
        "unused machine `island_b`",
    ] {
        assert_eq!(report.matches(expected_warning).count(), 1, "{report}");
    }
    for live_symbol in [
        "used_build_helper",
        "USED_CONST",
        "UsedData",
        "UsedDomain",
        "used_generic",
        "used_helper",
        "contract_only",
        "guarded",
        "helper_for_public",
        "exported_api",
        "`main`",
        "`build`",
    ] {
        assert!(
            !report.contains(live_symbol),
            "unexpected warning mentioning live symbol `{live_symbol}`:\n{report}"
        );
    }
}

#[test]
fn unused_private_declaration_in_dependency_does_not_warn() {
    let dependency_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "dep" };
}
"#;
    let dependency_library = r#"machine dep_dead() -> u32 { 42u32 }
public machine dep_used() -> u32 { 7u32 }
"#;
    let application_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "consumer" };
    mutable req: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable req, "dep");
    let _: DependencyRegistration = Build::dependency(builder, req);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let application_main = r#"use {dep}/lib.omg as dep;
machine main() {
    let _: u32 = |dep|::dep_used();
}
"#;
    let scratch_directory = project::stage(
        "unused-decl-dep-isolation",
        &[
            ("dep/build.omg", dependency_build),
            ("dep/lib.omg", dependency_library),
            ("build.omg", application_build),
            ("main.omg", application_main),
        ],
    );
    let report = project::assert_omega_succeeds(scratch_directory.path(), CHECK_LINUX_BUILD_ARGS);
    assert!(
        !report.contains("dep_dead") && !report.contains("unused "),
        "{report}"
    );
}
