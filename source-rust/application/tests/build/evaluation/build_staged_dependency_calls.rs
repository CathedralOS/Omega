// Integration tests for staged Build dependency waits (`Build::prepare_dependency`), verifying preserved locals, loans, proof facts, open file cursors, host-issued tokens, reflection descriptors, and unused-declaration warnings across resumption.

#[path = "../../support/project.rs"]
mod project;

use std::process::Command;

/// Check code on both sides of a Product dependency wait. The local Build helper
/// supplies `value` independently of the package whose preparation we await.
fn check(name: &str, before: &str, after: &str, value: i32) -> (bool, String) {
    check_with_dependency_build(name, before, after, value, "", &["--check", "main.omg"])
}

fn check_with_dependency_build(
    name: &str,
    before: &str,
    after: &str,
    value: i32,
    dependency_body: &str,
    arguments: &[&str],
) -> (bool, String) {
    let target = target::TargetProfile::host_if_supported().expect("a hosted test target");
    let target = target.target_name();
    let build = format!(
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
{before}
    suspends? Build::prepare_dependency(builder, kit_registered);
{after}
    machine carried(builder: @mutable BuildPlan) {{
        Build::bind(builder, {target}::ProgramEntry, |app|::main);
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
    let helper_source = format!("public machine value() -> i32 {{ {value} }}");
    check_project_with_support(
        name,
        &build,
        value,
        dependency_body,
        Some(&helper_source),
        arguments,
    )
}

fn check_project(
    name: &str,
    build: &str,
    value: i32,
    dependency_body: &str,
    arguments: &[&str],
) -> (bool, String) {
    check_project_with_support(name, build, value, dependency_body, None, arguments)
}

fn check_project_with_support(
    name: &str,
    build: &str,
    value: i32,
    dependency_body: &str,
    support: Option<&str>,
    arguments: &[&str],
) -> (bool, String) {
    let counts = format!(
        "public data Number {{ value: i32; }}\npublic machine value() -> i32 {{ {value} }}"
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
public machine v() -> i32 {{ {value} }}
machine hidden() -> i32 {{ 7 }}
"
    );
    let scratch = project::stage(
        name,
        &[
            ("main.omg", "machine main() { }\n"),
            ("build.omg", build),
            ("counts.omg", &counts),
            ("dep/build.omg", &dependency_build),
            ("dep/main.omg", &dependency_main),
        ],
    );
    if let Some(support) = support {
        project::write(scratch.path(), &[("support/support.omg", support)]);
    }
    let output = if arguments.contains(&"--build-dir") {
        project::omega(scratch.path(), arguments)
    } else {
        project::observe(scratch.path(), arguments)
    };
    (
        output.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    )
}

/// The statements after the wait: call `callee`, and bind the entry only if
/// it returned 7 and the setting made before the wait is still set.
fn after(callee: &str) -> String {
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
    let target = target::TargetProfile::host_if_supported().expect("a hosted test target");
    let build = format!(
        r#"use main.omg as app;
const CHOSEN: bool8 = false;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "constant_custody" }};
    builder.tests.disabled = CHOSEN;
    Build::bind(builder, {}::ProgramEntry, |app|::main);
}}"#,
        target.target_name(),
    );
    let scratch = project::stage(
        "anonymous-constant",
        &[("build.omg", &build), ("main.omg", "machine main() {}")],
    );
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(scratch.path())
        .args(["--check", "main.omg"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_build_keeps_its_setting_while_it_waits_for_a_product_dependency() {
    let (compiled, stderr) = check("called", "", &after("|amounts|::value"), 7);
    assert!(compiled, "{stderr}");
}

#[test]
fn the_build_uses_the_value_its_local_helper_returns_after_the_wait() {
    let (compiled, stderr) = check("other-value", "", &after("|amounts|::value"), 8);
    assert!(!compiled);
    assert!(stderr.contains("project role"), "{stderr}");
    assert!(
        stderr.contains("while resuming the Build after dependency preparation"),
        "{stderr}"
    );
}

#[test]
fn preparation_keeps_the_registration_and_its_live_shared_loan() {
    // The initializer registers the project role. Repeating it fails even
    // when it supplies the same name. The second wait authenticates the token.
    let (compiled, stderr) = check(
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
    assert!(compiled, "{stderr}");
}

#[test]
fn a_mutable_loan_still_names_the_original_local_after_a_wait() {
    let (compiled, stderr) = check(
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
    assert!(compiled, "{stderr}");
}

#[test]
fn a_build_uses_its_loan_and_local_helper_after_a_product_wait() {
    let (compiled, stderr) = check(
        "loan-and-import",
        "    let message: @[u8] = \"prepared\";
    let amount: i32 = 7;
    let held: @i32 = @amount;",
        &format!(
            "    builder.tests.disabled = $held == 7;\n    BuildLog::write_line(@mutable builder.log, message);\n{}",
            after("|amounts|::value")
        ),
        7,
    );
    assert!(compiled, "{stderr}");
}

#[test]
fn a_wait_preserves_the_proof_for_an_already_resolved_call() {
    let (compiled, report) = check(
        "retained-proof",
        "    let amount: i32 = 7;",
        &format!("    needs_seven(amount);\n{}", after("|amounts|::value")),
        7,
    );
    assert!(compiled, "{report}");
}

#[test]
fn a_prepared_call_and_an_earlier_borrow_are_visible_together() {
    for command in ["run", "build"] {
        let (ran, report) = check_with_dependency_build(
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
            "",
            &[command, "build.omg"],
        );
        assert!(ran, "{report}");
    }
}

#[test]
fn a_write_through_the_loan_invalidates_the_value_proved_before_preparation() {
    let (compiled, report) = check(
        "overwritten-frame-fact",
        "    mutable amount: i32 = 7;\n    let held: @mutable i32 = @mutable amount;",
        r#"    let seven: i32 = |amounts|::value();
    $held = 8;
    needs_seven(amount);
    carried(builder);"#,
        7,
    );
    assert!(
        !compiled && report.contains("cannot prove requires contract for call needs_seven"),
        "{report}"
    );
}

#[test]
fn preparation_preserves_only_the_proved_range_of_a_local() {
    // At execution the flag selects 7. The checker has only the range from
    // the call, so only the first of these two contracts may use the value.
    for (callee, allowed) in [("needs_range", true), ("needs_seven", false)] {
        let (compiled, report) = check(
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
            assert!(
                report.contains("cannot prove requires contract for call needs_seven"),
                "{report}"
            );
        }
    }
}

#[test]
fn build_helpers_are_checked_at_the_call_site_in_both_file_layouts() {
    let target = target::TargetProfile::host_if_supported()
        .unwrap()
        .target_name();
    let helper_definitions = r"machine seven() -> i32 { read_count() }
    machine read_count() -> i32 { |counts|::value() }";
    for (layout, import, call, nested, support, file) in [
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
        let build = format!(
            r#"use main.omg as app;
{import}
use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {{
    announce(builder);
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "dep" }});
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    let expected: i32 = 7;
    suspends? Build::prepare_dependency(builder, registered);
    let actual: i32 = {call};
    transition actual == expected {{ true -> bind(builder), _ -> wrong(builder) }}
    machine announce(builder: @mutable BuildPlan) {{ set_role(builder); }}
    machine set_role(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Application {{ name: "staged" }}; }}
    machine bind(builder: @mutable BuildPlan) {{ Build::bind(builder, {target}::ProgramEntry, |app|::main); }}
    machine wrong(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Unselected; }}
    {nested}
}}
"#
        );
        for command in ["run", "build"] {
            let run = |case: &str, build: &str, support: Option<&str>| {
                check_project_with_support(
                    &format!("helpers-{layout}-{case}"),
                    build,
                    7,
                    "",
                    support,
                    &[command, "build.omg"],
                )
            };
            let (ran, output) = run("after", &build, support.as_deref());
            assert!(ran, "{layout}: {output}");

            let early = build.replace(
                "set_role(builder);",
                &format!("let early: i32 = {call}; set_role(builder);"),
            );
            let (ran, output) = run("before", &early, support.as_deref());
            assert!(ran, "{layout}: {output}");

            // The helper file supplies both the type and the constructor from the start.
            for (form, expression) in [
                (
                    "annotation",
                    r"let item: |counts|::Number = |counts|::Number { value: 7 }; item.value",
                ),
                ("constructor", r"(|counts|::Number { value: 7 }).value"),
            ] {
                let type_helper = |text: &str| text.replace(r"|counts|::value()", expression);
                let type_support = support.as_deref().map(type_helper);
                let (ran, output) = run(
                    &format!("{form}-after"),
                    &type_helper(&build),
                    type_support.as_deref(),
                );
                assert!(ran, "{layout} {form}: {output}");
                let (ran, output) = run(
                    &format!("{form}-before"),
                    &type_helper(&early),
                    type_support.as_deref(),
                );
                assert!(ran, "{layout} {form}: {output}");
            }

            for (case, unused, call_unused, diagnostic) in [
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
                let declarations = format!("{helper_definitions}\n    {unused}");
                let invalid_build = build.replace(helper_definitions, &declarations);
                // The entry file checks every declaration (including uncalled ones);
                // imported Build helper files enter through their demanded declarations.
                let invalid_support = support.as_ref().map(|body| {
                    let with_declaration = body.replace(helper_definitions, &declarations);
                    with_declaration.replace(
                        "|counts|::value()",
                        &format!("{call_unused}|counts|::value()"),
                    )
                });
                let (ran, output) = run(case, &invalid_build, invalid_support.as_deref());
                assert!(
                    !ran && output.contains(diagnostic)
                        && output.contains("unused`")
                        && output.contains(file)
                        && !output.contains("while resuming"),
                    "{layout}: {output}"
                );
            }
        }
    }
}

#[test]
fn resumed_calls_use_proved_relations_between_the_captured_locals() {
    let helper_definitions =
        "machine next(n: i32) -> i32 requires n <= 9 ensures result > n { n + 1 }
machine require_related(a: i32, b: i32, larger: i32, flag: bool8, second: bool8, enabled: bool8)
requires a == b && a < larger && flag == second && enabled { }";
    // Both flags happen to be false at run time. Only copying the original
    // result establishes equality for every possible input.
    for (name, other, accepted) in [
        ("copied-local", "amount", true),
        (
            "independent-local",
            "choose_amount(builder.optimizations.human_report != 0u8)",
            false,
        ),
    ] {
        let before = format!(
            "    let flag: bool8 = builder.optimizations.human_report != 0u8;
    let second: bool8 = flag;
    let enabled: bool8 = true;
    let amount: i32 = choose_amount(!builder.tests.disabled);
    let expected: i32 = {other};
    let larger: i32 = next(amount);"
        );
        let target = target::TargetProfile::host_if_supported()
            .unwrap()
            .target_name();
        let build = format!(
            r#"use main.omg as app;
use counts.omg as counts;
use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {{
    builder.product = BuildProduct::Application {{ name: "staged" }};
    builder.tests.disabled = true;
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "dep" }});
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
{before}
    suspends? Build::prepare_dependency(builder, registered);
    let seven: i32 = |counts|::value();
    require_related(amount, expected, larger, flag, second, enabled);
    suspends? Build::prepare_dependency(builder, registered);
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
machine choose_amount(flag: bool8) -> i32 ensures result >= 7 && result <= 9 {{
    transition flag {{ true -> 9, _ -> 7 }}
}}
{helper_definitions}
"#
        );
        for command in ["run", "build"] {
            let (ran, output) = check_project(name, &build, 7, "", &[command, "build.omg"]);
            assert_eq!(ran, accepted, "{output}");
            if !accepted {
                assert!(
                    output.contains("cannot prove requires contract for call require_related"),
                    "{output}"
                );
            }
        }
    }
}

#[test]
fn a_write_after_the_wait_conflicts_with_a_shared_loan_of_its_destination() {
    let (compiled, report) = check(
        "live-loan-conflict-in-extended-scope",
        "    mutable amount: i32 = 3;\n    let held: @i32 = @amount;",
        r#"    amount = |amounts|::value();
    transition $held == 3 { true -> carried(builder), _ -> wrong(builder) }"#,
        7,
    );
    assert!(
        !compiled
            && report.contains("storage is changed while a conflicting reference remains live"),
        "{report}"
    );
}

#[test]
fn a_live_loan_also_prevents_writes_before_preparation() {
    let (compiled, report) = check(
        "live-loan-conflict-in-prefix",
        "    mutable amount: i32 = 3;\n    let held: @i32 = @amount;\n    amount = 7;",
        r#"    let seven: i32 = |amounts|::value();
    transition $held == seven { true -> carried(builder), _ -> wrong(builder) }"#,
        7,
    );
    assert!(
        !compiled
            && report.contains("storage is changed while a conflicting reference remains live"),
        "{report}"
    );
}

#[test]
fn a_resumed_mutable_loan_updates_its_own_home() {
    for command in ["run", "build"] {
        let (ran, report) = check_with_dependency_build(
            "two-live-homes",
            r#"    let other: i32 = 3;
    mutable amount: i32 = 1;
    let held: @mutable i32 = @mutable amount;"#,
            r#"    let seven: i32 = |amounts|::value();
    $held = seven;
    transition amount == 7 && other == 3 { true -> carried(builder), _ -> wrong(builder) }"#,
            7,
            "",
            &[command, "build.omg"],
        );
        assert!(ran, "{report}");
    }
}

#[test]
fn registration_and_a_mutable_local_survive_the_same_preparation() {
    let after_wait = format!(
        "    $held = 7;\n    builder.tests.disabled = amount == 7;\n    suspends? Build::prepare_dependency(builder, kit_registered);\n{}",
        after("|amounts|::value")
    );
    for command in ["run", "build"] {
        let (ran, report) = check_with_dependency_build(
            "registration-and-mutable-local",
            "    mutable amount: i32 = 3;\n    let held: @mutable i32 = @mutable amount;",
            &after_wait,
            7,
            "",
            &[command, "build.omg"],
        );
        assert!(ran, "{report}");
    }
}

#[test]
fn a_local_helper_can_run_before_the_build_releases_its_live_borrow() {
    for command in ["run", "build"] {
        let (ran, report) = check_with_dependency_build(
            "call-with-live-borrow",
            "    mutable amount: i32 = 3;\n    let held: @mutable i32 = @mutable amount;",
            "    let seven: i32 = |amounts|::value();\n    $held = seven;\n    suspends? Build::prepare_dependency(builder, kit_registered);\n    transition amount == 7 {\n        true -> carried(builder),\n        _ -> wrong(builder)\n    }",
            7,
            "",
            &[command, "build.omg"],
        );
        assert!(ran, "{report}");
    }
}

#[test]
fn a_build_keeps_the_byte_its_helper_read_before_preparation() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let build = r#"use main.omg as app;
use counts.omg as counts;
machine middle(bytes: @[u8]) -> u8 requires bytes.length == 3 { bytes[1] }
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "staged_byte_read" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    let byte: u8 = middle("kit");
    suspends? Build::prepare_dependency(builder, registered);
    let seven: i32 = |counts|::value();
    transition byte == 105u8 && seven == 7 {
        true -> done(builder),
        _ -> wrong(builder)
    }
    machine done(builder: @mutable BuildPlan) { Build::bind(builder, HOST::ProgramEntry, |app|::main); }
    machine wrong(builder: @mutable BuildPlan) { builder.product = BuildProduct::Unselected; }
}
"#.replace("HOST", target.target_name());
    for command in ["run", "build"] {
        let (ran, report) =
            check_project("byte-before-wait", &build, 7, "", &[command, "build.omg"]);
        assert!(ran, "{report}");
    }
}

#[test]
fn a_field_borrow_survives_preparing_a_product_dependency() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let source = include_str!("../../fixtures/build/run/borrowed_field_after_mount/build.omg")
        .replace(
            "linux_x86_64::ProgramEntry",
            &format!("{}::ProgramEntry", target.target_name()),
        );
    for command in ["run", "build"] {
        let (ran, report) =
            check_project("borrowed-field", &source, 7, "", &[command, "build.omg"]);
        assert!(ran, "{report}");

        let conflict = source.replace("$held = seven;", "gauge.amount = seven;");
        let (ran, report) = check_project(
            "borrowed-field-conflict",
            &conflict,
            7,
            "",
            &["--check", "main.omg"],
        );
        assert!(
            !ran && report.contains("conflicting loans") && report.contains("build.omg:21:11"),
            "{report}"
        );
    }
}

#[test]
fn a_suspending_helper_returns_its_local_value_after_preparation() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let original = include_str!("../../fixtures/build/run/borrowed_field_after_mount/build.omg")
        .replace("\r\n", "\n")
        .replace(
            "linux_x86_64::ProgramEntry",
            &format!("{}::ProgramEntry", target.target_name()),
        );
    let wait = "suspends? Build::prepare_dependency(builder, registration);";
    let mut build = original.replace(
        &format!("{wait}\n    let seven: i32 = helper_value();"),
        "let seven: i32 = suspends? ready(builder, registration);",
    );
    assert_ne!(build, original);
    build.push_str(&format!(
        "\nmachine ready(builder: @mutable BuildPlan, registration: DependencyRegistration) -> i32 suspends? {{\n    {wait}\n    helper_value()\n}}\n"
    ));
    for command in ["run", "build"] {
        let (command_succeeded, report) = check_project(
            "suspending-helper-result",
            &build,
            7,
            "",
            &[command, "build.omg"],
        );
        assert!(command_succeeded, "{report}");
        let wrong = build.replace(
            "machine helper_value() -> i32 { 7 }",
            "machine helper_value() -> i32 { 8 }",
        );
        assert_ne!(wrong, build);
        let (command_succeeded, report) = check_project(
            "wrong-suspending-helper-result",
            &wrong,
            7,
            "",
            &["--check", "main.omg"],
        );
        assert!(
            !command_succeeded && report.contains("project role"),
            "{report}"
        );
    }
}

#[test]
fn a_transition_can_use_the_result_of_a_suspending_build_helper() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let build = r#"use main.omg as app;
use counts.omg as counts;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "ready_subject" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    SUBJECT {
        true -> finish(builder),
        _ -> wrong(builder)
    }
    machine finish(builder: @mutable BuildPlan) { Build::bind(builder, HOST::ProgramEntry, |app|::main); }
    machine wrong(builder: @mutable BuildPlan) { builder.product = BuildProduct::Unselected; }
}
machine ready(builder: @mutable BuildPlan, item: DependencyRegistration) -> bool8 suspends? {
    suspends? Build::prepare_dependency(builder, item);
    |counts|::value() == 7
}
"#.replace("HOST", target.target_name());
    let call = "suspends? ready(builder, registered)";
    let direct = build
        .replace("SUBJECT", &format!("match {call}"))
        .replace("    }\n    machine finish", "    };\n    machine finish");
    let bound = build.replace(
        "SUBJECT",
        &format!("let ready_now: bool8 = {call};\n    transition ready_now"),
    );
    // The second subject can only be evaluated after the first one returns.
    let pair = build
        .replace(
            "SUBJECT",
            &format!("let ready_now: bool8 = {call};\n    let count: i32 = |counts|::value();\n    transition (ready_now, count)"),
        )
        .replace("true ->", "(_, 7) ->")
        .replace("_ ->", "(_, _) ->");
    for (name, source) in [
        ("bound-subject", &bound),
        ("direct-subject", &direct),
        ("subsequent-subject", &pair),
    ] {
        for command in ["run", "build"] {
            let (ran, report) = check_project(name, source, 7, "", &[command, "build.omg"]);
            assert!(ran, "{report}");
        }
    }
    let (ran, report) = check_project("false-subject", &direct, 8, "", &["--check", "main.omg"]);
    assert!(!ran && report.contains("project role"), "{report}");
}

#[test]
fn a_helper_prepares_a_package_with_the_callers_borrow_still_live() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let original = include_str!("../../fixtures/build/run/borrowed_field_after_mount/build.omg")
        .replace(
            "linux_x86_64::ProgramEntry",
            &format!("{}::ProgramEntry", target.target_name()),
        );
    let wait = "suspends? Build::prepare_dependency(builder, registration);";
    for (name, inside) in [("helper-wait", false), ("helper-calls-local", true)] {
        let mut source = original.replace(wait, "suspends? ready(builder, registration);");
        let body = if inside {
            "builder.tests.disabled = helper_value() == 7;"
        } else {
            ""
        };
        source.push_str(&format!("\nmachine ready(builder: @mutable BuildPlan, registration: DependencyRegistration) suspends? {{\n    {wait}\n    {body}\n}}\n"));
        for command in ["run", "build"] {
            let (ran, report) = check_project(name, &source, 7, "", &[command, "build.omg"]);
            assert!(ran, "{report}");
        }
    }
}

#[test]
fn a_build_helper_can_use_its_imported_type_on_both_sides_of_a_wait() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let scratch = project::stage(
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
    let root = scratch.path();
    let build = r#"use main.omg as app;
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
}"#.replace("HOST", target.target_name());
    for command in ["run", "build"] {
        let run = |program: &str| {
            std::fs::write(root.join("build.omg"), program).unwrap();
            project::observe(root, &[command, "build.omg"])
        };
        let result = run(&build);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(result.status.success(), "{report}");
        let wait = "    suspends? Build::prepare_dependency(builder, registered);\n";
        let call = "    let score: i32 = |support|::score();\n";
        let early = build.replace(&format!("{wait}{call}"), &format!("{call}{wait}"));
        assert_ne!(early, build);
        let result = run(&early);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(result.status.success(), "{report}");
    }
}

#[test]
fn each_transition_arm_can_prepare_its_own_dependency() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let scratch = project::stage(
        "alternative-preparations",
        &[("app/main.omg", "machine main() {}")],
    );
    let root = scratch.path().join("app");
    for (directory, name, value) in [("left_vendor", "alpha", 7), ("right_vendor", "beta", 13)] {
        let source = format!("public machine value() -> i32 {{ {value} }}");
        let package = format!(
            "machine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: \"{name}\" }}; }}"
        );
        project::write(
            scratch.path(),
            &[
                (&format!("app/{name}.omg"), &source),
                (&format!("{directory}/build.omg"), &package),
                (&format!("{directory}/main.omg"), &source),
            ],
        );
    }
    let build = r#"use main.omg as app;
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
}"#.replace("HOST", target.target_name());
    for (flag, unused_error) in [("true", false), ("false", false), ("true", true)] {
        let mut selected = build.replace("FLAG", flag);
        if unused_error {
            selected.push_str("\nmachine unused(n: u64) -> u64 { n + 1u64 }\n");
        }
        std::fs::write(root.join("build.omg"), selected).unwrap();
        for command in ["run", "build"] {
            let output = project::observe(&root, &[command, "build.omg"]);
            let report = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            if unused_error {
                assert!(
                    !output.status.success()
                        && report.contains("may overflow")
                        && report.contains("unused"),
                    "{report}"
                );
            } else {
                assert!(output.status.success(), "{report}");
            }
        }
    }
}

#[test]
fn resumption_preserves_arithmetic_and_float_contracts() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let build = r#"use main.omg as app;
use counts.omg as counts;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "staged_proofs" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    let start: i32 = pick(builder.tests.disabled);
    let after: i32 = increment(start);
    let measured: f64 = reading(builder.optimizations.human_report != 0u8);
    suspends? Build::prepare_dependency(builder, registered);
    let value: i32 = |counts|::value();
    require_step(start, after);
    require_small(measured);
    Build::bind(builder, HOST::ProgramEntry, |app|::main);
}
machine pick(flag: bool8) -> i32 ensures result >= 7 && result <= 9 { transition flag { true -> 7, _ -> 9 } }
machine increment(value: i32) -> i32 requires value <= 9 ensures result == value + 1 { value + 1 }
machine require_step(start: i32, after: i32) requires start <= 9 && after == start + 1 {}
machine reading(flag: bool8) -> f64 ensures result >= 0.0 && result <= 0.5 { transition flag { true -> 0.25, _ -> 0.5 } }
machine require_small(x: f64) requires x >= 0.0 && x <= 0.5 {}
"#.replace("HOST", target.target_name());
    for command in ["run", "build"] {
        let run = |name, source: &str| check_project(name, source, 7, "", &[command, "build.omg"]);
        let (ran, report) = run("staged-proof", &build);
        assert!(ran, "{report}");
        for (name, before, after, contract) in [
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
            let (ran, report) = run(name, &build.replace(before, after));
            assert!(
                !ran && report.contains(&format!(
                    "cannot prove requires contract for call {contract}"
                )),
                "{report}"
            );
        }
    }
}

#[test]
fn only_the_selected_transition_arm_waits_for_its_dependency() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let build = r#"use main.omg as app;
use counts.omg as counts;
const CHOSEN: bool8 = FLAG;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "conditional" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable request, "kit");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    builder.tests.disabled = CHOSEN;
    transition builder.tests.disabled {
        true -> suspends? ready(builder, registered),
        _ -> finish(builder)
    }
    machine ready(builder: @mutable BuildPlan, registered: DependencyRegistration) suspends? {
        suspends? Build::prepare_dependency(builder, registered);
        let value: i32 = |counts|::value();
        transition value == 7 { true -> finish(builder), _ -> wrong(builder) }
    }
    machine finish(builder: @mutable BuildPlan) { Build::bind(builder, HOST::ProgramEntry, |app|::main); }
    machine wrong(builder: @mutable BuildPlan) { builder.product = BuildProduct::Unselected; }
}"#.replace("HOST", target.target_name());
    for (flag, value) in [("true", 7), ("false", 8)] {
        for command in ["run", "build"] {
            let (ran, report) = check_project(
                &format!("conditional-wait-{flag}"),
                &build.replace("FLAG", flag),
                value,
                "",
                &[command, "build.omg"],
            );
            assert!(ran, "{report}");
        }
    }
    let wrong_local = build.replace("FLAG", "false").replace(
        r"let value: i32 = |counts|::value();",
        r"let value: i32 = |counts|::value(); let wrong_type: i32 = true;",
    );
    let (ran, report) = check_project(
        "conditional-skip-known-type",
        &wrong_local,
        8,
        "",
        &["--check", "main.omg"],
    );
    assert!(
        !ran && report.contains("wrong_type") && report.contains("requires `i32`"),
        "{report}"
    );
    let unchecked = format!(
        "{}\nmachine unused(n: u64) -> u64 {{ n + 1u64 }}",
        build.replace("FLAG", "false")
    );
    let (ran, report) = check_project(
        "conditional-skip-unused",
        &unchecked,
        8,
        "",
        &["--check", "main.omg"],
    );
    assert!(
        !ran && report.contains("may overflow") && report.contains("unused"),
        "{report}"
    );
    let (ran, report) = check_project(
        "conditional-wait-bad",
        &build.replace("FLAG", "true"),
        8,
        "",
        &["--check", "main.omg"],
    );
    assert!(!ran && report.contains("project role"), "{report}");
}

#[test]
fn an_open_reader_and_writer_keep_their_cursor_and_staged_bytes_across_preparation() {
    let before = r#"    let opened: |fs|::OpenResult = blocks? |fs|::open("support/support.omg");
    let reader: |fs|::File = extract_file(opened);
    mutable first: [u8; 1] = [0u8];
    let first_read: |fs|::IoResult = blocks? |fs|::read(reader, @mutable first[..], 1u64);
    let saw_first: bool8 = read_is_one(first_read) && first[0] == 112u8;
    let promised: RequiredOutput = Build::require_artifact(builder, "joined.txt");
    let output: BuildPath = Build::output_path(builder, "joined.txt");
    _ = blocks? |fs|::write_all("joined.txt", "machine joined() -> i32 { 7i32 }");"#;
    let after = r#"    let selected: i32 = |amounts|::value();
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
    for command in ["run", "build"] {
        let (ran, report) = check_with_dependency_build(
            "open-files-across-mount",
            before,
            after,
            7,
            "",
            &[command, "build.omg"],
        );
        assert!(ran, "{report}");
        let output = platform_custody::temporary_directory::TemporaryDirectory::create(
            "open-writer-completed-output",
            false,
        )
        .unwrap();
        let (built, report) = check_with_dependency_build(
            "open-files-export",
            before,
            after,
            7,
            "",
            &[
                "build",
                "--build-dir",
                output.path().to_str().unwrap(),
                "build.omg",
            ],
        );
        assert!(built, "{report}");
        let completed = report
            .lines()
            .find_map(|line| line.strip_prefix("published completed build outputs to "))
            .expect("the Build must export the file it completed");
        assert_eq!(
            std::fs::read(std::path::Path::new(completed).join("files/joined.txt")).unwrap(),
            b"machine joined() -> i32 { 7i32 }",
        );

        let forged = after.replace("promised, output);", "promised, BuildPath {});");
        let (ran, report) = check_with_dependency_build(
            "unissued-output-path-after-mount",
            before,
            &forged,
            7,
            "",
            &["--check", "build.omg"],
        );
        assert!(
            !ran && report.contains("filesystem value was not issued by this activation"),
            "{report}"
        );
    }
}

#[test]
fn an_issued_output_keeps_its_borrowed_path_and_obligation_across_preparation() {
    let target = target::TargetProfile::host_if_supported().expect("hosted test target");
    let build = include_str!("../../fixtures/build/run/required_output_after_mount/build.omg")
        .replace(
            "linux_x86_64::ProgramEntry",
            &format!("{}::ProgramEntry", target.target_name()),
        );
    for command in ["run", "build"] {
        let (ran, report) = check_project(
            "issued-output-after-wait",
            &build,
            7,
            "",
            &[command, "build.omg"],
        );
        assert!(ran, "{report}");

        // Settling the same obligation with a fresh, guest-constructed path must fail.
        let forged = build.replace("obligation, checked);", "obligation, BuildPath {});");
        assert_ne!(forged, build);
        let (ran, report) = check_project(
            "unissued-output-after-wait",
            &forged,
            7,
            "",
            &["--check", "build.omg"],
        );
        assert!(
            !ran && report.contains("Build filesystem value was not issued by this activation")
                && report.contains("build.omg:17:")
                && !report.contains("ExecutionSite")
                && !report.contains("EffectRejected"),
            "{report}"
        );
    }
}

#[test]
fn copies_of_an_issued_registration_still_name_the_same_request_after_a_wait() {
    let (ran, report) = check(
        "copied-registration-after-mount",
        "    let copy: DependencyRegistration = kit_registered;\n    let held: @DependencyRegistration = @copy;",
        &format!(
            "    builder.tests.disabled = |amounts|::value() == 7;\n    suspends? Build::prepare_dependency(builder, $held);\n    suspends? Build::prepare_dependency(builder, kit_registered);\n{}",
            after("|amounts|::value"),
        ),
        7,
    );
    assert!(ran, "{report}");
}

#[test]
fn a_local_call_after_a_wait_does_not_end_a_live_shared_borrow() {
    let (ran, report) = check(
        "conflict-after-mounted-call",
        "    mutable amount: i32 = 3;\n    let held: @i32 = @amount;",
        "    let seven: i32 = |amounts|::value();\n    amount = seven;\n    builder.tests.disabled = $held == 7;",
        7,
    );
    assert!(
        !ran && report.contains("storage is changed while a conflicting reference remains live")
            && report.contains("build.omg:18:14")
            && !report.contains("while resuming the Build after dependency preparation"),
        "{report}"
    );
}

#[test]
fn a_user_record_named_dependency_registration_keeps_its_own_fields() {
    let target = target::TargetProfile::host_if_supported().expect("a hosted test target");
    let target = target.target_name();
    let build = format!(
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
    machine carried(builder: @mutable BuildPlan) {{ Build::bind(builder, {target}::ProgramEntry, |app|::main); }}
    machine wrong(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Unselected; }}
}}
"#
    );
    let (ran, report) = check_project_with_support(
        "same-spelled-user-record",
        &build,
        7,
        "",
        Some("public data IssuedRegistration = DependencyRegistration;"),
        &["--check", "main.omg"],
    );
    assert!(ran, "{report}");
}

#[test]
fn resumption_cannot_turn_a_guest_value_into_an_issued_registration() {
    let fake = "    let fake: DependencyRegistration = DependencyRegistration {};\n    let held: @DependencyRegistration = @fake;";
    let replaced = "    mutable slot: DependencyRegistration = kit_registered;\n    slot = DependencyRegistration {};\n    let held: @DependencyRegistration = @slot;";
    let mounted = "    builder.tests.disabled = |amounts|::value() == 7;\n";
    for (name, before, use_dependency) in [
        ("forged-registration", fake, ""),
        ("forged-after-mount", fake, mounted),
        ("overwritten-before-mount", replaced, mounted),
    ] {
        let (compiled, stderr) = check(
            name,
            before,
            &format!("{use_dependency}    suspends? Build::prepare_dependency(builder, $held);"),
            7,
        );
        assert!(!compiled);
        assert!(
            stderr.contains("requires a registration this activation issued"),
            "{stderr}"
        );
    }
}

#[test]
fn a_write_conflicting_with_a_loan_that_crosses_a_wait_is_refused() {
    let (compiled, stderr) = check(
        "conflicting-write",
        "    mutable amount: i32 = 3;
    let loan: @i32 = @amount;",
        "    amount = 7;
    transition $loan == 3 {
        true -> carried(builder),
        _ -> wrong(builder)
    }",
        7,
    );
    assert!(!compiled, "{stderr}");
    assert!(
        stderr.contains("storage is changed while a conflicting reference remains live"),
        "{stderr}"
    );
}

#[test]
fn a_preparation_refuses_shadowing_before_the_first_build_effects() {
    let (compiled, stderr) = check(
        "duplicate-local",
        "    builder.product = BuildProduct::Application { name: \"second_role\" };
    let seven: i32 = 1;",
        &after("|amounts|::value"),
        7,
    );
    assert!(!compiled, "{stderr}");
    assert!(
        stderr.contains("an earlier local with this name is still visible")
            && stderr.contains("build.omg:17:9"),
        "{stderr}"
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
        &["--check", "main.omg"],
    );
    assert!(!compiled, "{report}");
    assert!(report.contains("duplicate local data `seven`"), "{report}");
    assert!(!report.contains("while resuming"), "{report}");
    assert!(
        !report.contains("while preparing the dependency"),
        "{report}"
    );
}

#[test]
fn a_build_can_call_its_local_helper_before_and_after_a_product_wait() {
    let (compiled, report) = check(
        "helper-before-and-after",
        "    let early: i32 = |amounts|::value();",
        "    let late: i32 = |amounts|::value();
    transition early == 7 && early == late { true -> carried(builder), _ -> wrong(builder) }",
        7,
    );
    assert!(compiled, "{report}");
}

#[test]
fn a_product_dependency_is_not_selectable_from_the_build() {
    let (compiled, stderr) = check(
        "product-dependency",
        "    mutable lib_request: DependencyDescription = |dependency|::from_source(Source::Path { location: \"dep\" });
    |dependency|::with_alias(@mutable lib_request, \"lib\");
    let lib_registered: DependencyRegistration = Build::dependency(builder, lib_request);",
        &after("|lib|::v"),
        7,
    );
    assert!(!compiled);
    assert!(
        stderr.contains(concat!(
            "this call has no visible declaration in its source scope: ",
            "an unknown machine name is an error wherever it appears, ",
            "in a statement that never executes as in any other"
        )),
        "{stderr}"
    );
    assert!(
        stderr.contains("while reading the signature of `build`"),
        "{stderr}"
    );
    let location = stderr.lines().map(str::trim).find_map(|line| {
        line.strip_prefix("at ")
            .and_then(|position| position.strip_suffix(":18:22"))
    });
    // `project::stage` names the directory `omega-<name>-<pid>-<sequence>`.
    let staged = format!("omega-product-dependency-{}-", std::process::id());
    let in_staged_project = |path: &str| {
        let path = std::path::Path::new(path);
        path.file_name() == Some("build.omg".as_ref())
            && path
                .parent()
                .and_then(std::path::Path::file_name)
                .and_then(std::ffi::OsStr::to_str)
                .is_some_and(|directory| {
                    directory
                        .strip_prefix(&staged)
                        .is_some_and(|sequence| sequence.parse::<u64>().is_ok())
                })
    };
    assert!(
        location.is_some_and(in_staged_project),
        "the refusal identifies the call through a Product-only dependency: {stderr}"
    );
}

#[test]
fn a_dependency_build_error_reports_the_childs_source() {
    let (compiled, stderr) = check_with_dependency_build(
        "invalid-dependency-build",
        "",
        &after("|amounts|::value"),
        7,
        "    unknown();",
        &["--check", "main.omg"],
    );
    assert!(!compiled);
    assert!(
        stderr.contains("this call has no visible declaration in its source scope"),
        "{stderr}"
    );
    assert!(
        stderr.contains("during lowered-form checking while preparing the dependency"),
        "{stderr}"
    );
    let prefix = "machine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"kit_package\" };\n    ";
    assert!(
        stderr.contains(&format!(
            "source bytes {}..{}",
            prefix.len(),
            prefix.len() + "unknown".len()
        )),
        "{stderr}"
    );
    let expected = std::path::Path::new("dep").join("build.omg");
    assert!(
        stderr.contains(&format!("{}:3:5", expected.display())),
        "{stderr}"
    );
}

#[test]
fn preparation_makes_a_product_dependency_ready_only_for_its_product() {
    let scratch = project::stage(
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
    let root = scratch.path();
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "prepared_product" };
    let registered: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "vendor" }));
    suspends? Build::prepare_dependency(builder, registered);
    Build::bind(builder, HOST_TARGET::ProgramEntry, |app|::main);
}
"#.replace("HOST_TARGET", host.target_name());
    for command in ["run", "build"] {
        let invoke = |contents: &str| {
            std::fs::write(root.join("build.omg"), contents).unwrap();
            project::observe(root, &[command, "build.omg"])
        };
        let output = invoke(&build);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.status.success(), "{report}");

        let leaked = format!(
            "use {{kit}}/main.omg as kit;\n{}",
            build.replace(
                "    Build::bind",
                "    let leaked: i32 = |kit|::value();\n    Build::bind"
            )
        );
        let output = invoke(&leaked);
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success()
                && report.contains("Build import `{kit}/main.omg as kit` has no supplied source")
                && report.contains("build.omg:1:5"),
            "{report}"
        );
        let unknown = leaked
            .replace(
                "use {kit}/main.omg as kit;",
                "use {kitchen}/main.omg as kitchen;",
            )
            .replace("|kit|::value()", "|kitchen|::value()");
        let output = invoke(&unknown);
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success()
                && report.contains(
                    "Build import `{kitchen}/main.omg as kitchen` has no supplied source"
                )
                && report.contains("build.omg:1:5"),
            "{report}"
        );
    }
}

#[test]
fn build_compares_bytes_and_payload_free_cases_for_inequality() {
    let build = r#"data Status { case Ready; case Empty; }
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
    let (command_succeeded, report) = check_project(
        "structural-inequality",
        build,
        7,
        "",
        &["--check", "build.omg"],
    );
    assert!(command_succeeded, "{report}");
}

#[test]
fn reflection_retains_the_selected_requirement_and_record_member() {
    let build = r#"use {kit}/main.omg as api;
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
    let check = |name: &str, plan: &str, source: &str| {
        project::check(
            name,
            &[
                ("build.omg", plan),
                ("main.omg", "machine main() {}"),
                (
                    "dep/build.omg",
                    r#"machine build(builder: @mutable BuildPlan) {
                    builder.product = BuildProduct::Package { name: "kit" };
                }"#,
                ),
                ("dep/main.omg", source),
            ],
            &["--check", "build.omg"],
        )
    };
    let (command_succeeded, report) = check("direct-members", build, declarations);
    assert!(command_succeeded, "{report}");

    let wrong = build.replace("Query::invoke::table", "Table::invoke");
    let (command_succeeded, report) = check("field-is-not-formal", &wrong, declarations);
    assert!(
        !command_succeeded && report.contains("names no formal"),
        "{report}"
    );

    let private = declarations.replace("public boundary", "boundary");
    let (command_succeeded, report) = check("private-requirement", build, &private);
    assert!(
        !command_succeeded && report.contains("not visible"),
        "{report}"
    );
}

#[test]
fn reflection_can_describe_a_product_file_without_a_host_import() {
    let build = r#"use {kit}/main.omg as api;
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
    let arguments = [
        "--check",
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    let (command_succeeded, report) =
        check_project("described-product-file", build, 7, "", &arguments);
    assert!(command_succeeded, "{report}");
    let host = build.replace("    let field:", "    _ = |api|::v();\n    let field:");
    let (command_succeeded, report) =
        check_project("described-file-is-not-host-code", &host, 7, "", &arguments);
    assert!(
        !command_succeeded
            && report.contains("Build import `{kit}/main.omg as api` has no supplied source"),
        "{report}"
    );
}

#[test]
fn an_unused_unbound_import_warns_once_at_the_authored_name() {
    let build = "use {absent}/helper.omg as missing;\nuse later.omg;\nuse main.omg as present;\nuse main.omg as entry;\nmachine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Application { name: \"never_used\" }; Build::bind(builder, linux_x86_64::ProgramEntry, |entry|::main); }\n";
    let scratch = project::stage(
        "unused-file-import",
        &[("main.omg", "machine main() {}"), ("build.omg", build)],
    );
    let output = project::omega(
        scratch.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success()
            && report.matches("unused file import `missing`").count() == 1
            && report.matches("unused file import `later`").count() == 1
            && report.matches("unused file import `present`").count() == 1
            && !report.contains("unused file import `entry`")
            && report.contains("build.omg:1:5"),
        "{report}"
    );
}

#[test]
fn a_wait_cannot_add_a_library_to_the_checked_build() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let build = r#"use main.omg as app;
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
}"#.replace("HOST", host.target_name());
    let call = |name, source: &str| {
        check_project_with_support(
            name,
            source,
            7,
            "",
            Some("public machine v() -> i32 { 7 }"),
            &["--check", "main.omg"],
        )
    };
    let (command_succeeded, report) = call(
        "local-helper",
        &build.replace("{kit}/main.omg", "support/support.omg"),
    );
    assert!(command_succeeded, "{report}");
    for (name, source) in [
        ("product-only", build.clone()),
        (
            "self-registration",
            build.replace("Build::dependency(", "Build::build_dependency("),
        ),
    ] {
        let (command_succeeded, report) = call(name, &source);
        assert!(
            !command_succeeded
                && report
                    .contains("Build import `{kit}/main.omg as chosen` has no supplied source")
                && report.contains("build.omg:2:5"),
            "{report}"
        );
    }
}

#[test]
fn a_build_binds_its_products_file_without_being_able_to_call_it() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let scratch = project::stage(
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
    let root = scratch.path();
    let build = r#"use {kit}/entry.omg as selected;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "product_file" };
    let registered: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "vendor" }));
    suspends? Build::prepare_dependency(builder, registered);
    Build::bind(builder, HOST::ProgramEntry, |selected|::start);
}"#.replace("HOST", host.target_name());
    let invoke = |source: &str, args: &[&str]| {
        std::fs::write(root.join("build.omg"), source).unwrap();
        let output = project::observe(root, args);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        (output.status.success(), report)
    };
    for command in ["run", "build"] {
        let (command_succeeded, report) = invoke(&build, &[command, "build.omg"]);
        assert!(command_succeeded, "{report}");
        let with_unused = format!("use {{absent}}/other.omg as unused;\n{build}");
        let (command_succeeded, report) = invoke(&with_unused, &["--check", "build.omg"]);
        assert!(
            command_succeeded
                && report.matches("unused file import `unused`").count() == 1
                && !report
                    .contains("Build import `{kit}/entry.omg as selected` has no supplied source"),
            "{report}"
        );
        let called = build.replace(
            "    Build::bind",
            "    |selected|::start();\n    Build::bind",
        );
        let (command_succeeded, report) = invoke(&called, &["--check", "build.omg"]);
        assert!(
            !command_succeeded
                && report
                    .contains("Build import `{kit}/entry.omg as selected` has no supplied source")
                && report.contains("build.omg:1:5"),
            "{report}"
        );
    }
}

#[test]
fn unused_private_declarations_warn_once_and_preserve_used_roots() {
    let build = r#"use main.omg as app;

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
    let scratch = project::stage(
        "unused-private-declarations",
        &[("main.omg", main_source), ("build.omg", build)],
    );
    let output = project::omega(
        scratch.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success()
            && report.matches("unused machine `dead_build_helper`").count() == 1
            && report.matches("unused const `DEAD_CONST`").count() == 1
            && report.matches("unused data `DeadData`").count() == 1
            && report.matches("unused domain `u32::DeadDomain`").count() == 1
            && report.matches("unused machine `dead_generic`").count() == 1
            && report.matches("unused machine `dead_helper`").count() == 1
            && report.matches("unused machine `island_a`").count() == 1
            && report.matches("unused machine `island_b`").count() == 1
            && !report.contains("used_build_helper")
            && !report.contains("USED_CONST")
            && !report.contains("UsedData")
            && !report.contains("UsedDomain")
            && !report.contains("used_generic")
            && !report.contains("used_helper")
            && !report.contains("contract_only")
            && !report.contains("guarded")
            && !report.contains("helper_for_public")
            && !report.contains("exported_api")
            && !report.contains("`main`")
            && !report.contains("`build`"),
        "{report}"
    );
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
    let scratch = project::stage(
        "unused-decl-dep-isolation",
        &[
            ("dep/build.omg", dependency_build),
            ("dep/lib.omg", dependency_library),
            ("build.omg", application_build),
            ("main.omg", application_main),
        ],
    );
    let output = project::omega(
        scratch.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && !report.contains("dep_dead") && !report.contains("unused "),
        "{report}"
    );
}
