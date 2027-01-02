// We test compile-time and runtime reflection field, schema, and case queries,
// ordered record-field visitation, callback precondition rejection, and the
// wire-protocol round-trip sample.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use std::path::Path;

fn fixture(name: &str) -> std::path::PathBuf {
    support::repository_root().join(name)
}

fn invoke(route: &[&str], name: &str) -> (bool, String) {
    let (status, report) = run_project(route, &fixture(name));
    (status == Some(0), report)
}

fn run_project(route: &[&str], project: &Path) -> (Option<i32>, String) {
    let output = project::observe(project, &[route, &["build.omg"][..]].concat());
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    // We run some fixtures directly in-tree under `samples/` and `tests/fixtures/`,
    // so we clear build outputs and `omega.lock` afterward to keep the worktree clean.
    let _ = std::fs::remove_dir_all(project.join("build"));
    let _ = std::fs::remove_file(project.join("omega.lock"));
    (output.status.code(), report)
}

#[test]
fn runtime_visitors_preserve_field_order_and_mutate_the_actual_fields() {
    for fact in ["typed_reflection", "typed_reflection_mutation"] {
        let project = support::repository_root()
            .join("samples/spec/language")
            .join(fact)
            .join("local");
        for command in ["run", "build"] {
            let (status, report) = run_project(&[command], &project);
            assert_eq!(status, Some(0), "{fact}: {report}");
        }
    }
}

#[test]
fn runtime_visitors_reject_callbacks_that_exclude_an_actual_field_type() {
    for fact in ["typed_reflection", "typed_reflection_mutation"] {
        let project = support::repository_root()
            .join("samples/spec/language")
            .join(fact)
            .join("invalid_local");
        let (status, report) = run_project(&["--check"], &project);
        assert_ne!(status, Some(0), "{fact}: {report}");
        assert!(
            report.contains("the type arguments of this application do not meet its requirement"),
            "{fact}: {report}"
        );
    }
}

#[test]
fn field_collections_match_direct_selectors_and_report_absence() {
    let path = "source-rust/application/tests/fixtures/reflection/run/field_enumeration";
    for command in ["run", "build"] {
        let (success, report) = invoke(&[command], path);
        assert!(success, "{report}");
    }
}

#[test]
fn enumerating_fields_requires_a_type_operand() {
    let build = include_str!("../../fixtures/reflection/run/field_enumeration/build.omg");
    let main_source = include_str!("../../fixtures/reflection/run/field_enumeration/main.omg")
        .replace("::fields(u32)", "::fields(17u32)");
    let project = project::stage(
        "field-operand",
        &[("build.omg", build), ("main.omg", &main_source)],
    );
    let (status, report) = run_project(&["--check"], project.path());
    assert_ne!(status, Some(0), "{report}");
    assert!(report.contains("requires its selected type"), "{report}");
}

#[test]
fn schema_accepts_a_policy_qualified_primitive_application() {
    let source = r"
use {omega}/language/core/types/reflect.omg;
use {omega}/language/core/numeric/numeric_policy.omg;
machine describe() -> |reflect|::TypeSchema {
    |reflect|::schema::<u13 in |numeric_policy|::Wrapping>()
}";
    let project = project::stage("qualified-primitive-schema", &[("main.omg", source)]);
    let output = project::observe(project.path(), &["--check", "main.omg"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn generic_reflection_queries_require_visible_subjects_and_selected_members() {
    let build = include_str!("../../fixtures/reflection/run/field_enumeration/build.omg");
    let build = build_manifest::insert_before_first_bind(
        &format!("use {{omega}}/build/dependency.omg;\n{build}"),
        &project::package_dependency("builder", "task-scheduler"),
    );
    let fixture = include_str!("../../fixtures/reflection/run/field_enumeration/main.omg");
    let schema = "schema::<Ledger<Balance>>()";
    let field = "field(Ledger::<Balance>::balance)";
    let case = "case_of(|option|::Optional::<Payload>::Some)";
    for (original, replacement, expected) in [
        (
            case,
            "case_of(|option|::Optional::<Payload>::None {})",
            "requires an uninvoked path",
        ),
        (
            case,
            "case_of(|option|::Optional::<Payload>::Some::value)",
            "requires its exact resolved case declaration",
        ),
        (
            case,
            "case_of(|task_scheduler|::FixedRunAttempt::<u64, u64>::Completed)",
            "not public to a foreign package",
        ),
        (
            schema,
            "schema::<@Balance>()",
            "does not have its selected scalar carrier",
        ),
        (
            schema,
            "schema::<|task_scheduler|::FixedRunAttempt<u64, u64>>()",
            "not public to a foreign package",
        ),
        (
            field,
            "field(|task_scheduler|::FixedRunAttempt::<u64, u64>::Completed::value)",
            "not public to a foreign package",
        ),
        (
            field,
            "field(Ledger::<Balance>::missing)",
            "has no member `missing`",
        ),
    ] {
        let main_source = format!(
            "use {{task_scheduler}}/task_scheduler.omg;\n{}",
            fixture.replace(original, replacement),
        );
        let project = project::stage(
            "reflection-author",
            &[("build.omg", &build), ("main.omg", &main_source)],
        );
        let (status, report) = run_project(&["--check"], project.path());
        assert_ne!(status, Some(0), "{replacement}: {report}");
        assert!(report.contains(expected), "{replacement}: {report}");
    }
}

#[test]
fn inspecting_a_record_calls_the_callback_once_per_field_when_interpreted_and_built() {
    for command in ["run", "build"] {
        let (success, report) = invoke(
            &[command],
            "source-rust/application/tests/fixtures/reflection/run/inspect_record_fields",
        );
        assert!(success, "{report}");
    }
}

#[test]
fn transparent_aliases_keep_the_records_identity_and_runtime_fields() {
    let build = include_str!("../../fixtures/reflection/run/inspect_record_fields/build.omg");
    let source = r#"
use {omega}/language/core/types/reflect.omg;

data Peer [copy] {
    # 4 port: u64;
    # 19 network: u64;
}
data Endpoint = Peer;
data Remote = Endpoint;

machine describe<Kind>(total: @mutable u64, info: @|reflect|::FieldInfo) requires Kind == u64 {
    $total = $total +% match info.has_stable_number && info.owner_identity == "Peer" {
        true -> info.stable_number,
        false -> 0u64
    };
}
machine read<Kind>(total: @mutable u64, info: @|reflect|::FieldInfo, value: @Kind) requires Kind == u64 {
    $total = $total +% $value;
}
machine increment<Kind>(total: @mutable u64, info: @|reflect|::FieldInfo, value: @mutable Kind) requires Kind == u64 {
    $value = $value +% info.stable_number;
    $total = $total +% 1u64;
}

public machine main() crashes? Trap {
    mutable total: u64;
    mutable peer: Peer = Peer { port: 80, network: 3 };
    |reflect|::inspect_record_fields::<Remote, describe>(@mutable total);
    |reflect|::visit_runtime_fields::<Endpoint, read>(@peer, @mutable total);
    |reflect|::visit_runtime_fields_mut::<Remote, increment>(@mutable peer, @mutable total);
    transition total == 108 && peer.port == 84 && peer.network == 22 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    let project = project::stage(
        "reflection-record-alias",
        &[("build.omg", build), ("main.omg", source)],
    );
    for command in ["run", "build"] {
        let (status, report) = run_project(&[command], project.path());
        assert_eq!(status, Some(0), "{command}: {report}");
    }
}

#[test]
fn field_type_guards_select_the_typed_value_after_earlier_runtime_arms() {
    let build = include_str!("../../fixtures/reflection/run/inspect_record_fields/build.omg");
    let source = r"
use {omega}/language/core/types/reflect.omg;
data Observation {
    # 20 high: u64;
    # 35 online: bool8;
    # 48 other: bool8;
}
data Sample = Observation;

machine boolean(value: bool8) -> u64 {
    transition value {
        true -> 1,
        false -> 0
    }
}

machine visit<Kind>(seen: @mutable u64, info: @|reflect|::FieldInfo, value: @Kind)
    requires Kind == u64 || Kind == bool8
{
    let decoded: u64 = match {
        info.stable_number == 48 -> 5,
        Kind == bool8 -> boolean($value),
        _ -> $value as u64
    };
    $seen = $seen +| decoded;
}

public machine main() crashes? Trap {
    mutable found: u64;
    let input: Observation = Observation { high: 12, online: true, other: false };
    |reflect|::visit_runtime_fields::<Sample, visit>(@input, @mutable found);
    transition found == 18 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
";
    let project = project::stage(
        "reflection-type-guard",
        &[("build.omg", build), ("main.omg", source)],
    );
    for command in ["run", "build"] {
        let (status, report) = run_project(&[command], project.path());
        assert_eq!(status, Some(0), "{command}: {report}");
    }
}

#[test]
fn a_callback_with_a_precondition_the_binder_does_not_publish_is_refused() {
    let name = "source-rust/application/tests/fixtures/reflection/fail/inspect_record_fields_input_precondition";
    let expected = std::fs::read_to_string(fixture(name).join("expected.txt")).unwrap();
    let (success, report) = invoke(&["--check"], name);
    assert!(!success, "{report}");
    assert!(report.contains(expected.trim()), "{report}");
    assert!(report.contains("main.omg:21:5"), "{report}");
}

#[test]
fn a_parameter_description_retains_a_non_first_formal_when_interpreted_and_built() {
    for command in ["run", "build"] {
        let (success, report) = invoke(
            &[command],
            "tests/fixtures/reflection/run/parameter_description",
        );
        assert!(success, "{report}");
    }
}

#[test]
fn an_address_field_cannot_substitute_for_a_parameter_declaration() {
    let name = "tests/fixtures/reflection/fail/parameter_description_wrong_kind";
    let expected = std::fs::read_to_string(fixture(name).join("expected.txt")).unwrap();
    let (success, report) = invoke(&["--check"], name);
    assert!(!success, "{report}");
    assert!(report.contains(expected.trim()), "{report}");
}

#[test]
fn runtime_visitors_preserve_the_contexts_borrowed_storage() {
    for command in ["run", "build"] {
        let (success, report) = invoke(
            &[command],
            "source-rust/application/tests/fixtures/reflection/run/borrowed_context",
        );
        assert!(success, "{report}");
    }
}

#[test]
fn the_wire_program_round_trips_thirteen_bytes_and_every_field() {
    let project = support::repository_root().join("samples/programs/systems/wire_protocol");
    for command in ["run", "build"] {
        let (status, report) = run_project(&[command], &project);
        assert_eq!(status, Some(70), "{report}");
        assert!(
            report.lines().any(
                |line| line == "PASS: 13 bytes round-tripped with every field intact (exit 70)"
            ),
            "{report}"
        );
    }
}

#[test]
fn final_expressions_run_all_five_reflection_visitors() {
    let build = include_str!("../../fixtures/reflection/run/final_expression_visitation/build.omg");
    let tests = include_str!("../../fixtures/reflection/run/final_expression_visitation/tests.omg");
    let (_scratch, report) = project::stage_and_assert_omega_succeeds(
        "final-expression-visitation",
        &[("build.omg", build), ("tests.omg", tests)],
        &["build", "--compare-tests", "build.omg"],
    );
    assert!(report.contains("native/Psi comparison agrees"), "{report}");
}

#[test]
fn active_visitors_resolve_generic_subjects() {
    let build = include_str!("../../fixtures/reflection/run/generic_active_visitation/build.omg");
    let tests = include_str!("../../fixtures/reflection/run/generic_active_visitation/tests.omg");
    let (_scratch, report) = project::stage_and_assert_omega_succeeds(
        "generic-active-visitation",
        &[("build.omg", build), ("tests.omg", tests)],
        &["build", "--compare-tests", "build.omg"],
    );
    assert!(report.contains("native/Psi comparison agrees"), "{report}");
}
