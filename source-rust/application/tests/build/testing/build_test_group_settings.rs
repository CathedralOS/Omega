// Tests per-group test settings, deferred checking of disabled groups, trait-argument filtering,
// and required-native refusals under `omega run --tests`.

use super::{build_manifest, project};

const BUILD: &str = "use main.omg as app;\n\
use {omega}/build/dependency.omg;\n\
machine build(builder: @mutable BuildPlan) suspends? {\n\
    builder.product = BuildProduct::Application { name: \"group_settings\" };\n\
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
    let muted: TestGroup = builder.tests.group::<|app|::Checks::muted>();\n\
    muted.disabled = false;\n\
    let dependency: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: \"kit\" }));\n\
    suspends? Build::prepare_dependency(builder, dependency);\n\
    let live: TestGroup = builder.tests.group::<|app|::Checks::live>();\n\
    live.disabled = true;\n\
    muted.disabled = 2u32 + 3u32 == 5u32;\n\
    live.disabled = !live.disabled;\n\
}";

const PRODUCT: &str = "trait Checks {\n\
    machine muted() crashes? Trap;\n\
    machine live() crashes? Trap;\n\
}\n\
machine would_crash() satisfies Checks::muted crashes? Trap { crash Trap; }\n\
machine still_runs() satisfies Checks::live crashes? Trap {}\n\
machine main() {}\n";

fn run_test_build(product_source: &str, build_source: &str) -> (bool, String) {
    // An unregistered directory under the root is ordinary product source,
    // so the `kit` package is staged only for a Build that registers it.
    let mut files = vec![("main.omg", product_source), ("build.omg", build_source)];
    let kit_manifest = build_manifest::package_manifest("kit", "", "");
    if build_source.contains(r#"location: "kit""#) {
        files.extend([
            ("kit/build.omg", kit_manifest.as_str()),
            ("kit/main.omg", "public machine version() -> u32 { 1u32 }"),
        ]);
    }
    let (_, output, report) = project::stage_and_run(
        "group-settings",
        &files,
        &["build", "--tests", "--target", "linux_x86_64", "build.omg"],
    );
    (output.status.success(), report)
}

fn test_group_manifest(product_name: &str, group_statements: &str) -> String {
    build_manifest::hosted_application_manifest(
        product_name,
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &[],
        &[],
        group_statements,
    )
}

#[test]
fn bound_and_discarded_group_receipts_both_register() {
    let manifest = test_group_manifest(
        "mixed_receipts",
        "    _ = builder.tests.group::<|app|::Checks::live>();\n\
    let muted: TestGroup = builder.tests.group::<|app|::Checks::muted>();\n\
    muted.disabled = true;",
    );
    let (succeeded, report) = run_test_build(PRODUCT, &manifest);
    assert!(
        succeeded
            && report.contains("group `Checks::muted` (target `linux_x86_64`): disabled")
            && report.contains(
                "test `still_runs` in group `Checks::live` (target `linux_x86_64`): passed on Psi"
            ),
        "{report}"
    );
}

#[test]
fn independent_groups_keep_their_last_evaluated_settings() {
    let (succeeded, report) = run_test_build(PRODUCT, BUILD);
    assert!(
        succeeded
            && report.contains("group `Checks::muted` (target `linux_x86_64`): disabled")
            && report.contains(
                "test `still_runs` in group `Checks::live` (target `linux_x86_64`): passed on Psi"
            ),
        "{report}"
    );

    let (succeeded, report) = run_test_build(PRODUCT, &BUILD.replace("== 5u32", "== 6u32"));
    assert!(
        !succeeded
            && report.contains("test `would_crash` in group `Checks::muted` failed on the Psi interpreter engine: crashed with Trap"),
        "{report}"
    );
}

#[test]
fn a_disabled_group_defers_its_bodies_until_enabled() {
    let product = PRODUCT.replace("crash Trap;", "absent_machine();");
    let (succeeded, report) = run_test_build(&product, BUILD);
    assert!(
        succeeded && report.contains("group `Checks::muted` (target `linux_x86_64`): disabled"),
        "{report}"
    );

    let (succeeded, report) = run_test_build(&product, &BUILD.replace("== 5u32", "== 6u32"));
    assert!(
        !succeeded && report.contains("this call has no visible declaration in its source scope"),
        "{report}"
    );
}

#[test]
fn trait_arguments_select_the_exact_satisfaction_edges() {
    let product = "data ScanFixture { value: u8; }\n\
data WriteFixture { value: u8; }\n\
trait Checks<T> { machine memory() crashes? Trap; }\n\
machine scan() satisfies Checks<ScanFixture>::memory crashes? Trap {}\n\
machine write() satisfies Checks<WriteFixture>::memory crashes? Trap { crash Trap; }\n\
machine main() {}";
    let manifest = test_group_manifest(
        "applied_groups",
        "    _ = builder.tests.group::<|app|::Checks<|app|::ScanFixture>::memory>();\n\
    let writes: TestGroup = builder.tests.group::<|app|::Checks<|app|::WriteFixture>::memory>();\n\
    writes.disabled = true;",
    );
    let (succeeded, report) = run_test_build(product, &manifest);
    assert!(
        succeeded
            && report.contains("test `scan` in group `Checks<ScanFixture>::memory`")
            && report
                .contains("group `Checks<WriteFixture>::memory` (target `linux_x86_64`): disabled"),
        "{report}"
    );

    let (succeeded, report) =
        run_test_build(product, &manifest.replace("writes.disabled = true;", ""));
    assert!(
        !succeeded
            && report.contains("test `write` in group `Checks<WriteFixture>::memory`")
            && report.contains("crashed with Trap")
            && !report.contains("test `write` in group `Checks<ScanFixture>::memory`"),
        "{report}"
    );

    let (succeeded, report) = run_test_build(
        product,
        &manifest.replace("Checks<|app|::WriteFixture>", "Checks<|app|::ScanFixture>"),
    );
    assert!(
        !succeeded && report.contains("test group registration repeats the same requirement"),
        "{report}"
    );
}

#[test]
fn run_stops_before_the_entry_when_a_group_requires_a_native_test() {
    let manifest = test_group_manifest(
        "required_native",
        "    let group: TestGroup = builder.tests.group::<|app|::Checks::live>();\n\
    TestGroup::engine(group, linux_x86_64, TestEngine::Native, TestEnginePolicy::Required);",
    );
    project::stage_and_assert_omega_refused(
        "run-required-native-test",
        &[("main.omg", PRODUCT), ("build.omg", &manifest)],
        &["run", "--tests", "--target", "linux_x86_64", "build.omg"],
        &[
            "use `omega build --tests` for required native test execution",
            "passed on Psi interpreter",
        ],
    );
}
