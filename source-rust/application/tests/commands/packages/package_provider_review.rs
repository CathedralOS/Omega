// We test that package audit retains target-selected providers, public contract types,
// domain casts, elided lifetimes, and authored capability ceilings.
use super::{assert_audit_with_code, package_manifest, project, support};

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;

fn stage_reader_package(
    directory_prefix: &str,
    package_name: &str,
    select_local_reader: bool,
) -> TemporaryDirectory {
    let manifest = if select_local_reader {
        format!(
            "use reader.omg;\nmachine build(builder: @mutable BuildPlan) {{\n    builder.product = BuildProduct::Package {{ name: \"{package_name}\" }};\n    Build::select_provider::<|reader|::Reader, |reader|::LocalReader>(builder, linux_x86_64);\n}}"
        )
    } else {
        package_manifest(package_name)
    };
    project::stage(directory_prefix, &[("build.omg", &manifest)])
}

fn audit_reader(scratch_directory: &TemporaryDirectory, source: &str) -> (Option<i32>, String) {
    audit_reader_with_options(scratch_directory, source, &[])
}

fn audit_reader_with_options(
    scratch_directory: &TemporaryDirectory,
    source: &str,
    options: &[&str],
) -> (Option<i32>, String) {
    fs::write(scratch_directory.path().join("reader.omg"), source).unwrap();
    let base_arguments = ["packages", "audit", "--offline", "--target", "linux_x86_64"];
    let output = project::omega(
        scratch_directory.path(),
        &[&base_arguments[..], options].concat(),
    );
    (
        output.status.code(),
        String::from_utf8(output.stdout).unwrap(),
    )
}

fn assert_reader_fresh_analysis(scratch_directory: &TemporaryDirectory, source: &str) -> String {
    let (status, report) = audit_reader(scratch_directory, source);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");
    report
}

fn assert_reader_refused(
    scratch_directory: &TemporaryDirectory,
    source: &str,
    expected_fragments: &[&str],
) -> String {
    let (status, report) = audit_reader(scratch_directory, source);
    assert_eq!(status, Some(1), "{report}");
    for expected_fragment in expected_fragments {
        assert!(report.contains(expected_fragment), "{report}");
    }
    report
}

#[test]
fn private_effectful_providers_are_checked_without_publishing_inactive_methods() {
    let scratch_directory = TemporaryDirectory::create("private-provider-effects", false).unwrap();
    let fixture_directory = project::fixture_directory("packages/pass/private_provider_effects");
    for file_name in ["build.omg", "main.omg"] {
        fs::copy(
            fixture_directory.join(file_name),
            scratch_directory.path().join(file_name),
        )
        .unwrap();
    }
    for (target_name, selected_provider, inactive_provider) in [
        ("linux_x86_64", "LinuxReading", "MacReading"),
        ("macos_arm64", "MacReading", "LinuxReading"),
    ] {
        let report = assert_audit_with_code(scratch_directory.path(), target_name, &[], 0);
        assert!(
            report.contains(&format!("main.omg::{selected_provider}::read")),
            "{report}"
        );
        assert!(!report.contains(inactive_provider), "{report}");
    }
}

#[test]
fn review_retains_the_provider_already_checked_for_each_target() {
    let scratch_directory = project::stage(
        "review-selected-provider",
        &[
            (
                "build.omg",
                r#"use reading.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "reading" };
    Build::select_provider::<|app|::Reading, |app|::LinuxReading>(builder, linux_x86_64);
    Build::select_provider::<|app|::Reading, |app|::MacReading>(builder, macos_arm64);
}"#,
            ),
            (
                "reading.omg",
                "public boundary trait Reading { machine read() -> u64 reaches none; }
public LinuxReading satisfies Reading { machine read() -> u64 { 1 } }
public MacReading satisfies Reading { machine read() -> u64 { 2 } }",
            ),
        ],
    );
    for (target_name, provider_name, inactive_provider) in [
        ("linux_x86_64", "LinuxReading", "MacReading"),
        ("macos_arm64", "MacReading", "LinuxReading"),
    ] {
        let output = project::omega(
            scratch_directory.path(),
            &[
                "packages",
                "audit",
                "--offline",
                "--target",
                target_name,
                "--details",
            ],
        );
        assert!(
            matches!(output.status.code(), Some(0 | 3)),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let report = String::from_utf8(output.stdout).unwrap();
        let selected: Vec<_> = report
            .lines()
            .filter(|line| line.trim_start().starts_with("provider-type "))
            .collect();
        assert!(
            selected.iter().any(|line| line.contains(provider_name)),
            "{report}"
        );
        assert!(
            !selected.iter().any(|line| line.contains(inactive_provider)),
            "{report}"
        );
    }
}

#[test]
fn review_retains_owned_boundary_results_disclosed_by_public_data() {
    let scratch_directory = stage_reader_package("review-owned-result", "returned_status", true);
    let source = r#"public data Status { case Read(count: u64); }
public data Receipt [linear] { case Read(count: u64); }
public boundary trait Reader {
    machine status() -> Status reaches none;
    machine receipt() -> Receipt reaches none;
}
public LocalReader satisfies Reader {
    machine status() -> Status { Status::Read { count: 7 } }
    machine receipt() -> Receipt { Receipt::Read { count: 7 } }
}"#;
    let report = assert_reader_fresh_analysis(&scratch_directory, source);
    assert!(report.contains("public declarations: data 2"), "{report}");

    assert_reader_refused(
        &scratch_directory,
        &source.replace("public data Status", "data Status"),
        &[
            "exposes private declaration `Status` in its interface",
            "LocalReader::status",
        ],
    );
}

#[test]
fn review_retains_checked_domain_casts_at_their_declared_exposure() {
    let scratch_directory = stage_reader_package("review-domain-cast", "cast_contract", true);
    let source = r#"public domain u64::Handle;
public domain u64::Other;
public boundary trait Reader {
    machine take(handle: u64 in Handle) -> u64
    requires (handle as -Handle) != 0 reaches none;
}
public LocalReader satisfies Reader {
    machine take(handle: u64 in Handle) -> u64
    requires (handle as -Handle) != 0 { 17 }
}"#;
    assert_reader_fresh_analysis(&scratch_directory, source);
    assert_reader_refused(
        &scratch_directory,
        &source.replace("-Handle", "-Other"),
        &["does not carry `Other`"],
    );

    let private_domain = source.replace("public domain u64::Handle", "domain u64::Handle");
    assert_reader_refused(&scratch_directory, &private_domain, &["private domain"]);

    let private_schema = private_domain
        .replace("public boundary trait Reader", "boundary trait Reader")
        .replace("public LocalReader satisfies", "LocalReader satisfies");
    assert_reader_fresh_analysis(&scratch_directory, &private_schema);
}

#[test]
fn review_retains_core_policy_and_nominal_domain_parameters_together() {
    let scratch_directory =
        stage_reader_package("review-parameter-policy", "policy_boundary", true);
    let source = r#"use {omega}/language/core/numeric/numeric_policy.omg;
public domain u64::Km;
public boundary trait Reader {
    machine take(first: u64 in |numeric_policy|::Wrapping, second: u64 in Km & |numeric_policy|::Saturating, third: u64 in |numeric_policy|::Trapping) -> u64
    reaches none;
}
public LocalReader satisfies Reader {
    machine take(first: u64 in |numeric_policy|::Wrapping, second: u64 in Km & |numeric_policy|::Saturating, third: u64 in |numeric_policy|::Trapping) -> u64 { 17 }
}"#;
    assert_reader_fresh_analysis(&scratch_directory, source);

    // This declaration shadows core Wrapping; its nominal membership must survive review.
    let shadow = r#"use {omega}/language/core/numeric/numeric_policy.omg;
public domain u64::Wrapping;
public domain u64::Km;
public boundary trait Reader {
    machine take(first: u64 in Wrapping, second: u64 in Km & |numeric_policy|::Saturating, third: u64 in |numeric_policy|::Trapping) -> u64
    reaches none;
}
public LocalReader satisfies Reader {
    machine take(first: u64 in Wrapping, second: u64 in Km & |numeric_policy|::Saturating, third: u64 in |numeric_policy|::Trapping) -> u64 { 17 }
}"#;
    let report = assert_reader_fresh_analysis(&scratch_directory, shadow);
    assert!(report.contains("domains 2"), "{report}");
}

#[test]
fn review_checks_boundary_predicates_at_each_const_application() {
    let scratch_directory =
        stage_reader_package("review-const-predicates", "const_boundary", false);
    let source = r#"public boundary trait Reader {
    machine read<const Count: u64>(bytes: @[u8; Count], count: u64) -> u64
    requires count <= Count reaches none;
}
public LocalReader satisfies Reader {
    machine read<const Count: u64>(bytes: @[u8; Count], count: u64) -> u64
    requires count <= Count { count }
}
public machine four<'a>(bytes: @'a [u8; 4]) -> u64 reaches Reader { Reader::read::<4>(bytes, 3) }
public machine eight<'a>(bytes: @'a [u8; 8]) -> u64 reaches Reader { Reader::read::<8>(bytes, 7) }"#;
    assert_reader_fresh_analysis(&scratch_directory, source);
    assert_reader_refused(
        &scratch_directory,
        &source.replace("(bytes, 3)", "(bytes, 5)"),
        &["cannot prove requires clause"],
    );
}

#[test]
fn review_checks_predicates_of_a_lifetime_bound_requirement() {
    let scratch_directory =
        stage_reader_package("review-lifetime-predicates", "borrowed_boundary", false);
    let source = r#"data Name<'scope> { bytes: @'scope [u8; 4]; }
boundary trait Reader {
    machine open<'scope>(name: @Name<'scope>, mode: u32) -> i32
    requires mode == 2 reaches none;
}
public machine read(bytes: @[u8; 4]) -> i32 reaches Reader {
    let name: Name = Name { bytes: bytes };
    Reader::open(@name, 2)
}"#;
    assert_reader_fresh_analysis(&scratch_directory, source);
    assert_reader_refused(
        &scratch_directory,
        &source.replace("(@name, 2)", "(@name, 4)"),
        &["cannot prove requires clause"],
    );
}

#[test]
fn review_names_the_hidden_type_and_its_public_owner() {
    let scratch_directory =
        stage_reader_package("review-private-type-owner", "signature_edges", false);
    for published in [
        "public data Published { inner: Hidden; }",
        "public data Published = Hidden;",
    ] {
        let source = format!("data Hidden {{ value: u64; }}\n{published}");
        assert_reader_refused(
            &scratch_directory,
            &source,
            &["Hidden` in the public type of `", "Published`"],
        );
        assert_reader_fresh_analysis(&scratch_directory, &format!("public {source}"));
    }
}

#[test]
fn review_retains_a_domain_on_a_nested_borrowed_field() {
    let scratch_directory =
        stage_reader_package("review-nested-field-domain", "nested_fields", false);
    let source = r#"domain [u8; 4]::ValidPath;
data Name<'scope> { bytes: @'scope [u8; 4] in ValidPath; }
data Attributes<'scope> { name: @'scope Name<'scope>; }
boundary trait Reader {
    machine open<'scope>(attributes: @Attributes<'scope>) -> i32 reaches none;
}
public machine read() -> i32 reaches Reader {
    let bytes: [u8; 4] in ValidPath = [0u8, 0u8, 0u8, 0u8] as +ValidPath;
    let name: Name = Name { bytes: @bytes };
    let attributes: Attributes = Attributes { name: @name };
    Reader::open(@attributes)
}"#;
    assert_reader_fresh_analysis(&scratch_directory, source);

    // A public requirement cannot publish the package's private field contract.
    let leaked = source.replace("boundary trait Reader", "public boundary trait Reader");
    let (status, report) = audit_reader(&scratch_directory, &leaked);
    assert_eq!(status, Some(1), "{report}");
    assert!(
        report.contains("Reader::open") || report.contains("non-public declaration"),
        "{report}"
    );
}

#[test]
fn review_numbers_elided_input_lifetimes_and_reuses_the_returned_input() {
    let scratch_directory =
        stage_reader_package("review-elided-callable-signatures", "elided_inputs", false);
    let source = r#"public machine first_lane(first: @[u8; 4], second: @[u8; 4]) -> u8 { first[0] }
public machine reborrow(value: @u32) -> @u32 { value }"#;
    let (status, report) = audit_reader_with_options(&scratch_directory, source, &["--details"]);
    assert_eq!(status, Some(0), "{report}");
    let signature = |path: &str| {
        report
            .split_once(path)
            .unwrap()
            .1
            .split_once("field conformances {")
            .unwrap()
            .0
    };
    let first = signature(r#"string "reader.omg::first_lane""#);
    let reborrow = signature(r#"string "reader.omg::reborrow""#);
    fn lifetime_count(row: &str) -> &str {
        row.split_once("field lifetime_parameter_count {")
            .unwrap()
            .1
            .split_once('}')
            .unwrap()
            .0
            .trim()
    }
    assert_eq!(lifetime_count(first), "u64 2");
    assert_eq!(first.matches("region(owner(schema),ordinal(0))").count(), 1);
    assert_eq!(first.matches("region(owner(schema),ordinal(1))").count(), 1);
    assert_eq!(lifetime_count(reborrow), "u64 1");
    assert_eq!(
        reborrow.matches("region(owner(schema),ordinal(0))").count(),
        2
    );
}

#[test]
fn review_keeps_a_caller_chosen_borrow_in_a_requirement_result() {
    let scratch_directory =
        stage_reader_package("review-borrowed-result-payload", "review_paths", false);
    let source = r#"public data Rejection<'reason> { reason: @'reason [u8]; }
public data PlanResult<'reason> { case Accepted(code: u32); case Rejected(reason: Rejection<'reason>); }
public trait CallingPolicy { machine plan(signature: u32) -> PlanResult; }"#;
    let (status, report) = audit_reader_with_options(&scratch_directory, source, &["--details"]);
    assert_eq!(status, Some(0), "{report}");
    let requirement = report
        .split_once(r#"string "reader.omg::CallingPolicy::plan""#)
        .unwrap()
        .1;
    let field = |name: &str| {
        requirement
            .split_once(name)
            .unwrap()
            .1
            .split_once('}')
            .unwrap()
            .0
            .trim()
    };
    assert_eq!(field("field lifetime_parameter_count {"), "u64 1");
    let result = field("field return_type {");
    assert!(
        result.contains("PlanResult") && result.contains("ordinal(0)"),
        "{result}"
    );
    assert!(field("field returned_borrow_origins {").starts_with("sequence 0 {"));
}

#[test]
fn review_preserves_the_owning_record_of_an_invariant_field() {
    let scratch_directory = stage_reader_package("review-invariant-field", "review_scope", false);
    let source = "public data OtherCounters { used: u64; }
public data ReviewedCounters requires used <= 64, self.used <= 64 { used: u64; }";
    let (status, report) = audit_reader_with_options(&scratch_directory, source, &["--details"]);
    assert_eq!(status, Some(0), "{report}");
    let invariants = report
        .split_once(r#"string "reader.omg::ReviewedCounters""#)
        .unwrap()
        .1
        .split_once("field invariants {")
        .unwrap()
        .1
        .split_once("field members {")
        .unwrap()
        .0;
    assert!(
        invariants.trim_start().starts_with("sequence 1 {"),
        "{invariants}"
    );
    assert!(invariants.contains("tag domain_subject 10"));
    assert!(invariants.contains(r#"string "reader.omg::ReviewedCounters::used""#));
    assert!(!invariants.contains("OtherCounters"));
}

#[test]
fn public_generic_callables_review_their_own_checked_bodies() {
    let scratch_directory = stage_reader_package("review-public-generic", "review_scope", false);
    let source = r#"boundary trait Reader { machine read() -> u32 reaches Reader; }
boundary trait Idle { machine idle() reaches none; }
public machine uncalled<const Count: u64>(bytes: @[u8; Count]) -> u32
reaches Reader + Idle { Reader::read() }
public machine used<const Count: u64>(bytes: @[u8; Count]) -> u32 { 0u32 }
public machine use_two(a: @[u8; 2], b: @[u8; 4]) -> bool8 { used(a) == used(b) }"#;
    let (status, report) = audit_reader_with_options(&scratch_directory, source, &["--details"]);
    assert_eq!(status, Some(0), "{report}");
    let row = |name: &str| {
        let heading = format!(
            r#"callable "review_scope"::"reader.omg::{name}" role Public supply CheckedBody"#
        );
        assert_eq!(report.matches(&heading).count(), 1, "{report}");
        report
            .split_once(&heading)
            .unwrap()
            .1
            .split("\n  callable ")
            .next()
            .unwrap()
    };
    let uncalled = row("uncalled");
    let effect = |prefix: &str| {
        uncalled
            .lines()
            .find_map(|line| line.trim().strip_prefix(prefix))
            .unwrap()
    };
    assert!(effect("declared-reach ").contains("Idle"), "{uncalled}");
    let checked = effect("checked-reach ");
    assert!(
        checked.contains("Reader") && !checked.contains("Idle"),
        "{uncalled}"
    );
    assert!(row("used").contains("checked-reach []"), "{report}");
    let (_, schema) = report
        .split_once(r#"string "reader.omg::uncalled""#)
        .unwrap();
    let type_parameters = schema.split_once("field type_parameters {").unwrap().1;
    assert!(
        type_parameters.trim_start().starts_with("sequence 1 {"),
        "{schema}"
    );
    let parameters = type_parameters.split_once("field parameters {").unwrap().1;
    assert!(
        parameters.trim_start().starts_with("sequence 1 {"),
        "{schema}"
    );
}

#[test]
fn rootless_package_reviews_private_uefi_provider_without_an_entry() {
    let scratch_directory = project::stage(
        "rootless-uefi-selected-review",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "rootless_selected" };
    Build::select_provider::<|app|::Answer, |app|::SelectedAnswer>(builder, uefi_x86_64);
}"#,
            ),
            (
                "main.omg",
                r#"public boundary trait Answer { machine read() -> u32 reaches none; }
SelectedAnswer satisfies Answer { machine read() -> u32 { 7u32 } }
public machine answer() -> u32 invokes Answer { Answer::read() }
public machine calculate(value: f64) -> f64 { value + 1.0 }"#,
            ),
        ],
    );
    let report = assert_audit_with_code(scratch_directory.path(), "uefi_x86_64", &["--details"], 0);
    for expected in [
        "fresh-analysis complete",
        "public declarations: data 0 traits 1 conformances 0",
        r#"provider-type "rootless_selected"::"main.omg::SelectedAnswer""#,
        r#"schema "rootless_selected"::"main.omg::Answer""#,
        r#"binding "rootless_selected"::"main.omg::Answer::read" -> "rootless_selected"::"main.omg::SelectedAnswer::read" CheckedAdapter"#,
    ] {
        assert!(report.contains(expected), "{report}");
    }
    let applications = report
        .split_once("field boundary_applications {")
        .unwrap()
        .1
        .split_once("field restricted_build_requests {")
        .unwrap()
        .0;
    assert!(
        applications.contains("field realizations {\n        sequence 0 {"),
        "{applications}"
    );

    // Auditing a target with no provider selection must not invent the UEFI choice.
    let linux_report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 0);
    assert!(
        linux_report.contains("providers 0 families 0"),
        "{linux_report}"
    );
    assert!(!linux_report.contains("SelectedAnswer"), "{linux_report}");
}

#[test]
fn reviewed_service_rows_preserve_authored_provider_reach_and_checked_effects() {
    let probes_directory = support::repository_root().join("samples/spec/packages");

    // Review a staged copy: `omega.lock` is host-local and ignored under
    // `samples/`, so a lock left by an earlier build for another target would
    // otherwise make the checked-in sample answer for that host's targets.
    let staged_directory = TemporaryDirectory::create("reviewed-service-rows", false).unwrap();
    let staged_support = staged_directory
        .path()
        .join("reviewed_service_rows_support");
    fs::create_dir(&staged_support).unwrap();
    for file_name in ["build.omg", "main.omg", "operations.omg"] {
        fs::copy(
            probes_directory
                .join("reviewed_service_rows_support")
                .join(file_name),
            staged_support.join(file_name),
        )
        .unwrap();
    }

    let support_report = assert_audit_with_code(&staged_support, "macos_arm64", &["--details"], 0);
    assert!(
        support_report.contains("fresh-analysis complete"),
        "{support_report}"
    );
    fn callable_block<'a>(report: &'a str, name: &str) -> &'a str {
        let heading = format!(
            r#"callable "reviewed_service"::"operations.omg::{name}" role Public supply CheckedBody"#
        );
        report
            .split_once(&heading)
            .unwrap()
            .1
            .split("\n  callable ")
            .next()
            .unwrap()
    }
    let read_value = callable_block(&support_report, "read_value");
    assert!(
        read_value
            .contains(r#"declared-reach "reviewed_service"::"operations.omg::ReadCapability""#),
        "{read_value}"
    );
    assert!(
        read_value
            .contains(r#"checked-reach "reviewed_service"::"operations.omg::ReadCapability""#),
        "{read_value}"
    );
    assert!(
        read_value
            .contains(r#"declared-invocations "reviewed_service"::"operations.omg::Operations""#),
        "{read_value}"
    );
    let pure_value = callable_block(&support_report, "pure_value");
    assert!(
        pure_value.contains("declared-reach not declared"),
        "{pure_value}"
    );
    assert!(pure_value.contains("checked-reach []"), "{pure_value}");
    assert!(
        pure_value
            .contains(r#"declared-invocations "reviewed_service"::"operations.omg::Operations""#),
        "{pure_value}"
    );

    let staged_app = staged_directory.path().join("reviewed_service_rows");
    project::write(
        &staged_app,
        &[
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    mutable reviewed_service_dependency: DependencyDescription = |dependency|::from_source(Source::Path { location: "../reviewed_service_rows_support" });
    |dependency|::with_alias(@mutable reviewed_service_dependency, "reviewed_service");
    _ = |dependency|::add(builder, reviewed_service_dependency);
    builder.product = BuildProduct::InterpretedBuild { entry: "product.omg" };
}
"#,
            ),
            (
                "main.omg",
                r#"use {reviewed_service}/operations.omg;
Reader satisfies |operations|::Operations {
    machine read(value: i32) -> i32 reaches |operations|::ReadCapability { read_value_provider(value) }
    machine identity(value: i32) -> i32 { identity_provider(value) }
}
machine read_value_provider(value: i32) -> i32 { value }
machine identity_provider(value: i32) -> i32 { value }
data Main { }
machine check_reviewed_operations(main: @mutable Main) reaches |operations|::ReadCapability crashes? Trap {
    let read: i32 = |operations|::read_value(17);
    let pure: i32 = |operations|::pure_value(39);
    transition read == 17 && pure == 39 { true -> good(), false -> bad() }
    machine good() {}
    machine bad() crashes Trap { crash Trap; }
}

machine entry_start() reaches |operations|::ReadCapability crashes? Trap {
    mutable entry_storage: Main;
    check_reviewed_operations(@mutable entry_storage);
}
"#,
            ),
            (
                "product.omg",
                r#"use main.omg as product;
use {reviewed_service}/operations.omg;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "reviewed_service_rows" };
    mutable reviewed_service_dependency: DependencyDescription = |dependency|::from_source(Source::Path { location: "../reviewed_service_rows_support" });
    |dependency|::with_alias(@mutable reviewed_service_dependency, "reviewed_service");
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|operations|::ReadCapability>(builder)];
    let reviewed_service_registration: DependencyRegistration = |dependency|::add(builder, reviewed_service_dependency, @allowed[..]);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, linux_arm64);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, linux_x86_64);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, macos_arm64);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, macos_x86_64);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, windows_x86_64);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, uefi_x86_64);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, cross_platform_cli);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, local_unchecked);
    Build::select_provider::<|operations|::Operations, |product|::Reader>(builder, alpha_bootstrap);
    Build::bind(builder, linux_x86_64::ProgramEntry, |product|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |product|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |product|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |product|::entry_start);
    Build::bind(builder, windows_x86_64::ProgramEntry, |product|::entry_start);
}
"#,
            ),
        ],
    );

    let application_report = assert_audit_with_code(&staged_app, "macos_arm64", &["--details"], 0);
    for expected in [
        "fresh-analysis complete",
        r#"provider-type "reviewed_service_rows"::"main.omg::Reader""#,
        r#"binding "reviewed_service"::"operations.omg::Operations::read" -> "reviewed_service_rows"::"main.omg::Reader::read" CheckedAdapter"#,
        r#"binding "reviewed_service"::"operations.omg::Operations::identity" -> "reviewed_service_rows"::"main.omg::Reader::identity" CheckedAdapter"#,
    ] {
        assert!(
            application_report.contains(expected),
            "{application_report}"
        );
    }
    let read_method = application_report
        .split_once(r#"method "read" "reviewed_service"::"operations.omg::Operations::read""#)
        .unwrap()
        .1
        .split("\n    method ")
        .next()
        .unwrap();
    assert!(
        read_method.contains(
            r#"service-authority-reach "reviewed_service"::"operations.omg::ReadCapability""#
        ),
        "{read_method}"
    );
    let identity_method = application_report
        .split_once(
            r#"method "identity" "reviewed_service"::"operations.omg::Operations::identity""#,
        )
        .unwrap()
        .1
        .split("\n  terminal-permission-services ")
        .next()
        .unwrap();
    assert!(
        identity_method.contains("service-authority-reach []"),
        "{identity_method}"
    );

    // Negative twin: an implementation authoring a capability outside its requirement's ceiling must reject.
    let ceiling_directory = project::stage(
        "review-provider-reach-ceiling",
        &[(
            "build.omg",
            r#"use reader.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "provider_reach_ceiling" };
    Build::select_provider::<|reader|::Operations, |reader|::Reader>(builder, linux_x86_64);
}"#,
        )],
    );
    let valid = r#"public boundary trait ReadCapability {}
public boundary trait Operations {
    machine read(value: i32) -> i32 reaches ReadCapability;
    machine identity(value: i32) -> i32 reaches none;
}
Reader satisfies Operations {
    machine read(value: i32) -> i32 reaches ReadCapability { value }
    machine identity(value: i32) -> i32 { value }
}"#;
    assert_reader_fresh_analysis(&ceiling_directory, valid);

    let exceeding = valid.replace(
        "machine identity(value: i32) -> i32 { value }",
        "machine identity(value: i32) -> i32 reaches ReadCapability { value }",
    );
    assert_reader_refused(&ceiling_directory, &exceeding, &[]);
}

#[test]
fn only_a_library_can_defer_a_selected_providers_input_to_its_consumer() {
    let scratch_directory = project::stage(
        "symbolic-provider-input",
        &[(
            "reading.omg",
            "public boundary trait Reading { machine read() -> u64 reaches none; }
public boundary trait Input { machine get() -> u64 reaches none; }
public Adapter satisfies Reading { machine read() -> u64 { Input::get() } }
public machine main() { _ = Reading::read(); }",
        )],
    );
    for (product_kind, entry_binding) in [
        ("Package", ""),
        (
            "Application",
            "Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);",
        ),
    ] {
        fs::write(
            scratch_directory.path().join("build.omg"),
            format!(
                r#"use reading.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::{product_kind} {{ name: "reading" }};
    Build::select_provider::<|app|::Reading, |app|::Adapter>(builder, linux_x86_64);
    {entry_binding}
}}"#
            ),
        )
        .unwrap();
        let output = project::omega(
            scratch_directory.path(),
            &[
                "packages",
                "audit",
                "--offline",
                "--target",
                "linux_x86_64",
                "--details",
            ],
        );
        let report = String::from_utf8(output.stdout).unwrap();
        if entry_binding.is_empty() {
            assert!(
                report
                    .lines()
                    .any(|line| line.contains("provider-type") && line.contains("Adapter")),
                "{report}"
            );
        } else {
            assert!(
                report.contains("Input::get") && report.contains("has no provider"),
                "{report}"
            );
        }
    }
}

#[test]
fn review_accepts_some_openings_native_export_machines_and_layout_domain_contracts() {
    // 1. `some` existential type opening (`Reader<some S>`) erases to the public `Reader` carrier.
    let some_directory = project::stage(
        "review-some-reader",
        &[
            (
                "main.omg",
                include_str!("../../fixtures/callables/run/some_reader/main.omg"),
            ),
            (
                "build.omg",
                &super::application_manifest_with_dependencies(
                    "saved_readers",
                    "linux_x86_64",
                    &[],
                ),
            ),
        ],
    );
    let report = assert_audit_with_code(some_directory.path(), "linux_x86_64", &[], 0);
    assert!(!report.contains("fresh-analysis unavailable"), "{report}");

    // 2. Public native-exported product machine is retained and passes package review.
    let export_directory = project::stage(
        "review-native-export-machine",
        &[
            (
                "main.omg",
                "public machine exported_add(value: u64) -> u64 { value +% 1u64 }",
            ),
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "native_export_review" };
    Build::export_native::<|app|::exported_add>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "exported_add",
            version: "",
            section: "",
        },
    );
}"#,
            ),
        ],
    );
    let report = assert_audit_with_code(export_directory.path(), "linux_x86_64", &[], 0);
    assert!(
        !report.contains("fresh-analysis unavailable") && report.contains("main.omg::exported_add"),
        "{report}"
    );

    // 3. Domain membership contracts over `CLayout<T>` (`LayoutStorage`) carriers pass review.
    let clayout_directory = project::stage(
        "review-clayout-domain",
        &[
            (
                "main.omg",
                r#"use {omega}/language/core/memory/access.omg as policy;
use {omega}/language/core/memory/c_layout.omg as abi;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflection;
public data ProtocolFields { marker: u8; apply: address; }
public data Protocol = |abi|::CLayout<ProtocolFields>;
public domain ProtocolFields::Initialized access ProtocolIssuance;
ProtocolIssuance satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan reaches none {
        |policy|::new_plan(@schema, |layout|::Issuance::Only { routes: [
            |reflection|::callable(TableSource::provide)
        ] })
    }
}
public data IssuedTable { table: Protocol in ProtocolFields::Initialized; }
public boundary trait TableSource {
    machine provide(slot: u32) -> IssuedTable reaches none ensures result.table in ProtocolFields::Initialized;
}
public machine main() reaches none {
    _ = TableSource::provide(0u32);
}"#,
            ),
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "clayout_domain_review" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::TableSource::provide>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "/tmp/libomega_reference.so",
                symbol: "provide",
                version: "TABLE_1",
            },
        },
    );
}"#,
            ),
        ],
    );
    let report = assert_audit_with_code(clayout_directory.path(), "linux_x86_64", &[], 3);
    assert!(
        !report.contains("fresh-analysis unavailable")
            && report.contains("ProtocolFields::Initialized")
            && report.contains("used in predicate of"),
        "{report}"
    );
}

#[test]
fn review_projects_wasm_and_uefi_sealed_external_providers_and_refuses_wrong_target() {
    // Positive twin 1: Wasm target sealed external provider (`WasmMemoryNativeProvider`).
    let wasm_directory = project::stage(
        "review-wasm-external-provider",
        &[
            (
                "build.omg",
                r#"use {omega}/language/core/wasm_primitives.omg as wasm;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "wasm_external_review" };
    Build::select_provider::<|wasm|::WasmMemory, |wasm|::WasmMemoryNativeProvider>(builder, wasm32_wasi);
}"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/wasm_primitives.omg as wasm;
public machine grow_one() -> i64 invokes |wasm|::WasmMemory {
    |wasm|::WasmMemory::grow_pages(1u64)
}"#,
            ),
        ],
    );
    let wasm_report =
        assert_audit_with_code(wasm_directory.path(), "wasm32_wasi", &["--details"], 0);
    assert!(
        wasm_report.contains("fresh-analysis complete")
            && !wasm_report.contains("fresh-analysis unavailable")
            && wasm_report.contains("CompilerIntrinsic"),
        "{wasm_report}"
    );

    // Positive twin 2: UEFI fixed-image sealed external provider (`ProgramImageNativeProvider`).
    let uefi_directory = project::stage(
        "review-uefi-external-provider",
        &[
            (
                "build.omg",
                r#"use {omega}/language/core/process/program_image.omg as image;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "uefi_external_review" };
    Build::select_provider::<|image|::ProgramImage, |image|::ProgramImageNativeProvider>(builder, uefi_x86_64);
}"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/process/program_image.omg as image;
public machine suffix_start() -> address invokes |image|::ProgramImage {
    |image|::ProgramImage::retained_suffix_start()
}"#,
            ),
        ],
    );
    let uefi_report =
        assert_audit_with_code(uefi_directory.path(), "uefi_x86_64", &["--details"], 0);
    assert!(
        uefi_report.contains("fresh-analysis complete")
            && !uefi_report.contains("fresh-analysis unavailable")
            && uefi_report.contains("CompilerIntrinsic"),
        "{uefi_report}"
    );

    // Negative twin 1: auditing the UEFI package for `linux_x86_64` must not leak
    // the UEFI sealed intrinsic plan onto Linux.
    let off_target_report =
        assert_audit_with_code(uefi_directory.path(), "linux_x86_64", &["--details"], 0);
    assert!(
        off_target_report.contains("providers 0 families 0")
            && !off_target_report.contains("ProgramImageNativeProvider"),
        "{off_target_report}"
    );

    // Negative twin 2: an Application selecting UEFI `ProgramImageNativeProvider`
    // on `linux_x86_64` fails closed.
    let wrong_target_directory = project::stage(
        "review-uefi-external-provider-wrong-target",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/language/core/process/program_image.omg as image;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "uefi_wrong_target" };
    Build::select_provider::<|image|::ProgramImage, |image|::ProgramImageNativeProvider>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/process/program_image.omg as image;
public machine main() invokes |image|::ProgramImage {
    _ = |image|::ProgramImage::retained_suffix_start();
}"#,
            ),
        ],
    );
    let output = project::omega(
        wrong_target_directory.path(),
        &["packages", "audit", "--offline", "--target", "linux_x86_64"],
    );
    assert_ne!(
        output.status.code(),
        Some(0),
        "UEFI sealed intrinsic on linux_x86_64 must fail closed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn review_projects_inherited_provider_services_method_lifetimes_and_numeric_intrinsics() {
    // Positive twin 1: Service inheritance with parent-declared and child-declared methods.
    let inherited_directory = project::stage(
        "review-inherited-provider-service",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "inherited_provider_review" };
    Build::select_provider::<|app|::ExtendedClock, |app|::LocalExtendedClock>(builder, linux_x86_64);
}"#,
            ),
            (
                "main.omg",
                r#"public boundary trait BaseClock {
    machine tick() -> u64 reaches none;
}
public boundary trait ExtendedClock: BaseClock {
    machine tock() -> u64 reaches none;
}
public LocalExtendedClock satisfies ExtendedClock {
    machine tick() -> u64 { 10u64 }
    machine tock() -> u64 { 20u64 }
}
public machine read_both() -> u64 invokes ExtendedClock {
    ExtendedClock::tick() +% ExtendedClock::tock()
}"#,
            ),
        ],
    );
    let inherited_report = assert_audit_with_code(
        inherited_directory.path(),
        "linux_x86_64",
        &["--details"],
        0,
    );
    assert!(
        inherited_report.contains("fresh-analysis complete")
            && inherited_report.contains("LocalExtendedClock")
            && inherited_report.contains("BaseClock::tick")
            && inherited_report.contains("ExtendedClock::tock"),
        "{inherited_report}"
    );

    // Positive twin 2: Lifetime-parameterized boundary method + float numeric intrinsics.
    let lifetime_numeric_directory = project::stage(
        "review-lifetime-provider-and-numerics",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "lifetime_numeric_review" };
    Build::select_provider::<|app|::Loan, |app|::LocalLoan>(builder, linux_x86_64);
}"#,
            ),
            (
                "main.omg",
                r#"public data Cell [copy] { value: u32; }
public boundary trait Loan {
    machine read<'storage>(cell: @'storage Cell) -> u32 reaches none;
}
public LocalLoan satisfies Loan {
    machine read<'storage>(cell: @'storage Cell) -> u32 { cell.value }
}
public machine read_and_scale(cell: @Cell, factor: f64) -> f64 invokes Loan {
    let raw: u32 = Loan::read(cell);
    let scaled: f64 = -(factor * 2.5) + 1.0;
    transition raw == 0u32 {
        true -> scaled,
        false -> scaled + 0.5
    }
}"#,
            ),
        ],
    );
    let lifetime_report = assert_audit_with_code(
        lifetime_numeric_directory.path(),
        "linux_x86_64",
        &["--details"],
        0,
    );
    assert!(
        lifetime_report.contains("fresh-analysis complete")
            && lifetime_report.contains("LocalLoan")
            && lifetime_report.contains("CheckedAdapter"),
        "{lifetime_report}"
    );
}
