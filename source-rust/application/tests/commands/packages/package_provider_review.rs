// We test that package audit retains target-selected providers, public contract types,
// domain casts, elided lifetimes, and authored capability ceilings.
use super::project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;

#[test]
fn private_effectful_providers_are_checked_without_publishing_inactive_methods() {
    let project = TemporaryDirectory::create("private-provider-effects", false).unwrap();
    let fixture = super::support::repository_root()
        .join("source-rust/application/tests/fixtures/packages/pass/private_provider_effects");
    for file in ["build.omg", "main.omg"] {
        fs::copy(fixture.join(file), project.path().join(file)).unwrap();
    }
    for (target, selected, inactive) in [
        ("linux_x86_64", "LinuxReading", "MacReading"),
        ("macos_arm64", "MacReading", "LinuxReading"),
    ] {
        let output = project::omega(
            project.path(),
            &["packages", "audit", "--offline", "--target", target],
        );
        let report = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(0),
            "{report}{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            report.contains(&format!("main.omg::{selected}::read")),
            "{report}"
        );
        assert!(!report.contains(inactive), "{report}");
    }
}

#[test]
fn review_retains_the_provider_already_checked_for_each_target() {
    let project = TemporaryDirectory::create("review-selected-provider", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use reading.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "reading" };
    Build::select_provider::<|app|::Reading, |app|::LinuxReading>(builder, linux_x86_64);
    Build::select_provider::<|app|::Reading, |app|::MacReading>(builder, macos_arm64);
}"#,
    )
    .unwrap();
    fs::write(
        project.path().join("reading.omg"),
        "public boundary trait Reading { machine read() -> u64 reaches none; }
public LinuxReading satisfies Reading { machine read() -> u64 { 1 } }
public MacReading satisfies Reading { machine read() -> u64 { 2 } }",
    )
    .unwrap();
    for (target, provider, inactive) in [
        ("linux_x86_64", "LinuxReading", "MacReading"),
        ("macos_arm64", "MacReading", "LinuxReading"),
    ] {
        let output = project::omega(
            project.path(),
            &[
                "packages",
                "audit",
                "--offline",
                "--target",
                target,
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
            selected.iter().any(|line| line.contains(provider)),
            "{report}"
        );
        assert!(
            !selected.iter().any(|line| line.contains(inactive)),
            "{report}"
        );
    }
}

#[test]
fn review_retains_owned_boundary_results_disclosed_by_public_data() {
    let project = TemporaryDirectory::create("review-owned-result", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use reader.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "returned_status" };
    Build::select_provider::<|reader|::Reader, |reader|::LocalReader>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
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
    let (status, report) = audit_reader(&project, source);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");
    assert!(report.contains("public declarations: data 2"), "{report}");

    let (status, report) = audit_reader(
        &project,
        &source.replace("public data Status", "data Status"),
    );
    assert_eq!(status, Some(1), "{report}");
    assert!(
        report.contains("exposes private declaration `Status` in its interface")
            && report.contains("LocalReader::status"),
        "{report}"
    );
}

#[test]
fn review_retains_checked_domain_casts_at_their_declared_exposure() {
    let project = TemporaryDirectory::create("review-domain-cast", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use reader.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "cast_contract" };
    Build::select_provider::<|reader|::Reader, |reader|::LocalReader>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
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
    let (status, report) = audit_reader(&project, source);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");

    let (status, report) = audit_reader(&project, &source.replace("-Handle", "-Other"));
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("does not carry `Other`"), "{report}");

    let private_domain = source.replace("public domain u64::Handle", "domain u64::Handle");
    let (status, report) = audit_reader(&project, &private_domain);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("private domain"), "{report}");

    let private_schema = private_domain
        .replace("public boundary trait Reader", "boundary trait Reader")
        .replace("public LocalReader satisfies", "LocalReader satisfies");
    let (status, report) = audit_reader(&project, &private_schema);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");
}

#[test]
fn review_retains_core_policy_and_nominal_domain_parameters_together() {
    let project = TemporaryDirectory::create("review-parameter-policy", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use reader.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "policy_boundary" };
    Build::select_provider::<|reader|::Reader, |reader|::LocalReader>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
    let source = r#"use {omega}/language/core/numeric/numeric_policy.omg;
public domain u64::Km;
public boundary trait Reader {
    machine take(first: u64 in |numeric_policy|::Wrapping, second: u64 in Km & |numeric_policy|::Saturating, third: u64 in |numeric_policy|::Trapping) -> u64
    reaches none;
}
public LocalReader satisfies Reader {
    machine take(first: u64 in |numeric_policy|::Wrapping, second: u64 in Km & |numeric_policy|::Saturating, third: u64 in |numeric_policy|::Trapping) -> u64 { 17 }
}"#;
    let (status, report) = audit_reader(&project, source);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");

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
    let (status, report) = audit_reader(&project, shadow);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("domains 2"), "{report}");
}

#[test]
fn review_checks_boundary_predicates_at_each_const_application() {
    let project = TemporaryDirectory::create("review-const-predicates", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "const_boundary" }; }"#,
    )
    .unwrap();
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
    let (status, report) = audit_reader(&project, source);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");

    let (status, report) = audit_reader(&project, &source.replace("(bytes, 3)", "(bytes, 5)"));
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("cannot prove requires clause"), "{report}");
}

#[test]
fn review_checks_predicates_of_a_lifetime_bound_requirement() {
    let project = TemporaryDirectory::create("review-lifetime-predicates", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "borrowed_boundary" }; }"#,
    )
    .unwrap();
    let source = r#"data Name<'scope> { bytes: @'scope [u8; 4]; }
boundary trait Reader {
    machine open<'scope>(name: @Name<'scope>, mode: u32) -> i32
    requires mode == 2 reaches none;
}
public machine read(bytes: @[u8; 4]) -> i32 reaches Reader {
    let name: Name = Name { bytes: bytes };
    Reader::open(@name, 2)
}"#;
    let (status, report) = audit_reader(&project, source);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");

    let (status, report) = audit_reader(&project, &source.replace("(@name, 2)", "(@name, 4)"));
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("cannot prove requires clause"), "{report}");
}

#[test]
fn review_names_the_hidden_type_and_its_public_owner() {
    let project = TemporaryDirectory::create("review-private-type-owner", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "signature_edges" }; }"#,
    )
    .unwrap();

    for published in [
        "public data Published { inner: Hidden; }",
        "public data Published = Hidden;",
    ] {
        let source = format!("data Hidden {{ value: u64; }}\n{published}");
        let (status, report) = audit_reader(&project, &source);
        assert_eq!(status, Some(1), "{report}");
        assert!(
            report.contains("Hidden` in the public type of `"),
            "{report}"
        );
        assert!(report.contains("Published`"), "{report}");
        let (status, report) = audit_reader(&project, &format!("public {source}"));
        assert_eq!(status, Some(0), "{report}");
        assert!(report.contains("fresh-analysis complete"), "{report}");
    }
}

#[test]
fn review_retains_a_domain_on_a_nested_borrowed_field() {
    let project = TemporaryDirectory::create("review-nested-field-domain", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "nested_fields" }; }"#,
    )
    .unwrap();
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
    let (status, report) = audit_reader(&project, source);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");

    // A public requirement cannot publish the package's private field contract.
    let leaked = source.replace("boundary trait Reader", "public boundary trait Reader");
    let (status, report) = audit_reader(&project, &leaked);
    assert_eq!(status, Some(1), "{report}");
    assert!(
        report.contains("Reader::open") || report.contains("non-public declaration"),
        "{report}"
    );
}

#[test]
fn review_numbers_elided_input_lifetimes_and_reuses_the_returned_input() {
    let project = TemporaryDirectory::create("review-elided-callable-signatures", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "elided_inputs" }; }"#,
    )
    .unwrap();
    let source = r#"public machine first_lane(first: @[u8; 4], second: @[u8; 4]) -> u8 { first[0] }
public machine reborrow(value: @u32) -> @u32 { value }"#;
    let (status, report) = audit_reader_with_options(&project, source, &["--details"]);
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
    let project = TemporaryDirectory::create("review-borrowed-result-payload", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "review_paths" }; }"#,
    )
    .unwrap();
    let source = r#"public data Rejection<'reason> { reason: @'reason [u8]; }
public data PlanResult<'reason> { case Accepted(code: u32); case Rejected(reason: Rejection<'reason>); }
public trait CallingPolicy { machine plan(signature: u32) -> PlanResult; }"#;
    let (status, report) = audit_reader_with_options(&project, source, &["--details"]);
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
    let project = TemporaryDirectory::create("review-invariant-field", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "review_scope" }; }"#,
    )
    .unwrap();
    let source = "public data OtherCounters { used: u64; }
public data ReviewedCounters requires used <= 64, self.used <= 64 { used: u64; }";
    let (status, report) = audit_reader_with_options(&project, source, &["--details"]);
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
    let project = TemporaryDirectory::create("review-public-generic", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "review_scope" }; }"#,
    )
    .unwrap();
    let source = r#"boundary trait Reader { machine read() -> u32 reaches Reader; }
boundary trait Idle { machine idle() reaches none; }
public machine uncalled<const Count: u64>(bytes: @[u8; Count]) -> u32
reaches Reader + Idle { Reader::read() }
public machine used<const Count: u64>(bytes: @[u8; Count]) -> u32 { 0u32 }
public machine use_two(a: @[u8; 2], b: @[u8; 4]) -> bool8 { used(a) == used(b) }"#;
    let (status, report) = audit_reader_with_options(&project, source, &["--details"]);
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
    let project = TemporaryDirectory::create("rootless-uefi-selected-review", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "rootless_selected" };
    Build::select_provider::<|app|::Answer, |app|::SelectedAnswer>(builder, uefi_x86_64);
}"#,
    )
    .unwrap();
    let with_caller = r#"public boundary trait Answer { machine read() -> u32 reaches none; }
SelectedAnswer satisfies Answer { machine read() -> u32 { 7u32 } }
public machine answer() -> u32 invokes Answer { Answer::read() }
public machine calculate(value: f64) -> f64 { value + 1.0 }"#;
    fs::write(project.path().join("main.omg"), with_caller).unwrap();

    let output = project::omega(
        project.path(),
        &[
            "packages",
            "audit",
            "--offline",
            "--target",
            "uefi_x86_64",
            "--details",
        ],
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "{report}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(report.contains("fresh-analysis complete"), "{report}");
    assert!(
        report.contains("public declarations: data 0 traits 1 conformances 0"),
        "{report}"
    );
    assert!(
        report.contains(r#"provider-type "rootless_selected"::"main.omg::SelectedAnswer""#),
        "{report}"
    );
    assert!(
        report.contains(r#"schema "rootless_selected"::"main.omg::Answer""#),
        "{report}"
    );
    assert!(
        report.contains(
            r#"binding "rootless_selected"::"main.omg::Answer::read" -> "rootless_selected"::"main.omg::SelectedAnswer::read" CheckedAdapter"#
        ),
        "{report}"
    );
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
    let linux = project::omega(
        project.path(),
        &["packages", "audit", "--offline", "--target", "linux_x86_64"],
    );
    let linux_report = String::from_utf8(linux.stdout).unwrap();
    assert_eq!(
        linux.status.code(),
        Some(0),
        "{linux_report}{}",
        String::from_utf8_lossy(&linux.stderr)
    );
    assert!(
        linux_report.contains("providers 0 families 0"),
        "{linux_report}"
    );
    assert!(!linux_report.contains("SelectedAnswer"), "{linux_report}");
}

#[test]
fn reviewed_service_rows_preserve_authored_provider_reach_and_checked_effects() {
    let repo_root = super::support::repository_root();
    let probes = repo_root.join("samples/spec/packages");

    // Review a staged copy: `omega.lock` is host-local and ignored under
    // `samples/`, so a lock left by an earlier build for another target would
    // otherwise make the checked-in sample answer for that host's targets.
    let staged = TemporaryDirectory::create("reviewed-service-rows", false).unwrap();
    let staged_support = staged.path().join("reviewed_service_rows_support");
    fs::create_dir(&staged_support).unwrap();
    for file in ["build.omg", "main.omg", "operations.omg"] {
        fs::copy(
            probes.join("reviewed_service_rows_support").join(file),
            staged_support.join(file),
        )
        .unwrap();
    }

    let support = project::omega(
        &staged_support,
        &[
            "packages",
            "audit",
            "--offline",
            "--target",
            "macos_arm64",
            "--details",
        ],
    );
    let support_report = String::from_utf8(support.stdout).unwrap();
    assert_eq!(
        support.status.code(),
        Some(0),
        "{support_report}{}",
        String::from_utf8_lossy(&support.stderr)
    );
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

    let staged_application = staged.path().join("reviewed_service_rows");
    fs::create_dir(&staged_application).unwrap();
    fs::write(
        staged_application.join("build.omg"),
        r#"use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    mutable reviewed_service_dependency: DependencyDescription = |dependency|::from_source(Source::Path { location: "../reviewed_service_rows_support" });
    |dependency|::with_alias(@mutable reviewed_service_dependency, "reviewed_service");
    _ = |dependency|::add(builder, reviewed_service_dependency);
    builder.product = BuildProduct::InterpretedBuild { entry: "product.omg" };
}
"#,
    )
    .unwrap();
    fs::write(
        staged_application.join("main.omg"),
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
    )
    .unwrap();
    fs::write(
        staged_application.join("product.omg"),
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
    )
    .unwrap();

    let application_output = project::omega(
        &staged_application,
        &[
            "packages",
            "audit",
            "--offline",
            "--target",
            "macos_arm64",
            "--details",
        ],
    );
    let application_report = String::from_utf8(application_output.stdout).unwrap();
    assert_eq!(
        application_output.status.code(),
        Some(0),
        "{application_report}{}",
        String::from_utf8_lossy(&application_output.stderr)
    );
    assert!(
        application_report.contains("fresh-analysis complete"),
        "{application_report}"
    );
    assert!(
        application_report.contains(r#"provider-type "reviewed_service_rows"::"main.omg::Reader""#),
        "{application_report}"
    );
    assert!(
        application_report.contains(
            r#"binding "reviewed_service"::"operations.omg::Operations::read" -> "reviewed_service_rows"::"main.omg::Reader::read" CheckedAdapter"#
        ),
        "{application_report}"
    );
    assert!(
        application_report.contains(
            r#"binding "reviewed_service"::"operations.omg::Operations::identity" -> "reviewed_service_rows"::"main.omg::Reader::identity" CheckedAdapter"#
        ),
        "{application_report}"
    );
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
    let project = TemporaryDirectory::create("review-provider-reach-ceiling", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use reader.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "provider_reach_ceiling" };
    Build::select_provider::<|reader|::Operations, |reader|::Reader>(builder, linux_x86_64);
}"#,
    )
    .unwrap();
    let valid = r#"public boundary trait ReadCapability {}
public boundary trait Operations {
    machine read(value: i32) -> i32 reaches ReadCapability;
    machine identity(value: i32) -> i32 reaches none;
}
Reader satisfies Operations {
    machine read(value: i32) -> i32 reaches ReadCapability { value }
    machine identity(value: i32) -> i32 { value }
}"#;
    let (status, report) = audit_reader(&project, valid);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");

    let exceeding = valid.replace(
        "machine identity(value: i32) -> i32 { value }",
        "machine identity(value: i32) -> i32 reaches ReadCapability { value }",
    );
    let (status, report) = audit_reader(&project, &exceeding);
    assert_eq!(status, Some(1), "{report}");
}

fn audit_reader(project: &TemporaryDirectory, source: &str) -> (Option<i32>, String) {
    audit_reader_with_options(project, source, &[])
}

fn audit_reader_with_options(
    project: &TemporaryDirectory,
    source: &str,
    options: &[&str],
) -> (Option<i32>, String) {
    fs::write(project.path().join("reader.omg"), source).unwrap();
    let arguments = ["packages", "audit", "--offline", "--target", "linux_x86_64"];
    let output = project::omega(project.path(), &[&arguments[..], options].concat());
    (
        output.status.code(),
        String::from_utf8(output.stdout).unwrap(),
    )
}

#[test]
fn only_a_library_can_defer_a_selected_providers_input_to_its_consumer() {
    let project = TemporaryDirectory::create("symbolic-provider-input", false).unwrap();
    fs::write(
        project.path().join("reading.omg"),
        "public boundary trait Reading { machine read() -> u64 reaches none; }
public boundary trait Input { machine get() -> u64 reaches none; }
public Adapter satisfies Reading { machine read() -> u64 { Input::get() } }
public machine main() { _ = Reading::read(); }",
    )
    .unwrap();
    for (product, entry) in [
        ("Package", ""),
        (
            "Application",
            "Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);",
        ),
    ] {
        fs::write(
            project.path().join("build.omg"),
            format!(
                r#"use reading.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::{product} {{ name: "reading" }};
    Build::select_provider::<|app|::Reading, |app|::Adapter>(builder, linux_x86_64);
    {entry}
}}"#
            ),
        )
        .unwrap();
        let output = project::omega(
            project.path(),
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
        if entry.is_empty() {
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
    {
        let project = TemporaryDirectory::create("review-some-reader", false).unwrap();
        fs::write(
            project.path().join("main.omg"),
            include_str!("../../fixtures/callables/run/some_reader/main.omg"),
        )
        .unwrap();
        fs::write(
            project.path().join("build.omg"),
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "saved_readers" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#,
        )
        .unwrap();
        let output = project::omega(
            project.path(),
            &["packages", "audit", "--offline", "--target", "linux_x86_64"],
        );
        let report = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(0),
            "{report}{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!report.contains("fresh-analysis unavailable"), "{report}");
    }

    // 2. Public native-exported product machine is retained and passes package review.
    {
        let project = TemporaryDirectory::create("review-native-export-machine", false).unwrap();
        fs::write(
            project.path().join("main.omg"),
            r#"public machine exported_add(value: u64) -> u64 { value +% 1u64 }"#,
        )
        .unwrap();
        fs::write(
            project.path().join("build.omg"),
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
        )
        .unwrap();
        let output = project::omega(
            project.path(),
            &["packages", "audit", "--offline", "--target", "linux_x86_64"],
        );
        let report = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(0),
            "{report}{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            !report.contains("fresh-analysis unavailable")
                && report.contains("main.omg::exported_add"),
            "{report}"
        );
    }

    // 3. Domain membership contracts over `CLayout<T>` (`LayoutStorage`) carriers pass review.
    {
        let project = TemporaryDirectory::create("review-clayout-domain", false).unwrap();
        fs::write(
            project.path().join("main.omg"),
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
        )
        .unwrap();
        fs::write(
            project.path().join("build.omg"),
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
        )
        .unwrap();
        let output = project::omega(
            project.path(),
            &["packages", "audit", "--offline", "--target", "linux_x86_64"],
        );
        let report = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(3),
            "{report}{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            !report.contains("fresh-analysis unavailable")
                && report.contains("ProtocolFields::Initialized")
                && report.contains("used in predicate of"),
            "{report}"
        );
    }
}
