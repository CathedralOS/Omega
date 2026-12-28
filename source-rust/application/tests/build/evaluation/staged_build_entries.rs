// End-to-end checks for multi-stage Build handoffs, successor admission, reflection identity, and per-stage dependency and unsafe ceilings.

use super::project;

use std::path::Path;
use std::process::ExitStatus;

const MACOS_OFFLINE_CHECK_ARGS: &[&str] = &[
    "--check",
    "--offline",
    "--target",
    "macos_arm64",
    "build.omg",
];

fn invoke(files: &[(&str, &str)], arguments: &[&str]) -> (ExitStatus, String) {
    let scratch_directory = project::stage("staged-build-entries", files);
    let mut command_arguments = arguments.to_vec();
    for (relative_path, _) in files {
        if !arguments.contains(&"--build-input") {
            command_arguments.extend(["--build-input", *relative_path]);
        }
    }
    command_arguments.push("build.omg");
    let output = project::observe(scratch_directory.path(), &command_arguments);
    (output.status, project::combined_output(&output))
}

fn build_with_body(body: &str) -> String {
    format!("machine build(builder: @mutable BuildPlan) {{ {body} }}")
}

fn package_build(package_name: &str) -> String {
    build_with_body(&format!(
        r#"builder.product = BuildProduct::Package {{ name: "{package_name}" }};"#
    ))
}

fn interpreted_build(entry_file: &str) -> String {
    build_with_body(&format!(
        r#"builder.product = BuildProduct::InterpretedBuild {{ entry: "{entry_file}" }};"#
    ))
}

fn path_dependency_package_build(package_name: &str, dependency_location: &str) -> String {
    format!(
        r#"use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Package {{ name: "{package_name}" }};
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path {{ location: "{dependency_location}" }}));
}}"#
    )
}

fn check_macos_offline(project_directory: &Path) -> (bool, String) {
    project::status(&project::omega(project_directory, MACOS_OFFLINE_CHECK_ARGS))
}

#[test]
fn successor_imports_use_the_incoming_alias_even_when_the_product_reuses_it() {
    let prepare_build = r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "tools" });
    |dependency|::with_alias(@mutable request, "kit");
    _ = Build::dependency(plan, request);
}"#;
    let configure_build = r#"use {omega}/build/dependency.omg;
use {kit}/value.omg as settings;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: |settings|::name() };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "values" });
    |dependency|::with_alias(@mutable request, "kit");
    _ = Build::dependency(plan, request);
}"#;
    let tools_build = package_build("toolbox");
    let values_build = package_build("numbers");
    let scratch_directory = project::stage(
        "successor-import",
        &[
            ("build.omg", prepare_build),
            ("configure.omg", configure_build),
            ("tools/build.omg", &tools_build),
            (
                "tools/value.omg",
                r#"public machine name() -> @[u8] { "example" }"#,
            ),
            ("values/build.omg", &values_build),
            ("values/value.omg", "public machine value() -> u64 { 23 }"),
            (
                "main.omg",
                "use {kit}/value.omg as data_source; public machine read() -> u64 { |data_source|::value() }",
            ),
        ],
    );
    project::assert_omega_succeeds(scratch_directory.path(), &["--check", "build.omg"]);
    project::write(
        scratch_directory.path(),
        &[("build.omg", &prepare_build.replace("\"kit\"", "\"other\""))],
    );
    project::assert_omega_refused(
        scratch_directory.path(),
        &["--check", "build.omg"],
        &["Build import `{kit}/value.omg as settings` has no supplied source"],
    );
}

#[test]
fn a_returned_build_requires_the_filename_even_when_the_namespace_exists() {
    let prepare_build = interpreted_build("stage.omg");
    let helper_source = "public machine enabled() -> bool8 { true }";
    let stage_source = r#"use helpers/board.omg;
machine build(plan: @mutable BuildPlan) {
    match |board|::enabled() {
        true -> ready(plan),
        false -> missing(plan)
    };
    machine ready(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "board" };
    }
    machine missing(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "unreachable.omg" };
    }
}"#;
    let run_stage_check = |stage_text| {
        invoke(
            &[
                ("build.omg", &prepare_build),
                ("stage.omg", stage_text),
                ("helpers/board.omg", helper_source),
            ],
            &["--check"],
        )
    };
    let (status, report) = run_stage_check(stage_source);
    assert!(status.success(), "{report}");
    let obsolete_import = format!("use helpers;\n{stage_source}");
    let (status, report) = run_stage_check(&obsolete_import);
    assert!(!status.success(), "{report}");
    // `use` names a file, so the parser refuses the bare namespace where
    // the filename's extension is missing.
    assert!(
        report.contains("expected `/ or the .omg filename extension`")
            && report.contains("stage.omg:1:12"),
        "{report}"
    );
}

#[test]
fn a_successor_can_describe_a_supplied_boundary_with_a_calling_policy() {
    let scratch_directory = project::stage(
        "staged-calling-boundary",
        &[
            (
                "device/build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "device" };
    mutable standard: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    |dependency|::with_alias(@mutable standard, "std");
    _ = |dependency|::add(plan, standard);
}"#,
            ),
            (
                "device/api.omg",
                r#"use {std}/calling/calling.omg as abi;
public boundary trait Device: |abi|::Calling<Policy> {
    machine read() -> u64 reaches none;
}
public Policy satisfies |abi|::CallingPolicy {
    machine plan(signature: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {
        |abi|::BoundaryPlanResult::Rejected { reason: |abi|::CallingPolicyRejection {
            reason: "no native provider" as + |abi|::Utf8
        } }
    }
}"#,
            ),
            (
                "consumer/build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    _ = |dependency|::add(plan, |dependency|::from_source(Source::Path { location: "../device" }));
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}"#,
            ),
            (
                "consumer/configure.omg",
                r#"use {omega}/build/dependency.omg;
use {device}/api.omg;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "consumer" };
    let device: DependencyDescription = |dependency|::from_source(Source::Path { location: "../device" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|api|::Device>(plan)];
    _ = |dependency|::add(plan, device, @allowed[..]);
}"#,
            ),
            ("consumer/main.omg", "public machine result() -> u64 { 42 }"),
        ],
    );
    project::assert_omega_succeeds(
        &scratch_directory.path().join("consumer"),
        &["build", "--target", "linux_x86_64", "build.omg"],
    );
}

#[test]
fn nested_native_callbacks_resolve_aliases_in_the_authoring_build() {
    let kit_build = r#"use {omega}/language/core/process/external_binding.omg as native;
use workers.omg as workers;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "kit" };
    Build::bind_native::<|workers|::Host::register < |workers|::Cleanup::run >>(
        plan, macos_arm64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::MachODylibSymbol {
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_atexit"
        } });
}"#;
    let consumer_build = path_dependency_package_build("consumer", "kit");
    let scratch_directory = project::stage(
        "nested-native-callback",
        &[
            ("build.omg", &consumer_build),
            (
                "main.omg",
                r#"use {kit}/value.omg;
public machine read() -> u64 { |value|::number() }"#,
            ),
            ("kit/build.omg", kit_build),
            (
                "kit/workers.omg",
                r#"public boundary trait Entry { machine run() reaches none; }
public Cleanup satisfies Entry { machine run() {} }
public boundary trait Host { machine register<const Callback: Entry::run>() -> i32 reaches none; }"#,
            ),
            ("kit/value.omg", r#"public machine number() -> u64 { 7 }"#),
        ],
    );
    let (accepted, report) = check_macos_offline(scratch_directory.path());
    assert!(accepted, "{report}");

    let missing_callback = kit_build.replace("::Cleanup::run", "::Missing::run");
    project::write(
        scratch_directory.path(),
        &[("kit/build.omg", &missing_callback)],
    );
    let (accepted, report) = check_macos_offline(scratch_directory.path());
    assert!(
        !accepted && report.contains("missing native callback"),
        "{report}"
    );
}

#[test]
fn nested_dependency_ceilings_require_the_requesters_boundary_declaration() {
    // Only kit describes a service. A valid ceiling can name a boundary
    // with no calls in the final product. A data type cannot grant reach.
    let kit_build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "kit" };
    let leaf: DependencyDescription = |dependency|::from_source(Source::Path { location: "../leaf" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|core_wait|::WaitWake>(plan)];
    _ = |dependency|::add(plan, leaf, @allowed[..]);
}"#;
    let consumer_build = path_dependency_package_build("consumer", "kit");
    let leaf_build = package_build("leaf");
    let scratch_directory = project::stage(
        "nested-service-ceiling",
        &[
            ("build.omg", &consumer_build),
            (
                "main.omg",
                r#"use {kit}/value.omg;
public machine read() -> u64 { |value|::number() }"#,
            ),
            ("kit/build.omg", kit_build),
            (
                "kit/value.omg",
                r#"use {leaf}/value.omg as nested;
public machine number() -> u64 { |nested|::number() }"#,
            ),
            ("leaf/build.omg", &leaf_build),
            ("leaf/value.omg", "public machine number() -> u64 { 7 }"),
        ],
    );
    let (accepted, report) = check_macos_offline(scratch_directory.path());
    assert!(accepted, "{report}");

    let invalid_service = kit_build.replace("::WaitWake", "::WaitOutcome");
    project::write(
        scratch_directory.path(),
        &[("kit/build.omg", &invalid_service)],
    );
    let (accepted, report) = check_macos_offline(scratch_directory.path());
    assert!(!accepted && report.contains("WaitOutcome"), "{report}");

    // A declaration without the application arguments cannot authorize an instance.
    let generic_service = kit_build
        .replace(
            "{omega}/language/core/concurrency/wait_wake.omg",
            "value.omg",
        )
        .replace("::WaitWake", "::Reading<17u64>");
    project::write(
        scratch_directory.path(),
        &[
            ("kit/build.omg", &generic_service),
            (
                "kit/value.omg",
                "public boundary trait Reading<const Tag: u64> {}\npublic machine number() -> u64 { 7 }",
            ),
        ],
    );
    let (accepted, report) = check_macos_offline(scratch_directory.path());
    assert!(
        !accepted && report.contains("exact application identity"),
        "{report}"
    );
}

#[test]
fn nested_dependency_ceilings_check_calls_in_the_leaf_package() {
    // Only the inner edge changes. A root grant cannot authorize the leaf.
    let kit_build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "kit" };
    let leaf: DependencyDescription = |dependency|::from_source(Source::Path { location: "../leaf" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process|::StandardOutput>(plan)];
    _ = |dependency|::add(plan, leaf, @allowed[..]);
}"#;
    let scratch_directory = project::stage(
        "nested-output-ceiling",
        &[
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;
use main.omg as application;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "consumer" };
    let kit: DependencyDescription = |dependency|::from_source(Source::Path { location: "kit" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process|::StandardOutput>(plan)];
    _ = |dependency|::add(plan, kit, @allowed[..]);
    Build::bind(plan, macos_arm64::ProgramEntry, |application|::main);
}"#,
            ),
            (
                "main.omg",
                r#"use {kit}/value.omg;
public machine main() crashes? Trap {
    match |value|::current() > 0i32 { true -> done(), _ -> fail() };
    machine done() {}
    machine fail() crashes Trap { crash Trap; }
}"#,
            ),
            ("kit/build.omg", kit_build),
            (
                "kit/value.omg",
                r#"use {leaf}/value.omg as nested;
public machine current() -> i32 { |nested|::current() }"#,
            ),
            (
                "leaf/build.omg",
                r#"use {omega}/language/core/process/external_binding.omg as native;
use value.omg as output;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "leaf" };
    Build::bind_native::<|output|::Output::emit>(plan, macos_arm64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::MachODylibSymbol {
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_putchar"
        } });
}"#,
            ),
            (
                "leaf/value.omg",
                r#"use {omega}/language/core/authority/process_authority.omg as process;
public boundary trait Output {
    machine emit(value: i32) -> i32 reaches |process|::StandardOutput;
}
public machine current() -> i32 { Output::emit(65i32) }"#,
            ),
        ],
    );
    let (accepted, report) = check_macos_offline(scratch_directory.path());
    assert!(accepted, "{report}");

    let mismatched_grant = kit_build.replace("::StandardOutput", "::StandardInput");
    project::write(
        scratch_directory.path(),
        &[("kit/build.omg", &mismatched_grant)],
    );
    let (accepted, report) = check_macos_offline(scratch_directory.path());
    assert!(
        !accepted
            && report.contains("dependency `leaf` exceeds its reach ceiling")
            && report.contains("kit -> leaf")
            && report.contains("Output::emit"),
        "{report}"
    );
}

#[test]
fn a_build_cannot_register_a_library_for_its_own_activation() {
    let source = r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let description: DependencyDescription = |dependency|::from_source(Source::Path { location: "unsupplied" });
    _ = Build::build_dependency(plan, description);
    plan.product = BuildProduct::Package { name: "example" };
}"#;
    let (status, report) = invoke(&[("build.omg", source)], &["build"]);
    assert!(
        !status.success()
            && report.contains("no visible declaration")
            && report.contains("build.omg:4:9"),
        "{report}"
    );
}

#[test]
fn successive_builds_select_the_final_native_and_psi_entry() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let first_stage = interpreted_build("stages/configure.omg");
    let middle_stage = interpreted_build("release.lock.omg");
    let final_stage = format!(
        r#"machine build(builder: @mutable BuildPlan) {{
            builder.product = BuildProduct::Application {{ name: "staged" }};
            Build::bind(builder, {}::ProgramEntry, launch);
        }}
        machine launch() {{}}
        machine main() crashes? Trap {{ crash Trap; }}"#,
        host_profile.target_name()
    );
    for subcommand in ["run", "build"] {
        let (status, report) = invoke(
            &[
                ("build.omg", &first_stage),
                ("stages/configure.omg", &middle_stage),
                ("release.lock.omg", &final_stage),
            ],
            &[subcommand],
        );
        assert!(status.success(), "{report}");
    }
}

#[test]
fn a_successor_must_be_one_canonical_file_in_the_frozen_source_view() {
    for (entry_path, expected_reason) in [
        (
            "../outside.omg",
            "Build successor entry must be a normalized package-relative `.omg` filename",
        ),
        ("absent.omg", "cannot select source"),
    ] {
        let entry_build = interpreted_build(entry_path);
        let (status, report) = invoke(&[("build.omg", &entry_build)], &["build"]);
        assert!(
            !status.success() && report.contains(expected_reason),
            "{report}"
        );
        if entry_path == "absent.omg" {
            assert!(report.contains("absent.omg:"), "{report}");
        }
    }
}

#[test]
fn an_authored_build_must_fill_its_initially_unselected_product() {
    let (status, report) = invoke(&[("build.omg", &build_with_body(""))], &["--check"]);
    assert!(
        !status.success() && report.contains("Build returned no project role"),
        "{report}"
    );
}

#[test]
fn the_returned_product_is_the_last_value_in_the_plan() {
    let first_stage = build_with_body(
        r#"builder.product = BuildProduct::InterpretedBuild { entry: "not_selected.omg" };
        builder.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };"#,
    );
    let final_stage = r#"machine build(plan: @mutable BuildPlan) {
    let name: @[u8] = choose_name(true);
    declare(plan, name);
}
machine choose_name(flag: bool8) -> @[u8] {
    transition flag { true -> "final_package", _ -> "invalid-name" }
}
machine declare<'s>(plan: @mutable BuildPlan<'s>, name: @'s [u8]) {
    plan.product = BuildProduct::Package { name: name };
}"#;
    let (status, report) = invoke(
        &[("build.omg", &first_stage), ("configure.omg", final_stage)],
        &["--check"],
    );
    assert!(status.success(), "{report}");
}

#[test]
fn the_plan_cannot_return_a_name_borrowed_from_its_own_stack_frame() {
    let entry_build = build_with_body(
        r#"let name: [u8; 3] = [107u8, 105u8, 116u8];
        builder.product = BuildProduct::Package { name: @name[..] };"#,
    );
    let (status, report) = invoke(&[("build.omg", &entry_build)], &["--check"]);
    assert!(
        !status.success() && report.contains("local storage cannot establish that promise"),
        "{report}"
    );
}

#[test]
fn a_queried_declaration_keeps_its_product_identity() {
    let caller_template = r#"use main.omg as model;
use {omega}/build/dependency.omg;
use {omega}/language/core/types/reflect.omg as reflect;
machine build(plan: @mutable BuildPlan) crashes? Trap {
    plan.product = BuildProduct::Package { name: "first" };
    mutable description: DependencyDescription = |dependency|::from_source(Source::Path { location: "library" });
    |dependency|::with_alias(@mutable description, "api");
    let registration: DependencyRegistration = Build::dependency(plan, description);
    let info: |reflect|::FieldInfo = |reflect|::field(api::Table::invoke);
    let ready: |reflect|::CaseInfo = |reflect|::case_of(api::Status::Ready);
    let value: |reflect|::FieldInfo = |reflect|::field(api::Status::Ready::value);
    let local: |reflect|::CaseInfo = |reflect|::case_of(|model|::LocalState::Ready);
    transition info.name == "invoke" && ready.name == "Ready" && ready.has_stable_number
        && ready.stable_number == 7 && ready.declaration_position == 1
        && ready.owner_application == value.owner_application && ready.member_identity == value.case_identity
        && local.name == "Ready" && local.has_stable_number && local.stable_number == 19
        && local.owner_identity != ready.owner_identity {
        true -> finish(plan),
        false -> refuse()
    }
    machine finish(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "final_name" };
    }
    machine refuse() crashes? Trap { crash Trap; }
}"#;
    let library_build = package_build("descriptions");
    let library_definitions = "public data Table { invoke: u64; } public data Status { #3 case Idle; #7 case Ready(#5 value: u64); } data Hidden { case Locked; }";
    for (selected_case, final_name, expected_refusal) in [
        ("api::Status::Ready", "first", None),
        (
            "api::Status::Ready",
            "other",
            Some(
                "returned Build product differs from the product that issued a declaration description",
            ),
        ),
        ("api::Table::invoke", "first", Some("names no case")),
        (
            "api::Hidden::Locked",
            "first",
            Some("is not a case visible"),
        ),
    ] {
        let caller_build = caller_template
            .replace(
                "case_of(api::Status::Ready)",
                &format!("case_of({selected_case})"),
            )
            .replace("final_name", final_name);
        let (status, report) = invoke(
            &[
                ("build.omg", &caller_build),
                (
                    "main.omg",
                    "use {api}/main.omg as table; public data LocalState { #2 case Idle; #19 case Ready(value: |table|::Table); }",
                ),
                ("library/build.omg", &library_build),
                ("library/main.omg", library_definitions),
            ],
            &["--check"],
        );
        assert_eq!(
            status.success(),
            expected_refusal.is_none(),
            "{selected_case}: {report}"
        );
        if let Some(refusal) = expected_refusal {
            assert!(report.contains(refusal), "{selected_case}: {report}");
        }
    }
}

#[test]
fn a_product_member_description_keeps_the_closed_data_application() {
    let build_template = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/types/reflect.omg as reflect;
use {api}/main.omg as outcomes;
use {api}/types.omg as model;
machine build(plan: @mutable BuildPlan) crashes? Trap {
    plan.product = BuildProduct::Package { name: "client" };
    mutable dependency: DependencyDescription = |dependency|::from_source(Source::Path { location: "library" });
    |dependency|::with_alias(@mutable dependency, "api");
    let registration: DependencyRegistration = Build::dependency(plan, dependency);
    let ready: |reflect|::CaseInfo = |reflect|::case_of(|outcomes|::Outcome::<u64>::Ready);
    let payload: |reflect|::FieldInfo = |reflect|::field(|outcomes|::Outcome::<u64>::Ready::value);
    let external: |reflect|::FieldInfo = |reflect|::field(|outcomes|::Outcome::<|model|::FileArgument>::Ready::value);
    let same: |reflect|::CaseInfo = ready_case::<u64>();
    let different: |reflect|::CaseInfo = ready_case::<u8>();
    let nested: |reflect|::CaseInfo = |reflect|::case_of(|outcomes|::Outcome::<|outcomes|::PublicArgument>::Ready);
    transition ready.stable_number == 7 && payload.stable_number == 5
        && ready.owner_identity == nested.owner_identity && ready.owner_application != nested.owner_application
        && ready.owner_application == payload.owner_application && ready.member_identity == payload.case_identity
        && ready.member_identity == external.case_identity && ready.owner_application != external.owner_application
        && payload.member_identity == external.member_identity && payload.qualified_type != external.qualified_type
        && same.owner_application == ready.owner_application && different.owner_application != same.owner_application {
        true -> done(), false -> bad()
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
machine ready_case<Payload>() -> |reflect|::CaseInfo {
    |reflect|::case_of(|outcomes|::Outcome::<Payload>::Ready)
}"#;
    let library_build = package_build("library");
    for (type_argument, expected_refusal) in [
        ("|outcomes|::PublicArgument", None),
        ("|outcomes|::PrivateArgument", Some("visible")),
        ("u64, u8", Some("needs 1")),
    ] {
        let build_source = build_template.replace("|outcomes|::PublicArgument", type_argument);
        let (status, report) = invoke(
            &[
                ("build.omg", &build_source),
                ("main.omg", "public data Header { value: u32; }"),
                ("library/build.omg", &library_build),
                (
                    "library/main.omg",
                    "public data Outcome<T> { #3 case Empty; #7 case Ready(#5 value: T); } public data PublicArgument { byte: u8; } data PrivateArgument { byte: u8; }",
                ),
                (
                    "library/types.omg",
                    "public data FileArgument { count: u32; }",
                ),
            ],
            &["--check"],
        );
        assert_eq!(
            status.success(),
            expected_refusal.is_none(),
            "{type_argument}: {report}"
        );
        if let Some(refusal) = expected_refusal {
            assert!(report.contains(refusal), "{type_argument}: {report}");
        }
    }
}

#[test]
fn product_member_selectors_preserve_the_declaring_helpers_lifetime() {
    let build_source = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/types/reflect.omg as reflect;
use {api}/main.omg as outcomes;
machine build(plan: @mutable BuildPlan) crashes? Trap {
    plan.product = BuildProduct::Package { name: "client" };
    mutable dependency: DependencyDescription = |dependency|::from_source(Source::Path { location: "library" });
    |dependency|::with_alias(@mutable dependency, "api");
    let registration: DependencyRegistration = Build::dependency(plan, dependency);
    let witness: u64 = 7u64;
    let other: u64 = 5u64;
    match selected(@witness, @other) { true -> done(), false -> bad() };
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
machine selected<'source, 'other>(witness: @'source u64, other: @'other u64) -> bool8 {
    let ready: |reflect|::CaseInfo = |reflect|::case_of(|outcomes|::Outcome::<'source>::Ready);
    let payload: |reflect|::FieldInfo = |reflect|::field(|outcomes|::Outcome::<'source>::Ready::value);
    let other_field: |reflect|::FieldInfo = |reflect|::field(|outcomes|::Outcome::<'other>::Ready::value);
    ready.stable_number == 7 && payload.stable_number == 5
        && ready.owner_application == payload.owner_application && ready.member_identity == payload.case_identity
        && payload.member_identity == other_field.member_identity && payload.owner_application != other_field.owner_application
        && payload.qualified_type != other_field.qualified_type
}"#;
    let library_build = package_build("library");
    let (status, report) = invoke(
        &[
            ("build.omg", build_source),
            ("main.omg", "public data Header { value: u32; }"),
            ("library/build.omg", &library_build),
            (
                "library/main.omg",
                "public data Outcome<'source> { #3 case Empty; #7 case Ready(#5 value: @'source u64); }",
            ),
        ],
        &["--check"],
    );
    assert!(status.success(), "{report}");
}

#[test]
fn only_the_returned_workspace_catalog_selects_members() {
    let workspace_build = r#"use {omega}/build/workspace.omg;
machine build(plan: @mutable BuildPlan) {
    let first: WorkspaceMembers = |workspace|::with_member(plan, WorkspaceMembers {}, "not_a_package");
    plan.product = BuildProduct::Workspace { members: first };
    select_workspace(plan);
}
machine select_workspace(plan: @mutable BuildPlan) {
    let path: [u8; 5] = [116u8, 111u8, 111u8, 108u8, 115u8];
    let second: WorkspaceMembers = |workspace|::with_member(plan, WorkspaceMembers {}, @path[..]);
    plan.product = BuildProduct::Workspace { members: second };
}"#;
    let tools_build = package_build("tools");
    let (status, report) = invoke(
        &[
            ("build.omg", workspace_build),
            ("tools/build.omg", &tools_build),
            ("tools/main.omg", "public machine answer() -> u32 { 42u32 }"),
        ],
        &[
            "--check",
            "--build-input",
            "build.omg",
            "--build-input",
            "tools",
        ],
    );
    assert!(status.success(), "{report}");

    let (status, report) = invoke(&[("build.omg", workspace_build)], &["build"]);
    assert!(
        !status.success()
            && report.contains("a workspace declaration does not name a Product source owner"),
        "{report}"
    );

    let duplicate_member = workspace_build.replace(
        "plan.product = BuildProduct::Workspace { members: second };",
        r#"let repeated: WorkspaceMembers = |workspace|::with_member(plan, second, "tools");
            plan.product = BuildProduct::Workspace { members: repeated };"#,
    );
    assert_ne!(duplicate_member, workspace_build);
    let (status, report) = invoke(&[("build.omg", &duplicate_member)], &["--check"]);
    assert!(
        !status.success() && report.contains("repeated workspace member `tools`"),
        "{report}"
    );
}

#[test]
fn the_successor_must_be_admitted_before_its_first_instruction() {
    let first_stage = interpreted_build("configure.omg");
    let invalid_successor = r#"machine build(builder: @mutable BuildPlan)
        requires 1u64 == 2u64 {
            builder.product = BuildProduct::InterpretedBuild { entry: "../outside.omg" };
        }"#;
    let (status, report) = invoke(
        &[
            ("build.omg", &first_stage),
            ("configure.omg", invalid_successor),
        ],
        &["build"],
    );
    assert!(
        !status.success()
            && report
                .contains("the build entry's `requires` does not hold for this build evaluator")
            && !report.contains("requires a canonical package-relative .omg filename"),
        "{report}"
    );
}

#[test]
fn the_selected_build_must_accept_the_original_builder() {
    let first_stage = interpreted_build("configure.omg");
    for (invalid_successor, expected_reason) in [
        ("machine main() {}", "declares no free build machine"),
        (
            "machine build() {} machine main() {}",
            "one original BuildPlan parameter",
        ),
    ] {
        let (status, report) = invoke(
            &[
                ("build.omg", &first_stage),
                ("configure.omg", invalid_successor),
            ],
            &["build"],
        );
        assert!(
            !status.success() && report.contains(expected_reason),
            "{report}"
        );
    }
}

#[test]
fn dependency_imports_respect_the_build_files_the_child_entered() {
    let consumer_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "consumer" };
            let kit: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "kit" }));
            Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
        }"#;
    let first_stage = interpreted_build("prepare.omg");
    let marker_machine = "public machine marker() -> i32 { 3 }";
    let prepare_stage = format!("{}\n{marker_machine}", interpreted_build("configure.omg"));
    let configure_stage = format!("{}\n{marker_machine}", package_build("kit"));
    for (relative_path, permitted) in [
        ("library/build.omg", true),
        ("prepare.omg", false),
        ("configure.omg", false),
    ] {
        let main_source = format!(
            "use {{kit}}/{relative_path} as lib; machine main() {{ let value: i32 = |lib|::marker(); }}"
        );
        let (status, report) = invoke(
            &[
                ("build.omg", consumer_build),
                ("main.omg", &main_source),
                ("kit/build.omg", &first_stage),
                ("kit/prepare.omg", &prepare_stage),
                ("kit/configure.omg", &configure_stage),
                ("kit/library/build.omg", marker_machine),
            ],
            &["--check", "--target", "linux_x86_64"],
        );
        assert_eq!(status.success(), permitted, "{relative_path}: {report}");
        if !permitted {
            assert!(
                report.contains("may not load dependency build file")
                    && report.contains(relative_path),
                "{report}"
            );
        }
    }
}

#[test]
fn only_executed_core_unsafe_opt_ins_admit_the_returned_product() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target_name = host_profile.target_name();
    let build_template = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/memory/unsafe.omg as native;
        boundary trait RawMemoryRead {{}}
        machine build(plan: @mutable BuildPlan) {{
            plan.product = BuildProduct::Application {{ name: "reader" }};
            OPT_IN
            Build::bind(plan, {target_name}::ProgramEntry, |app|::main);
        }}"#
    );
    let main_source = r#"use {omega}/language/core/memory/unsafe.omg as native;
        machine main() reaches |native|::RawMemoryRead { inspect(); }
        machine inspect() reaches |native|::RawMemoryRead {}
        machine unused_writer() reaches |native|::RawMemoryWrite {}"#;
    let enable_read = "Build::enable_unsafe::<|native|::RawMemoryRead>(plan);";
    let cases = [
        (enable_read.to_owned(), None),
        (
            format!(
                "let selected: u32 = match false {{ true -> {{ {enable_read} 1u32 }}, false -> 0u32 }};"
            ),
            Some("did not enable Unsafe + RawMemoryRead"),
        ),
        (
            enable_read.replace("RawMemoryRead", "RawMemoryWrite"),
            Some("did not enable Unsafe + RawMemoryRead"),
        ),
        (
            enable_read.replace("RawMemoryRead", "Unsafe"),
            Some("requires a specific Unsafe atom declared by core"),
        ),
        (
            enable_read.replace("|native|::RawMemoryRead", "RawMemoryRead"),
            Some("requires a specific Unsafe atom declared by core"),
        ),
    ];
    for (opt_in_statement, expected_refusal) in cases {
        let build_source = build_template.replace("OPT_IN", &opt_in_statement);
        let (status, report) = invoke(
            &[("build.omg", &build_source), ("main.omg", main_source)],
            &["--check", "--target", target_name],
        );
        match expected_refusal {
            Some(reason) => assert!(!status.success() && report.contains(reason), "{report}"),
            None => assert!(status.success(), "{report}"),
        }
    }
}

#[test]
fn board_builds_standalone_and_nested_under_firmware_with_forwarded_layout() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let layout_build = package_build("layout");
    let scratch_directory = project::stage(
        "board-standalone-and-nested",
        &[
            ("layout/build.omg", &layout_build),
            (
                "layout/api.omg",
                r#"public machine configure_product(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "board" };
}
public machine offset() -> u64 ensures result == 19u64 { 19u64 }"#,
            ),
            (
                "board/build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let layout: DependencyDescription = |dependency|::from_source(Source::Path { location: "../layout" });
    let service_free: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(plan, layout, @service_free[..]);
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}"#,
            ),
            (
                "board/configure.omg",
                r#"use {omega}/build/dependency.omg;
use {layout}/api.omg as layout;
machine build(plan: @mutable BuildPlan) {
    |layout|::configure_product(plan);
    let layout_input: PackageBinding = |dependency|::input(plan, "layout");
    _ = |dependency|::add(plan, layout_input);
}"#,
            ),
            (
                "board/board.omg",
                r#"use {layout}/api.omg as layout;
public machine pin_offset() -> u64 { |layout|::offset() + 4u64 }"#,
            ),
            (
                "firmware/build.omg",
                &format!(
                    r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "firmware" }};
    let board: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "../board" }});
    _ = |dependency|::add(plan, board);
    Build::bind(plan, {host_target}::ProgramEntry, |app|::main);
}}"#
                ),
            ),
            (
                "firmware/main.omg",
                r#"use {board}/board.omg as board;
machine main() crashes? Trap {
    match |board|::pin_offset() {
        23u64 -> ok(),
        _ -> fail()
    };
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}"#,
            ),
        ],
    );

    // 1. Standalone board build without firmware knowing about layout.
    project::assert_omega_succeeds(
        &scratch_directory.path().join("board"),
        &["build", "build.omg"],
    );

    // 2. Nested firmware build: both Psi interpretation and native execution agree.
    let firmware_directory = scratch_directory.path().join("firmware");
    project::assert_omega_succeeds(&firmware_directory, &["run", "build.omg"]);

    let native_output = project::build_and_run(&firmware_directory, &["build.omg"]);
    project::assert_output_succeeds(&native_output, "nested firmware native run");

    // 3. Scope isolation: firmware cannot import board's internal layout dependency.
    project::write(
        &firmware_directory,
        &[(
            "main.omg",
            r#"use {layout}/api.omg as layout;
machine main() { _ = |layout|::offset(); }"#,
        )],
    );
    project::assert_omega_refused(
        &firmware_directory,
        &["--check", "--target", host_target, "build.omg"],
        &["layout"],
    );
}

#[test]
fn uefi_staged_build_uses_designated_contract_with_same_named_dependency_and_rejects_missing() {
    let library_root = project::library_root_directory();
    let fake_entry = r#"public data EfiImageHandle { raw: address; }
public data EfiSystemTable { boot_services: u64; console_out: u64; }
public data EfiStatus { code: u64; }
public data UefiRootRegion [linear] { base: address; length: u64; }
public boundary trait UefiPhysicalEntry {
    machine enter(image_handle: EfiImageHandle, system_table: @EfiSystemTable) -> EfiStatus
        reaches none crashes? Trap crashes? Abort;
}"#;
    let fake_system_build = package_build("system");
    let scratch_directory = project::stage(
        "uefi-designated-contract",
        &[
            ("fake_system/build.omg", &fake_system_build),
            (
                "fake_system/entry/platforms/uefi/x86_64/entry.omg",
                fake_entry,
            ),
            (
                "fake_system/helper.omg",
                "public machine marker() -> u64 { 0x8000000000000006u64 }",
            ),
            (
                "firmware/build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {bundled_system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "firmware" };
    builder.subsystem = Subsystem::EfiApplication;
    mutable bundled: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    |dependency|::with_alias(@mutable bundled, "bundled_system");
    _ = |dependency|::add(builder, bundled);
    let same_named: DependencyDescription = |dependency|::from_source(Source::Path { location: "../fake_system" });
    _ = |dependency|::add(builder, same_named);
    Build::select_provider::<|firmware|::UefiPhysicalEntry, |app|::RejectArrival>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);
}"#,
            ),
            (
                "firmware/main.omg",
                r#"use {bundled_system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {bundled_system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;
use {bundled_system}/firmware/platforms/uefi/x86_64/integrity.omg as integrity;
use {system}/helper.omg as other;
RejectArrival satisfies |firmware|::UefiPhysicalEntry {
    machine enter(image_handle: |firmware|::EfiImageHandle, system_table: @|firmware|::EfiSystemTable) -> |firmware|::EfiStatus
    reaches |boot|::UefiBootServices invokes |firmware|::UefiStorageEntry {
        let outcome: |firmware|::EfiStatus = match |integrity|::validate_system_table(system_table, 0x00020000u32)
            && system_table.boot_services != 0u64
            && system_table.console_out != 0u64 {
            true -> |firmware|::EfiStatus { code: |other|::marker() },
            false -> |firmware|::EfiStatus { code: 0x8000000000000002 },
        };
        outcome
    }
}
machine semantic_entry(image: |firmware|::UefiRootRegion, storage: |firmware|::UefiRootRegion)
crashes? Abort { crash Abort; }"#,
            ),
        ],
    );

    let firmware_directory = scratch_directory.path().join("firmware");
    assert!(!firmware_directory.join("omega.lock").exists());

    let run_uefi_build =
        |working_directory: &Path, library_directory: &Path, output_directory: &Path| {
            project::omega_with_env(
                working_directory,
                &[
                    "build",
                    "--target",
                    "uefi_x86_64",
                    "--build-dir",
                    output_directory.to_str().unwrap(),
                    "build.omg",
                ],
                &[("OMEGA_LIBRARY_ROOT", library_directory.to_str().unwrap())],
            )
        };

    // 1. Positive: designated contract succeeds alongside a same-named `system` dependency,
    // with no version 4 lock, binding rows, or plugin-approval rows.
    let output_directory = scratch_directory.path().join("uefi-out");
    let build_output = run_uefi_build(&firmware_directory, &library_root, &output_directory);
    project::assert_output_succeeds(&build_output, "UEFI staged build");
    let image_bytes = std::fs::read(output_directory.join("firmware.exe")).unwrap();
    let pe_header_offset = u32::from_le_bytes(image_bytes[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(
        &image_bytes[pe_header_offset..pe_header_offset + 6],
        b"PE\0\0\x64\x86"
    );
    let subsystem = u16::from_le_bytes(
        image_bytes[pe_header_offset + 24 + 68..pe_header_offset + 24 + 70]
            .try_into()
            .unwrap(),
    );
    assert_eq!(subsystem, 10, "expected IMAGE_SUBSYSTEM_EFI_APPLICATION");

    // 2. Negative: a same-named dependency's UefiPhysicalEntry cannot fill the designated role.
    let spoof_directory = scratch_directory.path().join("spoof");
    project::write(
        &spoof_directory,
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/entry/platforms/uefi/x86_64/entry.omg as fake;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "spoof" };
    builder.subsystem = Subsystem::EfiApplication;
    let fake_system: DependencyDescription = |dependency|::from_source(Source::Path { location: "../fake_system" });
    _ = |dependency|::add(builder, fake_system);
    Build::select_provider::<|fake|::UefiPhysicalEntry, |app|::SpoofArrival>(builder, uefi_x86_64);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::semantic_entry);
}"#,
            ),
            (
                "main.omg",
                r#"use {system}/entry/platforms/uefi/x86_64/entry.omg as fake;
SpoofArrival satisfies |fake|::UefiPhysicalEntry {
    machine enter(image_handle: |fake|::EfiImageHandle, system_table: @|fake|::EfiSystemTable) -> |fake|::EfiStatus {
        |fake|::EfiStatus { code: 0u64 }
    }
}
machine semantic_entry(image: |fake|::UefiRootRegion, storage: |fake|::UefiRootRegion)
crashes? Abort { crash Abort; }"#,
            ),
        ],
    );
    let spoof_output = run_uefi_build(
        &spoof_directory,
        &library_root,
        &scratch_directory.path().join("spoof-out"),
    );
    assert!(
        !spoof_output.status.success(),
        "same-named UefiPhysicalEntry must not satisfy the designated UEFI contract"
    );

    // 3. Negative: missing designated contract rejects.
    let missing_library = scratch_directory.path().join("missing-library");
    std::fs::create_dir_all(missing_library.join("system")).unwrap();
    let missing_output = run_uefi_build(
        &firmware_directory,
        &missing_library,
        &scratch_directory.path().join("missing-out"),
    );
    assert!(
        !missing_output.status.success(),
        "missing designated UEFI contract must reject"
    );
}
