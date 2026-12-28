// End-to-end checks for multi-stage Build handoffs, successor admission, reflection identity, and per-stage dependency and unsafe ceilings.

use super::project;

use std::process::ExitStatus;

fn invoke(files: &[(&str, &str)], arguments: &[&str]) -> (ExitStatus, String) {
    let scratch = project::stage("staged-build-entries", files);
    let mut command = arguments.to_vec();
    for (name, _) in files {
        if !arguments.contains(&"--build-input") {
            command.extend(["--build-input", *name]);
        }
    }
    command.push("build.omg");
    let output = project::observe(scratch.path(), &command);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status, report)
}

fn build(body: &str) -> String {
    format!("machine build(builder: @mutable BuildPlan) {{ {body} }}")
}

#[test]
fn successor_imports_use_the_incoming_alias_even_when_the_product_reuses_it() {
    let prepare = r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "tools" });
    |dependency|::with_alias(@mutable request, "kit");
    _ = Build::dependency(plan, request);
}"#;
    let configure = r#"use {omega}/build/dependency.omg;
use {kit}/value.omg as settings;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: |settings|::name() };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "values" });
    |dependency|::with_alias(@mutable request, "kit");
    _ = Build::dependency(plan, request);
}"#;
    let tools = build(r#"builder.product = BuildProduct::Package { name: "toolbox" };"#);
    let values = build(r#"builder.product = BuildProduct::Package { name: "numbers" };"#);
    let scratch = project::stage(
        "successor-import",
        &[
            ("build.omg", prepare),
            ("configure.omg", configure),
            ("tools/build.omg", &tools),
            (
                "tools/value.omg",
                r#"public machine name() -> @[u8] { "example" }"#,
            ),
            ("values/build.omg", &values),
            ("values/value.omg", "public machine value() -> u64 { 23 }"),
            (
                "main.omg",
                "use {kit}/value.omg as data_source; public machine read() -> u64 { |data_source|::value() }",
            ),
        ],
    );
    let check = || project::status(&project::omega(scratch.path(), &["--check", "build.omg"]));
    let (command_succeeded, report) = check();
    assert!(command_succeeded, "{report}");
    project::write(
        scratch.path(),
        &[("build.omg", &prepare.replace("\"kit\"", "\"other\""))],
    );
    let (command_succeeded, report) = check();
    assert!(
        !command_succeeded
            && report.contains("Build import `{kit}/value.omg as settings` has no supplied source"),
        "{report}"
    );
}

#[test]
fn a_returned_build_requires_the_filename_even_when_the_namespace_exists() {
    let prepare = r#"machine build(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "stage.omg" };
    }"#;
    let helper_source = "public machine enabled() -> bool8 { true }";
    let stage = r#"use helpers/board.omg;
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
    let check = |source| {
        invoke(
            &[
                ("build.omg", prepare),
                ("stage.omg", source),
                ("helpers/board.omg", helper_source),
            ],
            &["--check"],
        )
    };
    let (status, report) = check(stage);
    assert!(status.success(), "{report}");
    let obsolete = format!("use helpers;\n{stage}");
    let (status, report) = check(&obsolete);
    assert!(!status.success(), "{report}");
    // `use` names a file, so the parser refuses the bare namespace where
    // the filename's extension is missing.
    assert!(
        report.contains("expected `/ or the .omg filename extension`"),
        "{report}"
    );
    assert!(report.contains("stage.omg:1:12"), "{report}");
}

#[test]
fn a_successor_can_describe_a_supplied_boundary_with_a_calling_policy() {
    let scratch = project::stage(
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
    let (success, report) = project::status(&project::omega(
        &scratch.path().join("consumer"),
        &["build", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(success, "{report}");
}

#[test]
fn nested_native_callbacks_resolve_aliases_in_the_authoring_build() {
    let kit = r#"use {omega}/language/core/process/external_binding.omg as native;
use workers.omg as workers;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "kit" };
    Build::bind_native::<|workers|::Host::register < |workers|::Cleanup::run >>(
        plan, macos_arm64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::MachODylibSymbol {
            install_name: "/usr/lib/libSystem.B.dylib", symbol: "_atexit"
        } });
}"#;
    let scratch = project::stage(
        "nested-native-callback",
        &[
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "consumer" };
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path { location: "kit" }));
}"#,
            ),
            (
                "main.omg",
                r#"use {kit}/value.omg;
public machine read() -> u64 { |value|::number() }"#,
            ),
            ("kit/build.omg", kit),
            (
                "kit/workers.omg",
                r#"public boundary trait Entry { machine run() reaches none; }
public Cleanup satisfies Entry { machine run() {} }
public boundary trait Host { machine register<const Callback: Entry::run>() -> i32 reaches none; }"#,
            ),
            ("kit/value.omg", r#"public machine number() -> u64 { 7 }"#),
        ],
    );
    let check = || {
        project::status(&project::omega(
            scratch.path(),
            &[
                "--check",
                "--offline",
                "--target",
                "macos_arm64",
                "build.omg",
            ],
        ))
    };
    let (accepted, report) = check();
    assert!(accepted, "{report}");

    let missing = kit.replace("::Cleanup::run", "::Missing::run");
    project::write(scratch.path(), &[("kit/build.omg", &missing)]);
    let (accepted, report) = check();
    assert!(
        !accepted && report.contains("missing native callback"),
        "{report}"
    );
}

#[test]
fn nested_dependency_ceilings_require_the_requesters_boundary_declaration() {
    // Only kit describes a service. A valid ceiling can name a boundary
    // with no calls in the final product. A data type cannot grant reach.
    let kit = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "kit" };
    let leaf: DependencyDescription = |dependency|::from_source(Source::Path { location: "../leaf" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|core_wait|::WaitWake>(plan)];
    _ = |dependency|::add(plan, leaf, @allowed[..]);
}"#;
    let scratch = project::stage(
        "nested-service-ceiling",
        &[
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "consumer" };
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path { location: "kit" }));
}"#,
            ),
            (
                "main.omg",
                r#"use {kit}/value.omg;
public machine read() -> u64 { |value|::number() }"#,
            ),
            ("kit/build.omg", kit),
            (
                "kit/value.omg",
                r#"use {leaf}/value.omg as nested;
public machine number() -> u64 { |nested|::number() }"#,
            ),
            (
                "leaf/build.omg",
                r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "leaf" };
}"#,
            ),
            ("leaf/value.omg", "public machine number() -> u64 { 7 }"),
        ],
    );
    let check = || {
        project::status(&project::omega(
            scratch.path(),
            &[
                "--check",
                "--offline",
                "--target",
                "macos_arm64",
                "build.omg",
            ],
        ))
    };
    let (accepted, report) = check();
    assert!(accepted, "{report}");

    let invalid = kit.replace("::WaitWake", "::WaitOutcome");
    project::write(scratch.path(), &[("kit/build.omg", &invalid)]);
    let (accepted, report) = check();
    assert!(!accepted && report.contains("WaitOutcome"), "{report}");

    // A declaration without the application arguments cannot authorize an instance.
    let generic = kit
        .replace(
            "{omega}/language/core/concurrency/wait_wake.omg",
            "value.omg",
        )
        .replace("::WaitWake", "::Reading<17u64>");
    project::write(
        scratch.path(),
        &[
            ("kit/build.omg", &generic),
            (
                "kit/value.omg",
                "public boundary trait Reading<const Tag: u64> {}\npublic machine number() -> u64 { 7 }",
            ),
        ],
    );
    let (accepted, report) = check();
    assert!(
        !accepted && report.contains("exact application identity"),
        "{report}"
    );
}

#[test]
fn nested_dependency_ceilings_check_calls_in_the_leaf_package() {
    // Only the inner edge changes. A root grant cannot authorize the leaf.
    let kit = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "kit" };
    let leaf: DependencyDescription = |dependency|::from_source(Source::Path { location: "../leaf" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process|::StandardOutput>(plan)];
    _ = |dependency|::add(plan, leaf, @allowed[..]);
}"#;
    let scratch = project::stage(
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
            ("kit/build.omg", kit),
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
    let check = || {
        project::status(&project::omega(
            scratch.path(),
            &[
                "--check",
                "--offline",
                "--target",
                "macos_arm64",
                "build.omg",
            ],
        ))
    };
    let (accepted, report) = check();
    assert!(accepted, "{report}");

    let other = kit.replace("::StandardOutput", "::StandardInput");
    project::write(scratch.path(), &[("kit/build.omg", &other)]);
    let (accepted, report) = check();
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
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("no visible declaration") && report.contains("build.omg:4:9"),
        "{report}"
    );
}

#[test]
fn successive_builds_select_the_final_native_and_psi_entry() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let first = build(
        r#"builder.product = BuildProduct::InterpretedBuild { entry: "stages/configure.omg" };"#,
    );
    let middle =
        build(r#"builder.product = BuildProduct::InterpretedBuild { entry: "release.lock.omg" };"#);
    let last = format!(
        r#"machine build(builder: @mutable BuildPlan) {{
            builder.product = BuildProduct::Application {{ name: "staged" }};
            Build::bind(builder, {}::ProgramEntry, launch);
        }}
        machine launch() {{}}
        machine main() crashes? Trap {{ crash Trap; }}"#,
        host.target_name()
    );
    for command in ["run", "build"] {
        let (status, report) = invoke(
            &[
                ("build.omg", &first),
                ("stages/configure.omg", &middle),
                ("release.lock.omg", &last),
            ],
            &[command],
        );
        assert!(status.success(), "{report}");
    }
}

#[test]
fn a_successor_must_be_one_canonical_file_in_the_frozen_source_view() {
    for (name, reason) in [
        (
            "../outside.omg",
            "Build successor entry must be a normalized package-relative `.omg` filename",
        ),
        ("absent.omg", "cannot select source"),
    ] {
        let entry = build(&format!(
            r#"builder.product = BuildProduct::InterpretedBuild {{ entry: "{name}" }};"#
        ));
        let (status, report) = invoke(&[("build.omg", &entry)], &["build"]);
        assert!(!status.success(), "{report}");
        assert!(report.contains(reason), "{report}");
        if name == "absent.omg" {
            assert!(report.contains("absent.omg:"), "{report}");
        }
    }
}

#[test]
fn an_authored_build_must_fill_its_initially_unselected_product() {
    let (status, report) = invoke(&[("build.omg", &build(""))], &["--check"]);
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("Build returned no project role"),
        "{report}"
    );
}

#[test]
fn the_returned_product_is_the_last_value_in_the_plan() {
    let first = build(
        r#"builder.product = BuildProduct::InterpretedBuild { entry: "not_selected.omg" };
        builder.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };"#,
    );
    let last = r#"machine build(plan: @mutable BuildPlan) {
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
        &[("build.omg", &first), ("configure.omg", last)],
        &["--check"],
    );
    assert!(status.success(), "{report}");
}

#[test]
fn the_plan_cannot_return_a_name_borrowed_from_its_own_stack_frame() {
    let entry = build(
        r#"let name: [u8; 3] = [107u8, 105u8, 116u8];
        builder.product = BuildProduct::Package { name: @name[..] };"#,
    );
    let (status, report) = invoke(&[("build.omg", &entry)], &["--check"]);
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("local storage cannot establish that promise"),
        "{report}"
    );
}

#[test]
fn a_queried_declaration_keeps_its_product_identity() {
    let first = r#"use main.omg as model;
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
    let library = build(r#"builder.product = BuildProduct::Package { name: "descriptions" };"#);
    let definitions = "public data Table { invoke: u64; } public data Status { #3 case Idle; #7 case Ready(#5 value: u64); } data Hidden { case Locked; }";
    for (selected, name, refusal) in [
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
        let caller = first
            .replace(
                "case_of(api::Status::Ready)",
                &format!("case_of({selected})"),
            )
            .replace("final_name", name);
        let (status, report) = invoke(
            &[
                ("build.omg", &caller),
                (
                    "main.omg",
                    "use {api}/main.omg as table; public data LocalState { #2 case Idle; #19 case Ready(value: |table|::Table); }",
                ),
                ("library/build.omg", &library),
                ("library/main.omg", definitions),
            ],
            &["--check"],
        );
        assert_eq!(status.success(), refusal.is_none(), "{selected}: {report}");
        if let Some(refusal) = refusal {
            assert!(report.contains(refusal), "{selected}: {report}");
        }
    }
}

#[test]
fn a_product_member_description_keeps_the_closed_data_application() {
    let source = r#"use {omega}/build/dependency.omg;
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
    let dependency = build(r#"builder.product = BuildProduct::Package { name: "library" };"#);
    for (argument, refusal) in [
        ("|outcomes|::PublicArgument", None),
        ("|outcomes|::PrivateArgument", Some("visible")),
        ("u64, u8", Some("needs 1")),
    ] {
        let source = source.replace("|outcomes|::PublicArgument", argument);
        let (status, report) = invoke(
            &[
                ("build.omg", &source),
                ("main.omg", "public data Header { value: u32; }"),
                ("library/build.omg", &dependency),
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
        assert_eq!(status.success(), refusal.is_none(), "{argument}: {report}");
        if let Some(refusal) = refusal {
            assert!(report.contains(refusal), "{argument}: {report}");
        }
    }
}

#[test]
fn product_member_selectors_preserve_the_declaring_helpers_lifetime() {
    let source = r#"use {omega}/build/dependency.omg;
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
    let dependency = build(r#"builder.product = BuildProduct::Package { name: "library" };"#);
    let (status, report) = invoke(
        &[
            ("build.omg", source),
            ("main.omg", "public data Header { value: u32; }"),
            ("library/build.omg", &dependency),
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
    let workspace = r#"use {omega}/build/workspace.omg;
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
    let tools = build(r#"builder.product = BuildProduct::Package { name: "tools" };"#);
    let (status, report) = invoke(
        &[
            ("build.omg", workspace),
            ("tools/build.omg", &tools),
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

    let (status, report) = invoke(&[("build.omg", workspace)], &["build"]);
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("a workspace declaration does not name a Product source owner"),
        "{report}"
    );

    let duplicate = workspace.replace(
        "plan.product = BuildProduct::Workspace { members: second };",
        r#"let repeated: WorkspaceMembers = |workspace|::with_member(plan, second, "tools");
            plan.product = BuildProduct::Workspace { members: repeated };"#,
    );
    assert_ne!(duplicate, workspace);
    let (status, report) = invoke(&[("build.omg", &duplicate)], &["--check"]);
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("repeated workspace member `tools`"),
        "{report}"
    );
}

#[test]
fn the_successor_must_be_admitted_before_its_first_instruction() {
    let first =
        build(r#"builder.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };"#);
    let invalid = r#"machine build(builder: @mutable BuildPlan)
        requires 1u64 == 2u64 {
            builder.product = BuildProduct::InterpretedBuild { entry: "../outside.omg" };
        }"#;
    let (status, report) = invoke(
        &[("build.omg", &first), ("configure.omg", invalid)],
        &["build"],
    );
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("the build entry's `requires` does not hold for this build evaluator"),
        "{report}"
    );
    assert!(
        !report.contains("requires a canonical package-relative .omg filename"),
        "{report}"
    );
}

#[test]
fn the_selected_build_must_accept_the_original_builder() {
    let first =
        build(r#"builder.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };"#);
    for (invalid, reason) in [
        ("machine main() {}", "declares no free build machine"),
        (
            "machine build() {} machine main() {}",
            "one original BuildPlan parameter",
        ),
    ] {
        let (status, report) = invoke(
            &[("build.omg", &first), ("configure.omg", invalid)],
            &["build"],
        );
        assert!(!status.success(), "{report}");
        assert!(report.contains(reason), "{report}");
    }
}

#[test]
fn dependency_imports_respect_the_build_files_the_child_entered() {
    let consumer = r#"use main.omg as app;
use {omega}/build/dependency.omg;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "consumer" };
            let kit: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "kit" }));
            Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
        }"#;
    let first =
        build(r#"builder.product = BuildProduct::InterpretedBuild { entry: "prepare.omg" };"#);
    let prepare =
        build(r#"builder.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };"#);
    let configure = build(r#"builder.product = BuildProduct::Package { name: "kit" };"#);
    let marker = "public machine marker() -> i32 { 3 }";
    let prepare = format!("{prepare}\n{marker}");
    let configure = format!("{configure}\n{marker}");
    for (path, permitted) in [
        ("library/build.omg", true),
        ("prepare.omg", false),
        ("configure.omg", false),
    ] {
        let source = format!(
            "use {{kit}}/{path} as lib; machine main() {{ let value: i32 = |lib|::marker(); }}"
        );
        let (status, report) = invoke(
            &[
                ("build.omg", consumer),
                ("main.omg", &source),
                ("kit/build.omg", &first),
                ("kit/prepare.omg", &prepare),
                ("kit/configure.omg", &configure),
                ("kit/library/build.omg", marker),
            ],
            &["--check", "--target", "linux_x86_64"],
        );
        assert_eq!(status.success(), permitted, "{path}: {report}");
        if !permitted {
            assert!(
                report.contains("may not load dependency build file") && report.contains(path),
                "{report}"
            );
        }
    }
}

#[test]
fn only_executed_core_unsafe_opt_ins_admit_the_returned_product() {
    let Some(target) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let name = target.target_name();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/memory/unsafe.omg as native;
        boundary trait RawMemoryRead {{}}
        machine build(plan: @mutable BuildPlan) {{
            plan.product = BuildProduct::Application {{ name: "reader" }};
            OPT_IN
            Build::bind(plan, {name}::ProgramEntry, |app|::main);
        }}"#
    );
    let program = r#"use {omega}/language/core/memory/unsafe.omg as native;
        machine main() reaches |native|::RawMemoryRead { inspect(); }
        machine inspect() reaches |native|::RawMemoryRead {}
        machine unused_writer() reaches |native|::RawMemoryWrite {}"#;
    let read = "Build::enable_unsafe::<|native|::RawMemoryRead>(plan);";
    let cases = [
        (read.to_owned(), None),
        (
            format!(
                "let selected: u32 = match false {{ true -> {{ {read} 1u32 }}, false -> 0u32 }};"
            ),
            Some("did not enable Unsafe + RawMemoryRead"),
        ),
        (
            read.replace("RawMemoryRead", "RawMemoryWrite"),
            Some("did not enable Unsafe + RawMemoryRead"),
        ),
        (
            read.replace("RawMemoryRead", "Unsafe"),
            Some("requires a specific Unsafe atom declared by core"),
        ),
        (
            read.replace("|native|::RawMemoryRead", "RawMemoryRead"),
            Some("requires a specific Unsafe atom declared by core"),
        ),
    ];
    for (unsafe_permission, refusal) in cases {
        let source = build.replace("OPT_IN", &unsafe_permission);
        let (status, report) = invoke(
            &[("build.omg", &source), ("main.omg", program)],
            &["--check", "--target", name],
        );
        match refusal {
            Some(reason) => assert!(!status.success() && report.contains(reason), "{report}"),
            None => assert!(status.success(), "{report}"),
        }
    }
}

#[test]
fn board_builds_standalone_and_nested_under_firmware_with_forwarded_layout() {
    let Some(target) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host = target.target_name();
    let scratch = project::stage(
        "board-standalone-and-nested",
        &[
            (
                "layout/build.omg",
                r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "layout" };
}"#,
            ),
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
    Build::bind(plan, {host}::ProgramEntry, |app|::main);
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
    let (command_succeeded, report) = project::status(&project::omega(
        &scratch.path().join("board"),
        &["build", "build.omg"],
    ));
    assert!(command_succeeded, "standalone board build failed: {report}");

    // 2. Nested firmware build: both Psi interpretation and native execution agree.
    let firmware = scratch.path().join("firmware");
    let (command_succeeded, report) =
        project::status(&project::omega(&firmware, &["run", "build.omg"]));
    assert!(
        command_succeeded,
        "nested firmware Psi run failed: {report}"
    );

    let native = project::build_and_run(&firmware, &["build.omg"]);
    assert!(
        native.status.success(),
        "nested firmware native run failed: {}{}",
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr),
    );

    // 3. Scope isolation: firmware cannot import board's internal layout dependency.
    project::write(
        &firmware,
        &[(
            "main.omg",
            r#"use {layout}/api.omg as layout;
machine main() { _ = |layout|::offset(); }"#,
        )],
    );
    let (command_succeeded, report) = project::status(&project::omega(
        &firmware,
        &["--check", "--target", host, "build.omg"],
    ));
    assert!(
        !command_succeeded && report.contains("layout"),
        "firmware must not inherit board's layout alias: {report}"
    );
}

#[test]
fn uefi_staged_build_uses_designated_contract_with_same_named_dependency_and_rejects_missing() {
    use std::path::Path;
    use std::process::{Command, Stdio};

    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let library = repo_root.join("source/library");
    let fake_entry = r#"public data EfiImageHandle { raw: address; }
public data EfiSystemTable { boot_services: u64; console_out: u64; }
public data EfiStatus { code: u64; }
public data UefiRootRegion [linear] { base: address; length: u64; }
public boundary trait UefiPhysicalEntry {
    machine enter(image_handle: EfiImageHandle, system_table: @EfiSystemTable) -> EfiStatus
        reaches none crashes? Trap crashes? Abort;
}"#;
    let scratch = project::stage(
        "uefi-designated-contract",
        &[
            (
                "fake_system/build.omg",
                r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "system" };
}"#,
            ),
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

    let firmware = scratch.path().join("firmware");
    assert!(!firmware.join("omega.lock").exists());

    // 1. Positive: designated contract succeeds alongside a same-named `system` dependency,
    // with no version 4 lock, binding rows, or plugin-approval rows.
    let output_directory = scratch.path().join("uefi-out");
    let build = Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_LIBRARY_ROOT", &library)
        .current_dir(&firmware)
        .args(["build", "--target", "uefi_x86_64", "--build-dir"])
        .arg(&output_directory)
        .arg("build.omg")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "UEFI staged build failed: {}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr),
    );
    let image = std::fs::read(output_directory.join("firmware.exe")).unwrap();
    let pe_header_offset = u32::from_le_bytes(image[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(
        &image[pe_header_offset..pe_header_offset + 6],
        b"PE\0\0\x64\x86"
    );
    let subsystem = u16::from_le_bytes(
        image[pe_header_offset + 24 + 68..pe_header_offset + 24 + 70]
            .try_into()
            .unwrap(),
    );
    assert_eq!(subsystem, 10, "expected IMAGE_SUBSYSTEM_EFI_APPLICATION");

    // 2. Negative: a same-named dependency's UefiPhysicalEntry cannot fill the designated role.
    let spoof = scratch.path().join("spoof");
    project::write(
        &spoof,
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
    let spoof_output = scratch.path().join("spoof-out");
    let spoof_build = Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_LIBRARY_ROOT", &library)
        .current_dir(&spoof)
        .args(["build", "--target", "uefi_x86_64", "--build-dir"])
        .arg(&spoof_output)
        .arg("build.omg")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        !spoof_build.status.success(),
        "same-named UefiPhysicalEntry must not satisfy the designated UEFI contract"
    );

    // 3. Negative: missing designated contract rejects.
    let missing_library = scratch.path().join("missing-library");
    std::fs::create_dir_all(missing_library.join("system")).unwrap();
    let missing_output = scratch.path().join("missing-out");
    let missing_build = Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_LIBRARY_ROOT", &missing_library)
        .current_dir(&firmware)
        .args(["build", "--target", "uefi_x86_64", "--build-dir"])
        .arg(&missing_output)
        .arg("build.omg")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        !missing_build.status.success(),
        "missing designated UEFI contract must reject"
    );
}
