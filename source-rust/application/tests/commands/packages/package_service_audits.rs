// We test package audit classification of exposed core services, unsafe borrow origins,
// native image load versus foreign execution, root-marked critical services, and project isolation.
use super::{
    assert_audit_with_code, assert_omega_with_library_fails, assert_omega_with_library_succeeds,
    package_manifest, project, run_omega_with_library,
};

use std::fs;
use std::path::Path;

#[test]
fn review_classifies_exposed_core_services_by_identity_and_preserves_root_registrations() {
    let scratch_directory = project::stage(
        "overlapping-service-audits",
        &[
            (
                "build.omg",
                r#"use {omega}/language/core/authority/process_authority.omg as process;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "service_audit" };
    Build::audit_service::<|process|::StandardOutput>(builder);
    Build::audit_service::<|process|::StandardOutput>(builder);
    Build::audit_service::<|process|::StandardInput>(builder);
}"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/authority/network_authority.omg as net;
boundary trait PacketWriter: |net|::NetworkSend {}
boundary trait Network {}
public machine send_ceiling() reaches PacketWriter {}
public machine local_ceiling() reaches Network {}
public machine output_ceiling() reaches |process|::StandardOutput {}"#,
            ),
        ],
    );
    let output = run_omega_with_library(
        scratch_directory.path(),
        &["packages", "audit", "--target", "linux_x86_64", "--details"],
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(3),
        "{report}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let summary = report.split_once("  dangerous-authority ").unwrap().1;
    let summary = summary.split_once("  external-supplies ").unwrap().0;
    let mut findings: Vec<_> = summary
        .lines()
        .filter_map(|line| {
            let (class, owned_service) = line.trim().split_once(" toolchain[")?;
            let (_, finding) = owned_service.split_once("]::")?;
            Some((class, finding))
        })
        .collect();
    findings.sort_unstable();
    let service = r#""StandardOutput""#;
    let slack = r#""StandardOutput" declared but absent from checked reach of "service_audit"::"main.omg::output_ceiling""#;
    assert_eq!(
        findings,
        [
            ("ConsumerAudit", service),
            ("ConsumerAudit", slack),
            ("Network", r#""Network""#),
            (
                "Network",
                r#""Network" declared but absent from checked reach of "service_audit"::"main.omg::send_ceiling""#
            ),
            ("Process", service),
            ("Process", slack)
        ],
        "{summary}"
    );
}

#[test]
fn audit_identifies_the_network_operations_exposed_by_each_public_machine() {
    let scratch_directory = project::stage(
        "review-network-operations",
        &[
            ("build.omg", &package_manifest("packet_io")),
            (
                "main.omg",
                r#"use {omega}/language/core/authority/network_authority.omg as network;

public data Sender { id: u64; }
public data Destination { ipv4: u32; port: u16; }

public boundary trait DatagramTransport {
    machine send(sender: @Sender, bytes: @[u8]) reaches |network|::NetworkSend;
    machine send_to(peer: Destination, bytes: @[u8]) reaches |network|::NetworkInitiateContact + |network|::NetworkSend;
}

public machine transmit(sender: @Sender, bytes: @[u8]) {
    DatagramTransport::send(sender, bytes);
}
public machine transmit_to(peer: Destination, bytes: @[u8]) {
    DatagramTransport::send_to(peer, bytes);
}
public machine transfer(sender: Sender) -> Sender { sender }"#,
            ),
        ],
    );
    let report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 3);
    for (machine, expected) in [
        ("transmit", &["Network", "NetworkSend"][..]),
        (
            "transmit_to",
            &["Network", "NetworkInitiateContact", "NetworkSend"][..],
        ),
        ("transfer", &[][..]),
    ] {
        let heading = format!(r#"  callable "packet_io"::"main.omg::{machine}" role Public"#);
        let row = report
            .split_once(&heading)
            .unwrap()
            .1
            .split("\n  callable ")
            .next()
            .unwrap();
        let checked = row
            .lines()
            .find_map(|line| line.trim().strip_prefix("checked-reach "))
            .unwrap();
        let actual: Vec<_> = checked
            .split(", ")
            .filter(|service| *service != "[]")
            .map(|service| {
                assert!(service.starts_with("toolchain["), "{service}");
                service.split_once("]::").unwrap().1.trim_matches('"')
            })
            .collect();
        assert_eq!(actual, expected, "{heading}");
    }
    let critical = report
        .split_once("  dangerous-authority 1 ")
        .unwrap()
        .1
        .split_once("  dangerous-authority-slack ")
        .unwrap()
        .0;
    assert!(
        critical
            .lines()
            .any(|line| line.trim().starts_with("Network toolchain[")
                && line.ends_with(r#"]::"Network""#)),
        "{critical}"
    );
    let owners: Vec<_> = critical
        .lines()
        .filter_map(|line| line.trim().strip_prefix("exposed by "))
        .collect();
    assert!(
        owners.contains(&r#""packet_io"::"main.omg::transmit""#),
        "{critical}"
    );
    assert!(
        owners.contains(&r#""packet_io"::"main.omg::transmit_to""#),
        "{critical}"
    );
    assert!(
        !owners.iter().any(|owner| owner.contains("transfer")),
        "{critical}"
    );
}

#[test]
fn fresh_audit_reports_each_build_and_a_version_four_lock_refuses_the_chain() {
    let scratch_directory = project::stage(
        "audit-staged-package",
        &[
            (
                "build.omg",
                r#"machine build(b: @mutable BuildPlan) { b.product = BuildProduct::InterpretedBuild { entry: "prepare.omg" }; }"#,
            ),
            (
                "prepare.omg",
                r#"machine build(b: @mutable BuildPlan) { b.product = BuildProduct::InterpretedBuild { entry: "configure.omg" }; }"#,
            ),
            ("configure.omg", &package_manifest("meter")),
            ("main.omg", "public machine value() -> u64 { 17u64 }"),
        ],
    );
    let root_directory = scratch_directory.path();
    let run_packages = |subcommand_arguments: &[&str]| {
        let mut arguments = vec!["packages"];
        arguments.extend_from_slice(subcommand_arguments);
        arguments.extend_from_slice(&["--target", "linux_x86_64", "--offline"]);
        let output = run_omega_with_library(root_directory, &arguments);
        (output.status.code(), project::combined_output(&output))
    };
    let (code, report) = run_packages(&["audit"]);
    assert!(matches!(code, Some(0 | 3)), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");
    assert!(
        report.contains("source-changed unknown (no accepted baseline)"),
        "{report}"
    );
    let stages: Vec<_> = report
        .lines()
        .filter(|line| line.starts_with("preparing Build") || line.starts_with("final Build"))
        .collect();
    assert_eq!(stages.len(), 3, "{report}");
    assert_eq!(
        report.matches("preparation concrete-reach ").count(),
        2,
        "{report}"
    );
    assert!(
        stages[0].starts_with("preparing Build \"build.omg\"")
            && stages[0].ends_with("selected \"prepare.omg\""),
        "{report}"
    );
    assert!(
        stages[1].starts_with("preparing Build \"prepare.omg\"")
            && stages[1].ends_with("selected \"configure.omg\""),
        "{report}"
    );
    assert!(
        stages[2].starts_with("final Build \"configure.omg\""),
        "{report}"
    );
    assert!(!root_directory.join("omega.lock").exists());

    let (code, report) = run_packages(&["update", "--dangerously-accept-all"]);
    assert_ne!(code, Some(0), "{report}");
    assert!(
        report.contains("a version 4 package lock cannot"),
        "{report}"
    );
    assert!(!root_directory.join("omega.lock").exists());
}

#[test]
fn fresh_audit_names_native_borrow_origins_and_foreign_boundaries() {
    let scratch_directory = project::stage(
        "review-unsafe-origins",
        &[
            (
                "build.omg",
                r#"use {omega}/language/core/memory/unsafe.omg as trust;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "cell_reader" };
    Build::enable_unsafe::<|trust|::RawMemoryRead>(plan);
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(plan);
}"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/memory/unsafe.omg as trust;
public boundary trait ProcessIdentity {
    machine read() -> i32 reaches |trust|::ForeignCodeExecution;
}
public machine process_id() -> i32 { ProcessIdentity::read() }
machine read(source: address) -> u8 {
    let cell: @u8 = |trust|::borrow_at::<u8>(source);
    $cell
}
public machine consult(source: address) -> u8 { read(source) }
public machine transfer(source: address) -> address { source }
machine dormant(source: address) -> u8 {
    let cell: @mutable u8 = |trust|::borrow_mutable_at::<u8>(source);
    $cell
}
"#,
            ),
        ],
    );
    let report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 3);
    for required in [
        "Build enabled RawMemoryRead",
        "Build enabled ForeignCodeExecution",
        r#"operation |unsafe|::borrow_at in "cell_reader"::"main.omg::read" (Psi operation "#,
        r#"boundary operation "cell_reader"::"main.omg::ProcessIdentity::read""#,
        r#"operation |unsafe|::borrow_mutable_at in "cell_reader"::"main.omg::dormant" (Psi operation "#,
        "requires Unsafe + RawMemoryWrite (Product opt-in absent)",
        "requires Unsafe + RawMemoryRead (Product opt-in enabled)",
        "requires Unsafe + ForeignCodeExecution",
    ] {
        assert!(
            report.contains(required),
            "missing {required:?} in {report}"
        );
    }
    assert!(
        !report
            .lines()
            .any(|line| line.contains("operation") && line.contains("main.omg::transfer")),
        "{report}"
    );
}

#[test]
fn package_audit_keeps_the_unsafe_ceiling_of_each_alias() {
    let scratch_directory = project::stage(
        "unsafe-aliases",
        &[
            (
                "storage/build.omg",
                r#"use {omega}/language/core/memory/unsafe.omg as trust;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "storage" };
    Build::enable_unsafe::<|trust|::RawMemoryRead>(plan);
}"#,
            ),
            (
                "storage/main.omg",
                r#"use {omega}/language/core/memory/unsafe.omg as trust;
machine read_cell(source: address) -> u8 {
    let byte: @u8 = |trust|::borrow_at::<u8>(source);
    $byte
}
public machine read(source: address) -> u8 { read_cell(source) }
public machine forward(source: address) -> address { source }
"#,
            ),
            (
                "main.omg",
                r#"use {readable}/main.omg as allow;
use {offline}/main.omg as passthrough;
public machine read(source: address) -> u8 { |allow|::read(|passthrough|::forward(source)) }
machine main() crashes? Trap {
    let value: u8 = 17u8;
    match read(address_of(@value)) == 17u8 { true -> done(), _ -> bad() };
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
            ),
            (
                "build.omg",
                r#"use {omega}/language/core/memory/unsafe.omg as trust;
use {omega}/build/dependency.omg as dep;
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "consumer" };
    Build::enable_unsafe::<|trust|::RawMemoryRead>(plan);
    mutable b: DependencyDescription = |dep|::from_source(Source::Path { location: "storage" });
    |dep|::with_alias(@mutable b, "offline");
    _ = Build::dependency(plan, b);
    mutable a: DependencyDescription = |dep|::from_source(Source::Path { location: "storage" });
    |dep|::with_alias(@mutable a, "readable");
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|trust|::RawMemoryRead>(plan)];
    _ = |dep|::add(plan, a, @allowed[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
            ),
        ],
    );
    let output = assert_omega_with_library_succeeds(
        scratch_directory.path(),
        &["packages", "audit", "--target", "linux_x86_64", "--offline"],
    );
    let report = String::from_utf8(output.stdout).unwrap();
    let admitted = report
        .lines()
        .find(|line| line.contains(r#"dependency "readable" -> "storage" ["#))
        .unwrap_or_else(|| panic!("{report}"));
    let offline = report
        .lines()
        .find(|line| line.contains(r#"dependency "offline" -> "storage" ["#))
        .unwrap_or_else(|| panic!("{report}"));
    assert_eq!(
        admitted
            .split_once('[')
            .unwrap()
            .1
            .split_once(']')
            .unwrap()
            .0,
        offline
            .split_once('[')
            .unwrap()
            .1
            .split_once(']')
            .unwrap()
            .0,
        "{report}"
    );
    assert!(admitted.ends_with("admits RawMemoryRead"), "{report}");
    assert!(offline.ends_with("admits no Unsafe child"), "{report}");
    assert!(
        report.contains(r#"operation |unsafe|::borrow_at in "storage"::"main.omg::read_cell""#),
        "{report}"
    );
    let admitted_path = report
        .lines()
        .find(|line| line.contains(r#"admitted by dependency "readable""#))
        .unwrap_or_else(|| panic!("{report}"));
    for callable in [
        r#""consumer"::"main.omg::main""#,
        r#""consumer"::"main.omg::read""#,
        r#""storage"::"main.omg::read""#,
        r#""storage"::"main.omg::read_cell""#,
    ] {
        assert!(
            admitted_path.contains(callable),
            "missing {callable} in {admitted_path}"
        );
    }
    assert!(
        !report.contains(r#"admitted by dependency "offline""#),
        "{report}"
    );
}

#[test]
fn audit_distinguishes_native_image_load_from_foreign_code_execution_and_reports_both() {
    let scratch_directory = project::stage(
        "review-native-execution",
        &[
            (
                "build.omg",
                r#"use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/memory/unsafe.omg as trust;
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "loader" };
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(plan);
    Build::select_provider::<|app|::ImagePlacer, |app|::CheckedPlacer>(plan, linux_x86_64);
    Build::bind_native::<|app|::ForeignSdk::pid>(plan, linux_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned {
            object: "libc.so.6", symbol: "getpid", version: "GLIBC_2.2.5"
        } });
    Build::bind_native::<|app|::DynamicLibrary::open_with_init>(plan, linux_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned {
            object: "libc.so.6", symbol: "getpid", version: "GLIBC_2.2.5"
        } });
}"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/authority/native_execution_authority.omg as native_exec;
use {omega}/language/core/memory/unsafe.omg as trust;

public boundary trait ImagePlacer {
    machine place() -> i32 reaches |native_exec|::NativeImageLoad;
}
public CheckedPlacer satisfies ImagePlacer {
    machine place() -> i32 reaches |native_exec|::NativeImageLoad { 1i32 }
}

public boundary trait ForeignSdk {
    machine pid() -> i32 reaches |trust|::ForeignCodeExecution;
}

public boundary trait DynamicLibrary {
    machine open_with_init() -> i32
        reaches |native_exec|::NativeImageLoad + |trust|::ForeignCodeExecution
;
}

public machine load_only() -> i32 { ImagePlacer::place() }
public machine call_foreign() -> i32 { ForeignSdk::pid() }
public machine load_and_init() -> i32 { DynamicLibrary::open_with_init() }
"#,
            ),
        ],
    );
    let report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 3);
    for required in [
        "NativeImageLoad",
        "ForeignCodeExecution",
        r#"operation "loader"::"main.omg::ImagePlacer::place" [NativeImageLoad]"#,
        r#"selected provider "loader"::"main.omg::CheckedPlacer" -> "loader"::"main.omg::CheckedPlacer::place""#,
        r#"call path "loader"::"main.omg::load_only" -> "loader"::"main.omg::ImagePlacer::place""#,
        r#"operation "loader"::"main.omg::ForeignSdk::pid" [ForeignCodeExecution + Unsafe]"#,
        r#"selected native binding ELF "libc.so.6" symbol "getpid" version "GLIBC_2.2.5""#,
        r#"call path "loader"::"main.omg::call_foreign" -> "loader"::"main.omg::ForeignSdk::pid""#,
        r#"operation "loader"::"main.omg::DynamicLibrary::open_with_init" [NativeImageLoad + ForeignCodeExecution + Unsafe]"#,
        r#"call path "loader"::"main.omg::load_and_init" -> "loader"::"main.omg::DynamicLibrary::open_with_init""#,
    ] {
        assert!(
            report.contains(required),
            "missing {required:?} in:\n{report}"
        );
    }
    // Loading alone must not appear under Unsafe.
    let unsafe_section = report.split("\n  Unsafe\n").nth(1).unwrap_or("");
    assert!(
        !unsafe_section.contains("ImagePlacer::place"),
        "NativeImageLoad-only operation must not be reported under Unsafe:\n{unsafe_section}"
    );
    assert!(
        unsafe_section.contains("ForeignSdk::pid"),
        "ForeignCodeExecution operation must appear under Unsafe:\n{unsafe_section}"
    );
    assert!(
        unsafe_section.contains("DynamicLibrary::open_with_init"),
        "combined load+init operation must appear under Unsafe:\n{unsafe_section}"
    );
}

#[test]
fn native_image_load_needs_no_unsafe_opt_in_while_foreign_call_and_retired_identity_reject() {
    let check_arguments = ["--check", "--target", "linux_x86_64", "build.omg"];
    let placer_build = |application_name: &str| {
        format!(
            r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "{application_name}" }};
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::ImagePlacer, |app|::CheckedPlacer>(plan, linux_x86_64);
}}"#
        )
    };
    let placer_main = |main_reach: &str| {
        format!(
            r#"use {{omega}}/language/core/authority/native_execution_authority.omg as native_exec;
public boundary trait ImagePlacer {{
    machine place() -> i32 reaches |native_exec|::NativeImageLoad;
}}
public CheckedPlacer satisfies ImagePlacer {{
    machine place() -> i32 reaches |native_exec|::NativeImageLoad {{ 0i32 }}
}}
public machine main() reaches {main_reach} {{
    _ = ImagePlacer::place();
}}"#
        )
    };

    // Positive twin: NativeImageLoad alone succeeds without Build::enable_unsafe.
    let positive_directory = project::stage(
        "native-load-no-unsafe",
        &[
            ("build.omg", &placer_build("placer_app")),
            ("main.omg", &placer_main("|native_exec|::NativeImageLoad")),
        ],
    );
    assert_omega_with_library_succeeds(positive_directory.path(), &check_arguments);

    // Negative twin 1: calling NativeImageLoad under `reaches none` rejects.
    let bad_ceiling_directory = project::stage(
        "native-load-ceiling-reject",
        &[
            ("build.omg", &placer_build("placer_bad_ceiling")),
            ("main.omg", &placer_main("none")),
        ],
    );
    let (_, ceiling_report) = assert_omega_with_library_fails(
        bad_ceiling_directory.path(),
        &check_arguments,
        "NativeImageLoad under reaches none",
    );
    assert!(
        ceiling_report.contains("NativeImageLoad"),
        "expected NativeImageLoad refusal, got:\n{ceiling_report}"
    );

    // Negative twin 2: NativeImageLoad + ForeignCodeExecution without enable_unsafe rejects.
    let missing_unsafe_directory = project::stage(
        "native-load-init-no-unsafe",
        &[
            (
                "build.omg",
                r#"use {omega}/language/core/process/external_binding.omg as native;
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "dlopen_no_unsafe" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::DynamicLibrary::open_with_init>(plan, linux_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned {
            object: "libc.so.6", symbol: "getpid", version: "GLIBC_2.2.5"
        } });
}"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/authority/native_execution_authority.omg as native_exec;
use {omega}/language/core/memory/unsafe.omg as trust;
public boundary trait DynamicLibrary {
    machine open_with_init() -> i32
        reaches |native_exec|::NativeImageLoad + |trust|::ForeignCodeExecution
;
}
public machine main() {
    _ = DynamicLibrary::open_with_init();
}"#,
            ),
        ],
    );
    let (_, unsafe_report) = assert_omega_with_library_fails(
        missing_unsafe_directory.path(),
        &check_arguments,
        "ForeignCodeExecution without enable_unsafe",
    );
    assert!(
        unsafe_report.contains("Unsafe + ForeignCodeExecution"),
        "expected Unsafe + ForeignCodeExecution refusal, got:\n{unsafe_report}"
    );

    // Negative twin 3: retired NativeCodeExecution identity is rejected.
    let retired_directory = project::stage(
        "native-code-execution-retired",
        &[
            (
                "build.omg",
                &super::application_manifest_with_dependencies(
                    "retired_check",
                    "linux_x86_64",
                    &[],
                ),
            ),
            (
                "main.omg",
                "use {omega}/language/core/authority/native_execution_authority.omg as native_exec;\npublic machine main() reaches |native_exec|::NativeCodeExecution {}\n",
            ),
        ],
    );
    let (_, retired_report) = assert_omega_with_library_fails(
        retired_directory.path(),
        &check_arguments,
        "retired NativeCodeExecution",
    );
    assert!(
        retired_report.contains("NativeCodeExecution"),
        "expected NativeCodeExecution unresolved error, got:\n{retired_report}"
    );
}

#[test]
fn default_audit_highlights_apis_exposing_root_marked_critical_services_and_ignores_dependency_registrations()
 {
    let scratch_directory = project::stage(
        "root-marked-critical-service",
        &[
            ("hardware/build.omg", &package_manifest("hardware")),
            (
                "hardware/main.omg",
                r#"public boundary trait MotorControl {
    machine step() reaches MotorControl;
}
public machine move_arm() reaches MotorControl { MotorControl::step() }
public machine read_status() -> u64 { 1u64 }
public machine version() -> u64 { 7u64 }
"#,
            ),
            (
                "main.omg",
                "use {hardware}/main.omg as hw;\npublic machine status() -> u64 { |hw|::read_status() }\n",
            ),
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg as dep;
use {hardware}/main.omg as hw;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "controller" };
    mutable d: DependencyDescription = |dep|::from_source(Source::Path { location: "hardware" });
    |dep|::with_alias(@mutable d, "hardware");
    _ = Build::dependency(plan, d);
    Build::audit_service::<|hw|::MotorControl>(plan);
}
"#,
            ),
        ],
    );

    // Positive: default audit (without --details) highlights move_arm exposing root-marked MotorControl.
    let report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 3);
    assert!(
        report.contains("source-changed unknown (no accepted baseline)"),
        "{report}"
    );
    let dependency_section = report
        .split_once(r#"fresh package "hardware""#)
        .unwrap_or_else(|| panic!("missing hardware package section:\n{report}"))
        .1;
    let dependency_critical = dependency_section
        .split_once("  dangerous-authority 1 ")
        .unwrap_or_else(|| panic!("missing dangerous-authority 1:\n{dependency_section}"))
        .1
        .split_once("  dangerous-authority-slack ")
        .unwrap()
        .0;
    assert!(
        dependency_critical.contains(r#"ConsumerAudit "hardware"::"main.omg::MotorControl""#),
        "{dependency_critical}"
    );
    assert!(
        dependency_critical.contains(r#"exposed by "hardware"::"main.omg::move_arm""#),
        "{dependency_critical}"
    );
    assert!(
        !dependency_critical.contains("read_status") && !dependency_critical.contains("version"),
        "{dependency_critical}"
    );

    // Accept the baseline, then widen controller::status() to reach MotorControl.
    assert_omega_with_library_succeeds(
        scratch_directory.path(),
        &[
            "packages",
            "update",
            "--target",
            "linux_x86_64",
            "--offline",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--dangerously-accept-all",
        ],
    );

    fs::write(
        scratch_directory.path().join("main.omg"),
        "use {hardware}/main.omg as hw;\npublic machine status() -> u64 {\n    |hw|::move_arm();\n    |hw|::read_status()\n}\n",
    )
    .unwrap();
    let widened_report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 3);
    assert!(
        widened_report.contains("requires-review true"),
        "{widened_report}"
    );
    let widened_root = widened_report
        .split_once(r#"fresh package "controller""#)
        .unwrap()
        .1
        .split_once(r#"fresh package "hardware""#)
        .unwrap()
        .0;
    assert!(
        widened_root.contains("source-changed true"),
        "{widened_root}"
    );
    let widened_critical = widened_root
        .split_once("  dangerous-authority 1 ")
        .unwrap_or_else(|| panic!("missing dangerous-authority 1 in root:\n{widened_root}"))
        .1
        .split_once("  dangerous-authority-slack ")
        .unwrap()
        .0;
    assert!(
        widened_critical.contains(r#"ConsumerAudit "hardware"::"main.omg::MotorControl""#),
        "{widened_critical}"
    );
    assert!(
        widened_critical.contains(r#"exposed by "controller"::"main.omg::status""#),
        "{widened_critical}"
    );

    // Negative twin: a dependency's own Build::audit_service cannot mark a service critical for the root.
    fs::remove_file(scratch_directory.path().join("omega.lock")).unwrap();
    project::write(
        scratch_directory.path(),
        &[
            (
                "hardware/build.omg",
                r#"use main.omg as hw;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "hardware" };
    Build::audit_service::<|hw|::MotorControl>(plan);
}"#,
            ),
            (
                "build.omg",
                &super::package_manifest_with_dependencies(
                    "controller",
                    &[("hardware", "hardware")],
                ),
            ),
        ],
    );
    let unsubscribed_report =
        assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 0);
    assert!(
        !unsubscribed_report.contains("ConsumerAudit"),
        "{unsubscribed_report}"
    );
}

#[test]
fn package_audit_isolates_project_build_dir_and_enforces_locator_exit_codes() {
    let scratch_directory = project::stage(
        "package-audit-isolation",
        &[
            ("build.omg", &package_manifest("clean_pkg")),
            ("main.omg", "public machine ok() {}\n"),
        ],
    );
    let project_path_text = scratch_directory.path().to_str().unwrap();

    let project_audit = run_omega_with_library(
        Path::new("."),
        &[
            "packages",
            "audit",
            "--project",
            project_path_text,
            "--offline",
            "--target",
            "linux_x86_64",
        ],
    );
    assert_eq!(
        project_audit.status.code(),
        Some(0),
        "{}",
        project::combined_output(&project_audit)
    );
    assert!(
        !scratch_directory.path().join("build").exists(),
        "read-only `omega packages audit` must not create `<project_root>/build`"
    );

    let local_ok = project::omega(
        Path::new("."),
        &["packages", "audit", "--kind", "local", project_path_text],
    );
    assert_eq!(
        local_ok.status.code(),
        Some(0),
        "{}",
        project::combined_output(&local_ok)
    );
    assert!(
        String::from_utf8_lossy(&local_ok.stdout).contains("source kind: local-path"),
        "{}",
        String::from_utf8_lossy(&local_ok.stdout)
    );

    for invalid_arguments in [
        vec![
            "packages",
            "audit",
            "--kind",
            "local",
            project_path_text,
            "--rev",
            "main",
        ],
        vec!["packages", "audit", "--kind", "local", "file://relative"],
        vec!["packages", "audit", "--kind", "git", "not-a-valid-git-url"],
    ] {
        let output = project::omega(Path::new("."), &invalid_arguments);
        assert_eq!(
            output.status.code(),
            Some(64),
            "{invalid_arguments:?}: {}",
            project::combined_output(&output)
        );
    }

    let missing_path = scratch_directory.path().join("does-not-exist");
    let unavailable = project::omega(
        Path::new("."),
        &[
            "packages",
            "audit",
            "--kind",
            "local",
            missing_path.to_str().unwrap(),
        ],
    );
    assert_eq!(
        unavailable.status.code(),
        Some(1),
        "missing local source should exit 1 (unavailable), stderr={}",
        String::from_utf8_lossy(&unavailable.stderr)
    );
}

#[test]
fn declassification_audit_delta_slack_dependency_ceiling_and_build_audit_selection() {
    let scratch_directory = project::stage(
        "declassification-package-audit",
        &[
            ("vault/build.omg", &package_manifest("vault")),
            (
                "vault/main.omg",
                r#"use {omega}/language/core/secret.omg as secret;
public machine keep_quiet() -> u64 reaches none { 1u64 }
public machine slack_ceiling() -> u64 reaches |secret|::Declassification { 2u64 }
"#,
            ),
            (
                "main.omg",
                r#"use {vault}/main.omg as v;
public machine status() -> u64 { |v|::keep_quiet() }
"#,
            ),
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg as dep;
use {omega}/language/core/secret.omg as secret;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "app" };
    mutable d: DependencyDescription = |dep|::from_source(Source::Path { location: "vault" });
    |dep|::with_alias(@mutable d, "vault");
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|secret|::Declassification>(plan)];
    _ = |dep|::add(plan, d, @allowed[..]);
}
"#,
            ),
        ],
    );

    // 1. Declassification is reported in ordinary reach inventory, while NOT in the default
    // critical service set (`requires-review false`, `dangerous-authority 0`, exit 0).
    let default_report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 0);
    assert!(
        !default_report.contains("ConsumerAudit"),
        "{default_report}"
    );
    assert!(
        default_report.contains("requires-review false")
            && default_report.contains("dangerous-authority 0")
            && default_report.contains(r#"::"Declassification""#),
        "default report should show Declassification in ordinary reach without marking it critical:\n{default_report}"
    );

    // 2. Opting in via Build::audit_service::<|secret|::Declassification> elevates it to ConsumerAudit
    // and distinguishes declared ceiling slack from checked reach.
    project::write(
        scratch_directory.path(),
        &[(
            "build.omg",
            r#"use {omega}/build/dependency.omg as dep;
use {omega}/language/core/secret.omg as secret;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "app" };
    mutable d: DependencyDescription = |dep|::from_source(Source::Path { location: "vault" });
    |dep|::with_alias(@mutable d, "vault");
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|secret|::Declassification>(plan)];
    _ = |dep|::add(plan, d, @allowed[..]);
    Build::audit_service::<|secret|::Declassification>(plan);
}
"#,
        )],
    );
    let subscribed_report =
        assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &["--details"], 3);
    assert!(
        subscribed_report.contains(r#"ConsumerAudit toolchain["#),
        "{subscribed_report}"
    );
    assert!(
        subscribed_report.contains(r#"::"Declassification""#),
        "{subscribed_report}"
    );
    assert!(
        subscribed_report.contains(
            r#""Declassification" declared but absent from checked reach of "vault"::"main.omg::slack_ceiling""#
        ),
        "expected declared-ceiling vs checked-reach slack for Declassification:\n{subscribed_report}"
    );

    // 3. Accept baseline, then widen `app::status` to reach `vault::slack_ceiling` (`Declassification`),
    // and confirm the audit delta flags the newly exposed Declassification reach.
    assert_omega_with_library_succeeds(
        scratch_directory.path(),
        &[
            "packages",
            "update",
            "--target",
            "linux_x86_64",
            "--offline",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--dangerously-accept-all",
        ],
    );
    fs::write(
        scratch_directory.path().join("main.omg"),
        r#"use {vault}/main.omg as v;
public machine status() -> u64 { |v|::slack_ceiling() }
"#,
    )
    .unwrap();
    let widened_report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 3);
    assert!(
        widened_report.contains("requires-review true"),
        "{widened_report}"
    );
    let widened_root = widened_report
        .split_once(r#"fresh package "app""#)
        .unwrap_or_else(|| panic!("missing app section:\n{widened_report}"))
        .1
        .split_once(r#"fresh package "vault""#)
        .unwrap_or_else(|| panic!("missing vault section:\n{widened_report}"))
        .0;
    assert!(
        widened_root.contains("source-changed true"),
        "{widened_root}"
    );
    assert!(
        widened_root.contains(r#"::"Declassification""#)
            && widened_root.contains(r#"exposed by "app"::"main.omg::status""#),
        "expected audit delta exposing Declassification in app::status:\n{widened_root}"
    );

    // 4. Dependency ceiling enforcement: removing Declassification from the dependency ceiling
    // must reject calling `vault::slack_ceiling` from `app`.
    let denied_dir = project::stage(
        "declassification-dependency-ceiling-denied",
        &[
            ("vault/build.omg", &package_manifest("vault")),
            (
                "vault/main.omg",
                r#"use {omega}/language/core/secret.omg as secret;
public machine release_ceiling() -> u64 reaches |secret|::Declassification { 2u64 }
"#,
            ),
            (
                "main.omg",
                r#"use {vault}/main.omg as v;
public machine main() -> u64 { |v|::release_ceiling() }
"#,
            ),
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg as dep;
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "denied_app" };
    mutable d: DependencyDescription = |dep|::from_source(Source::Path { location: "vault" });
    |dep|::with_alias(@mutable d, "vault");
    _ = Build::dependency(plan, d);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
            ),
        ],
    );
    let (_, denied_output) = assert_omega_with_library_fails(
        denied_dir.path(),
        &["build", "--target", "linux_x86_64", "build.omg"],
        "dependency calling Declassification without ceiling must fail",
    );
    assert!(
        denied_output.contains("Declassification") || denied_output.contains("ceiling"),
        "expected Declassification dependency ceiling refusal, got:\n{denied_output}"
    );
}
