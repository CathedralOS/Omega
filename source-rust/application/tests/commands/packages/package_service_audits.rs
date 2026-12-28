// We test package audit classification of exposed core services, unsafe borrow origins,
// native image load versus foreign execution, root-marked critical services, and project isolation.
use super::support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::{fs, process::Command};

#[test]
fn review_classifies_exposed_core_services_by_identity_and_preserves_root_registrations() {
    let project = TemporaryDirectory::create("overlapping-service-audits", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use {omega}/language/core/authority/process_authority.omg as process;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "service_audit" };
    Build::audit_service::<|process|::StandardOutput>(builder);
    Build::audit_service::<|process|::StandardOutput>(builder);
    Build::audit_service::<|process|::StandardInput>(builder);
}"#,
    )
    .unwrap();
    fs::write(
        project.path().join("main.omg"),
        r#"use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/authority/network_authority.omg as net;
boundary trait PacketWriter: |net|::NetworkSend {}
boundary trait Network {}
public machine send_ceiling() reaches PacketWriter {}
public machine local_ceiling() reaches Network {}
public machine output_ceiling() reaches |process|::StandardOutput {}"#,
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["packages", "audit", "--target", "linux_x86_64", "--details"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(project.path())
        .output()
        .unwrap();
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
    let project = TemporaryDirectory::create("review-network-operations", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(b: @mutable BuildPlan) {
    b.product = BuildProduct::Package { name: "packet_io" };
}"#,
    )
    .unwrap();
    fs::write(project.path().join("main.omg"), r#"use {omega}/language/core/authority/network_authority.omg as network;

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
public machine transfer(sender: Sender) -> Sender { sender }"#).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["packages", "audit", "--target", "linux_x86_64", "--offline"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(project.path())
        .output()
        .unwrap();
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(3),
        "{report}{}",
        String::from_utf8_lossy(&output.stderr)
    );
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
    let project = TemporaryDirectory::create("audit-staged-package", false).unwrap();
    let root = project.path();
    for (file, source) in [
        (
            "build.omg",
            r#"machine build(b: @mutable BuildPlan) { b.product = BuildProduct::InterpretedBuild { entry: "prepare.omg" }; }"#,
        ),
        (
            "prepare.omg",
            r#"machine build(b: @mutable BuildPlan) { b.product = BuildProduct::InterpretedBuild { entry: "configure.omg" }; }"#,
        ),
        (
            "configure.omg",
            r#"machine build(b: @mutable BuildPlan) { b.product = BuildProduct::Package { name: "meter" }; }"#,
        ),
        ("main.omg", "public machine value() -> u64 { 17u64 }"),
    ] {
        fs::write(root.join(file), source).unwrap();
    }
    let command = |arguments: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(root)
            .env(
                "OMEGA_LIBRARY_ROOT",
                support::repository_root().join("source/library"),
            )
            .arg("packages")
            .args(arguments)
            .args(["--target", "linux_x86_64", "--offline"])
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        (output.status.code(), text)
    };
    let (code, report) = command(&["audit"]);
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
    assert!(!root.join("omega.lock").exists());
    let (code, report) = command(&["update", "--dangerously-accept-all"]);
    assert_ne!(code, Some(0), "{report}");
    assert!(
        report.contains("a version 4 package lock cannot"),
        "{report}"
    );
    assert!(!root.join("omega.lock").exists());
}

#[test]
fn fresh_audit_names_native_borrow_origins_and_foreign_boundaries() {
    let project = TemporaryDirectory::create("review-unsafe-origins", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use {omega}/language/core/memory/unsafe.omg as trust;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "cell_reader" };
    Build::enable_unsafe::<|trust|::RawMemoryRead>(plan);
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(plan);
}"#,
    )
    .unwrap();
    fs::write(
        project.path().join("main.omg"),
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
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["packages", "audit", "--offline", "--target", "linux_x86_64"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(project.path())
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(3),
        "{}{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let report = String::from_utf8(output.stdout).unwrap();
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
    let project = super::project::stage(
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
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["packages", "audit", "--target", "linux_x86_64", "--offline"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(project.path())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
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
    let project = TemporaryDirectory::create("review-native-execution", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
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
    )
    .unwrap();
    fs::write(
        project.path().join("main.omg"),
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
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["packages", "audit", "--offline", "--target", "linux_x86_64"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(project.path())
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(3),
        "{}{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let report = String::from_utf8(output.stdout).unwrap();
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
    // Positive twin: NativeImageLoad alone succeeds without Build::enable_unsafe.
    let positive = TemporaryDirectory::create("native-load-no-unsafe", false).unwrap();
    fs::write(
        positive.path().join("build.omg"),
        r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "placer_app" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::ImagePlacer, |app|::CheckedPlacer>(plan, linux_x86_64);
}"#,
    )
    .unwrap();
    fs::write(
        positive.path().join("main.omg"),
        r#"use {omega}/language/core/authority/native_execution_authority.omg as native_exec;
public boundary trait ImagePlacer {
    machine place() -> i32 reaches |native_exec|::NativeImageLoad;
}
public CheckedPlacer satisfies ImagePlacer {
    machine place() -> i32 reaches |native_exec|::NativeImageLoad { 0i32 }
}
public machine main() reaches |native_exec|::NativeImageLoad {
    _ = ImagePlacer::place();
}"#,
    )
    .unwrap();
    let successful_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--target", "linux_x86_64", "build.omg"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(positive.path())
        .output()
        .unwrap();
    assert!(
        successful_output.status.success(),
        "NativeImageLoad without enable_unsafe should pass:\n{}",
        String::from_utf8_lossy(&successful_output.stderr)
    );

    // Negative twin 1: calling NativeImageLoad under `reaches none` rejects.
    let bad_ceiling = TemporaryDirectory::create("native-load-ceiling-reject", false).unwrap();
    fs::write(
        bad_ceiling.path().join("build.omg"),
        r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "placer_bad_ceiling" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::ImagePlacer, |app|::CheckedPlacer>(plan, linux_x86_64);
}"#,
    )
    .unwrap();
    fs::write(
        bad_ceiling.path().join("main.omg"),
        r#"use {omega}/language/core/authority/native_execution_authority.omg as native_exec;
public boundary trait ImagePlacer {
    machine place() -> i32 reaches |native_exec|::NativeImageLoad;
}
public CheckedPlacer satisfies ImagePlacer {
    machine place() -> i32 reaches |native_exec|::NativeImageLoad { 0i32 }
}
public machine main() reaches none {
    _ = ImagePlacer::place();
}"#,
    )
    .unwrap();
    let ceiling_error = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--target", "linux_x86_64", "build.omg"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(bad_ceiling.path())
        .output()
        .unwrap();
    assert!(!ceiling_error.status.success());
    let ceiling_stderr = String::from_utf8_lossy(&ceiling_error.stderr);
    assert!(
        ceiling_stderr.contains("NativeImageLoad"),
        "expected NativeImageLoad refusal, got:\n{ceiling_stderr}"
    );

    // Negative twin 2: NativeImageLoad + ForeignCodeExecution without enable_unsafe rejects.
    let missing_unsafe = TemporaryDirectory::create("native-load-init-no-unsafe", false).unwrap();
    fs::write(
        missing_unsafe.path().join("build.omg"),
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
    )
    .unwrap();
    fs::write(
        missing_unsafe.path().join("main.omg"),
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
    )
    .unwrap();
    let unsafe_error = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--target", "linux_x86_64", "build.omg"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(missing_unsafe.path())
        .output()
        .unwrap();
    assert!(!unsafe_error.status.success());
    let unsafe_stderr = String::from_utf8_lossy(&unsafe_error.stderr);
    assert!(
        unsafe_stderr.contains("Unsafe + ForeignCodeExecution"),
        "expected Unsafe + ForeignCodeExecution refusal, got:\n{unsafe_stderr}"
    );

    // Negative twin 3: retired NativeCodeExecution identity is rejected.
    let retired = TemporaryDirectory::create("native-code-execution-retired", false).unwrap();
    fs::write(
        retired.path().join("build.omg"),
        r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "retired_check" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}"#,
    )
    .unwrap();
    fs::write(
        retired.path().join("main.omg"),
        r#"use {omega}/language/core/authority/native_execution_authority.omg as native_exec;
public machine main() reaches |native_exec|::NativeCodeExecution {}
"#,
    )
    .unwrap();
    let retired_error = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--target", "linux_x86_64", "build.omg"])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(retired.path())
        .output()
        .unwrap();
    assert!(!retired_error.status.success());
    let retired_stderr = String::from_utf8_lossy(&retired_error.stderr);
    assert!(
        retired_stderr.contains("NativeCodeExecution"),
        "expected NativeCodeExecution unresolved error, got:\n{retired_stderr}"
    );
}

#[test]
fn default_audit_highlights_apis_exposing_root_marked_critical_services_and_ignores_dependency_registrations()
 {
    let project = super::project::stage(
        "root-marked-critical-service",
        &[
            (
                "hardware/build.omg",
                r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "hardware" };
}"#,
            ),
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
                r#"use {hardware}/main.omg as hw;
public machine status() -> u64 { |hw|::read_status() }
"#,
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
    let library = support::repository_root().join("source/library");
    let run_audit = || {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["packages", "audit", "--target", "linux_x86_64", "--offline"])
            .env("OMEGA_LIBRARY_ROOT", &library)
            .current_dir(project.path())
            .output()
            .unwrap()
    };

    // Positive: default audit (without --details) highlights move_arm exposing root-marked MotorControl.
    let output = run_audit();
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(3),
        "{report}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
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
    let accept = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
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
        ])
        .env("OMEGA_LIBRARY_ROOT", &library)
        .current_dir(project.path())
        .output()
        .unwrap();
    assert!(
        accept.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&accept.stdout),
        String::from_utf8_lossy(&accept.stderr)
    );

    fs::write(
        project.path().join("main.omg"),
        r#"use {hardware}/main.omg as hw;
public machine status() -> u64 {
    |hw|::move_arm();
    |hw|::read_status()
}
"#,
    )
    .unwrap();
    let widened = run_audit();
    let widened_report = String::from_utf8(widened.stdout).unwrap();
    assert_eq!(
        widened.status.code(),
        Some(3),
        "{widened_report}\n{}",
        String::from_utf8_lossy(&widened.stderr)
    );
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
    fs::remove_file(project.path().join("omega.lock")).unwrap();
    fs::write(
        project.path().join("hardware/build.omg"),
        r#"use main.omg as hw;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "hardware" };
    Build::audit_service::<|hw|::MotorControl>(plan);
}"#,
    )
    .unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use {omega}/build/dependency.omg as dep;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "controller" };
    mutable d: DependencyDescription = |dep|::from_source(Source::Path { location: "hardware" });
    |dep|::with_alias(@mutable d, "hardware");
    _ = Build::dependency(plan, d);
}
"#,
    )
    .unwrap();
    let unsubscribed = run_audit();
    let unsubscribed_report = String::from_utf8(unsubscribed.stdout).unwrap();
    assert_eq!(
        unsubscribed.status.code(),
        Some(0),
        "{unsubscribed_report}\n{}",
        String::from_utf8_lossy(&unsubscribed.stderr)
    );
    assert!(
        !unsubscribed_report.contains("ConsumerAudit"),
        "{unsubscribed_report}"
    );
}

#[test]
fn package_audit_isolates_project_build_dir_and_enforces_locator_exit_codes() {
    let project = TemporaryDirectory::create("package-audit-isolation", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "clean_pkg" };
}"#,
    )
    .unwrap();
    fs::write(project.path().join("main.omg"), "public machine ok() {}\n").unwrap();

    let project_audit = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "packages",
            "audit",
            "--project",
            project.path().to_str().unwrap(),
            "--offline",
            "--target",
            "linux_x86_64",
        ])
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .output()
        .unwrap();
    assert_eq!(
        project_audit.status.code(),
        Some(0),
        "{}\n{}",
        String::from_utf8_lossy(&project_audit.stdout),
        String::from_utf8_lossy(&project_audit.stderr)
    );
    assert!(
        !project.path().join("build").exists(),
        "read-only `omega packages audit` must not create `<project_root>/build`"
    );

    let local_ok = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "packages",
            "audit",
            "--kind",
            "local",
            project.path().to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(
        local_ok.status.code(),
        Some(0),
        "{}\n{}",
        String::from_utf8_lossy(&local_ok.stdout),
        String::from_utf8_lossy(&local_ok.stderr)
    );
    assert!(
        String::from_utf8_lossy(&local_ok.stdout).contains("source kind: local-path"),
        "{}",
        String::from_utf8_lossy(&local_ok.stdout)
    );

    for invalid in [
        vec![
            "packages",
            "audit",
            "--kind",
            "local",
            project.path().to_str().unwrap(),
            "--rev",
            "main",
        ],
        vec!["packages", "audit", "--kind", "local", "file://relative"],
        vec!["packages", "audit", "--kind", "git", "not-a-valid-git-url"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(&invalid)
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(64),
            "{invalid:?}: stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let missing = project.path().join("does-not-exist");
    let unavailable = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "packages",
            "audit",
            "--kind",
            "local",
            missing.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(
        unavailable.status.code(),
        Some(1),
        "missing local source should exit 1 (unavailable), stderr={}",
        String::from_utf8_lossy(&unavailable.stderr)
    );
}
