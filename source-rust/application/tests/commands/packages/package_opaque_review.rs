// We verify that package audit separates opaque boundary declarations from physical
// representations, reports selections and calling demands, and refuses unbacked native calls.
use platform_custody::temporary_directory::TemporaryDirectory;
use std::{fs, process::Command};

#[test]
fn reference_only_opaque_data_has_declarations_without_a_physical_representation() {
    let project = TemporaryDirectory::create("review-opaque-declarations", false).unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "tables" }; }"#,
    )
    .unwrap();
    let declarations = "public boundary data EfiSystemTable;\nboundary data PrivateTable;\npublic data TableBytes { word: u64; }";
    let audit = |source: &str| {
        fs::write(project.path().join("tables.omg"), source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(project.path())
            .args([
                "packages",
                "audit",
                "--offline",
                "--target",
                "linux_x86_64",
                "--details",
            ])
            .output()
            .unwrap();
        (
            output.status.code(),
            String::from_utf8(output.stdout).unwrap(),
        )
    };
    let (status, report) = audit(&format!(
        "{declarations}\npublic machine present<'r>(table: @'r EfiSystemTable) -> bool8 {{ true }}"
    ));
    assert_eq!(status, Some(0), "{report}");
    assert!(
        report.contains("opaque-representation declarations 2 candidates 0 selections 0 demands 0"),
        "{report}"
    );
    let (declarations, _) = report
        .split_once("field representation {")
        .unwrap()
        .1
        .split_once("field producer_availability {")
        .unwrap();
    assert!(declarations.contains(r#"string "tables.omg::EfiSystemTable""#));
    assert!(declarations.contains(r#"string "tables.omg::PrivateTable""#));
    assert!(!declarations.contains("tables.omg::TableBytes"));
    let public_api = report
        .split_once("field public_api {")
        .unwrap()
        .1
        .split_once("field callables {")
        .unwrap()
        .0;
    assert!(public_api.contains(r#"string "tables.omg::EfiSystemTable""#));
    assert!(public_api.contains("tag boundary_opaque 1"));
    assert!(!public_api.contains("tables.omg::PrivateTable"));

    let (status, report) = audit(
        r#"use {omega}/language/core/memory/representation.omg;
public boundary data EfiSystemTable;
public data TableBytes { word: u64; }
public TableRepresentation satisfies |representation|::OpaqueRepresentation<EfiSystemTable, TableBytes> { }"#,
    );
    assert_eq!(status, Some(0), "{report}");
    assert!(
        report.contains("opaque-representation declarations 1 candidates 1 selections 0 demands 0"),
        "{report}"
    );
    assert!(
        report.contains(
            r#"candidate "tables"::"tables.omg::EfiSystemTable" carrier "tables"::"tables.omg::TableBytes""#
        ),
        "{report}"
    );
}

#[test]
fn default_audit_reports_opaque_availability_selection_and_native_calling_demands() {
    let library = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let project = TemporaryDirectory::create("review-opaque-demands", false).unwrap();
    fs::write(
        project.path().join("token.omg"),
        r#"use {omega}/language/core/memory/representation.omg;
public boundary data Token [copy];
public data TokenBytes [copy] { value: u64; }
public TokenRepresentation satisfies |representation|::OpaqueRepresentation<Token, TokenBytes> { }
"#,
    )
    .unwrap();
    fs::write(
        project.path().join("main.omg"),
        r#"use token.omg;
public boundary trait TokenBridge {
    machine inspect(token: |token|::Token) -> u64 reaches none;
}
public machine check_token(token: |token|::Token) -> u64 {
    TokenBridge::inspect(token)
}
"#,
    )
    .unwrap();
    fs::write(
        project.path().join("build.omg"),
        r#"use main.omg as app;
use token.omg;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "token_pkg" };
    Build::select_representation::<|token|::Token, |token|::TokenRepresentation>(builder);
    Build::bind_native::<|app|::TokenBridge::inspect>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "libtoken.so.1",
                symbol: "inspect_token",
                version: "TOKEN_1.0",
            },
        },
    );
}
"#,
    )
    .unwrap();

    // Default audit (no --details) reports external supply, candidate, selection, and demand.
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(project.path())
        .env("OMEGA_LIBRARY_ROOT", &library)
        .args(["packages", "audit", "--offline", "--target", "linux_x86_64"])
        .output()
        .unwrap();
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(3),
        "{report}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(report.contains("fresh-analysis complete"), "{report}");
    assert!(
        report.contains("external-supplies 1 (opaque executable assumptions)"),
        "{report}"
    );
    assert!(
        report.contains(
            r#"native binding "token_pkg"::"main.omg::TokenBridge::inspect" -> ELF "libtoken.so.1" symbol "inspect_token" version "TOKEN_1.0""#
        ),
        "{report}"
    );
    assert!(
        report.contains("opaque-representation declarations 1 candidates 1 selections 1 demands 1"),
        "{report}"
    );
    assert!(
        report.contains(
            r#"candidate "token_pkg"::"token.omg::Token" carrier "token_pkg"::"token.omg::TokenBytes""#
        ),
        "{report}"
    );
    assert!(
        report.contains(
            r#"selected "token_pkg"::"token.omg::Token" carrier "token_pkg"::"token.omg::TokenBytes" origin NamedConformance lifecycle Inert copy CheckedSemanticCopy"#
        ),
        "{report}"
    );
    assert!(
        report.contains(
            r#"demand "token_pkg"::"token.omg::Token" requirement "token_pkg"::"main.omg::TokenBridge::inspect"; physical calling details: --details"#
        ),
        "{report}"
    );

    // Negative twin: omitting Build::select_representation refuses the native calling demand.
    fs::write(
        project.path().join("build.omg"),
        r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "token_pkg" };
    Build::bind_native::<|app|::TokenBridge::inspect>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "libtoken.so.1",
                symbol: "inspect_token",
                version: "TOKEN_1.0",
            },
        },
    );
}
"#,
    )
    .unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(project.path())
        .env("OMEGA_LIBRARY_ROOT", &library)
        .args(["packages", "audit", "--offline", "--target", "linux_x86_64"])
        .output()
        .unwrap();
    assert_eq!(
        refused.status.code(),
        Some(1),
        "{}\n{}",
        String::from_utf8_lossy(&refused.stdout),
        String::from_utf8_lossy(&refused.stderr)
    );
}

#[test]
fn package_review_can_name_the_complete_public_uefi_table_representation() {
    let package = TemporaryDirectory::create("uefi-table-interface", false).unwrap();
    let library = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    fs::copy(
        library.join("system/firmware/platforms/uefi/x86_64/tables.omg"),
        package.path().join("tables.omg"),
    )
    .unwrap();
    fs::write(package.path().join("build.omg"), r#"use tables.omg;
machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "firmware_tables" }; }"#).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(package.path())
        .env("OMEGA_LIBRARY_ROOT", &library)
        .args([
            "packages",
            "audit",
            "--offline",
            "--target",
            "windows_x86_64",
        ])
        .output()
        .unwrap();
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{report}");
    assert!(report.contains("fresh-analysis complete"), "{report}");
}
