// We verify that package audit separates opaque boundary declarations from physical
// representations, reports selections and calling demands, and refuses unbacked native calls.
use super::{assert_audit_with_code, package_manifest, project};

use std::fs;

#[test]
fn reference_only_opaque_data_has_declarations_without_a_physical_representation() {
    let scratch_directory = project::stage(
        "review-opaque-declarations",
        &[("build.omg", &package_manifest("tables"))],
    );
    let declarations = "public boundary data EfiSystemTable;\nboundary data PrivateTable;\npublic data TableBytes { word: u64; }";
    let audit_tables = |source: &str| {
        fs::write(scratch_directory.path().join("tables.omg"), source).unwrap();
        assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &["--details"], 0)
    };
    let report = audit_tables(&format!(
        "{declarations}\npublic machine present<'r>(table: @'r EfiSystemTable) -> bool8 {{ true }}"
    ));
    assert!(
        report.contains("opaque-representation declarations 2 candidates 0 selections 0 demands 0"),
        "{report}"
    );
    let (representation_declarations, _) = report
        .split_once("field representation {")
        .unwrap()
        .1
        .split_once("field producer_availability {")
        .unwrap();
    assert!(representation_declarations.contains(r#"string "tables.omg::EfiSystemTable""#));
    assert!(representation_declarations.contains(r#"string "tables.omg::PrivateTable""#));
    assert!(!representation_declarations.contains("tables.omg::TableBytes"));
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

    let report = audit_tables(
        r#"use {omega}/language/core/memory/representation.omg;
public boundary data EfiSystemTable;
public data TableBytes { word: u64; }
public TableRepresentation satisfies |representation|::OpaqueRepresentation<EfiSystemTable, TableBytes> { }"#,
    );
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
    let build_with_selection = r#"use main.omg as app;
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
"#;
    let scratch_directory = project::stage(
        "review-opaque-demands",
        &[
            (
                "token.omg",
                r#"use {omega}/language/core/memory/representation.omg;
public boundary data Token [copy];
public data TokenBytes [copy] { value: u64; }
public TokenRepresentation satisfies |representation|::OpaqueRepresentation<Token, TokenBytes> { }
"#,
            ),
            (
                "main.omg",
                r#"use token.omg;
public boundary trait TokenBridge {
    machine inspect(token: |token|::Token) -> u64 reaches none;
}
public machine check_token(token: |token|::Token) -> u64 {
    TokenBridge::inspect(token)
}
"#,
            ),
            ("build.omg", build_with_selection),
        ],
    );

    // Default audit (no --details) reports external supply, candidate, selection, and demand.
    let report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 3);
    for expected_line in [
        "fresh-analysis complete",
        "external-supplies 1 (opaque executable assumptions)",
        r#"native binding "token_pkg"::"main.omg::TokenBridge::inspect" -> ELF "libtoken.so.1" symbol "inspect_token" version "TOKEN_1.0""#,
        "opaque-representation declarations 1 candidates 1 selections 1 demands 1",
        r#"candidate "token_pkg"::"token.omg::Token" carrier "token_pkg"::"token.omg::TokenBytes""#,
        r#"selected "token_pkg"::"token.omg::Token" carrier "token_pkg"::"token.omg::TokenBytes" origin NamedConformance lifecycle Inert copy CheckedSemanticCopy"#,
        r#"demand "token_pkg"::"token.omg::Token" requirement "token_pkg"::"main.omg::TokenBridge::inspect"; physical calling details: --details"#,
    ] {
        assert!(report.contains(expected_line), "{report}");
    }

    // Negative twin: omitting Build::select_representation refuses the native calling demand.
    let build_without_selection = build_with_selection
        .replace("use token.omg;\n", "")
        .replace(
            "    Build::select_representation::<|token|::Token, |token|::TokenRepresentation>(builder);\n",
            "",
        );
    fs::write(
        scratch_directory.path().join("build.omg"),
        build_without_selection,
    )
    .unwrap();
    let _ = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 1);
}

#[test]
fn package_review_can_name_the_complete_public_uefi_table_representation() {
    let scratch_directory = project::stage(
        "uefi-table-interface",
        &[(
            "build.omg",
            &format!("use tables.omg;\n{}", package_manifest("firmware_tables")),
        )],
    );
    fs::copy(
        project::library_root_directory().join("system/firmware/platforms/uefi/x86_64/tables.omg"),
        scratch_directory.path().join("tables.omg"),
    )
    .unwrap();
    let report = assert_audit_with_code(scratch_directory.path(), "windows_x86_64", &[], 0);
    assert!(report.contains("fresh-analysis complete"), "{report}");
}
