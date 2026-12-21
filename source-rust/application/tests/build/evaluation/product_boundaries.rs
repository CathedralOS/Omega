// End-to-end checks that Product boundary contracts and export provider demands stay isolated from Build-scope declarations and source order.

use super::project;

const BUILD: &str = include_str!("../../fixtures/build_boundaries/run/declaration_scope/build.omg");
const PRODUCT: &str =
    include_str!("../../fixtures/build_boundaries/run/declaration_scope/main.omg");

#[test]
fn declaration_product_enforces_its_own_boundary_contracts() {
    let (before, after) = PRODUCT
        .split_once("Meter::read(1u64)")
        .expect("fixture call");
    // The same methods in Build have the opposite precondition.
    for call in ["Meter::read(1u64)", "Meter::read_typed::<u64>(1u64, 7u64)"] {
        for valid in [true, false] {
            let actual = if valid {
                call.to_owned()
            } else {
                call.replace("1u64", "0u64")
            };
            let source = format!("{before}{actual}{after}");
            let (accepted, report) = project::check(
                "declaration-boundaries",
                &[("build.omg", BUILD), ("main.omg", &source)],
                &[
                    "--emit-psi",
                    "checked.psi",
                    "--target",
                    "macos_arm64",
                    "build.omg",
                ],
            );
            assert_eq!(accepted, valid, "{actual}: {report}");
            if !valid {
                assert!(report.contains("cannot prove requires clause"), "{report}");
            }
        }
    }
}

#[test]
fn every_native_export_reaches_its_own_dependency_default() {
    let build = include_str!("../../fixtures/build_boundaries/run/export_demands/build.omg");
    let source = include_str!("../../fixtures/build_boundaries/run/export_demands/main.omg");
    let package =
        include_str!("../../fixtures/build_boundaries/run/export_demands/meter/build.omg");
    let meters = include_str!("../../fixtures/build_boundaries/run/export_demands/meter/main.omg");
    let (imports, functions) = source.split_once("public machine ").unwrap();
    let (first, second) = functions.split_once("public machine ").unwrap();
    let reversed = format!("{imports}public machine {second}\npublic machine {first}");

    // Neither source order nor the first machine chosen by lowering may hide
    // another export. Removing either default must identify its own requirement.
    for declarations in [source, reversed.as_str()] {
        let compile = |defaults: &str| {
            project::check(
                "export-demands",
                &[
                    ("build.omg", build),
                    ("main.omg", declarations),
                    ("meter/build.omg", defaults),
                    ("meter/main.omg", meters),
                ],
                &["build", "--offline", "--target", "macos_arm64", "build.omg"],
            )
        };
        let (accepted, report) = compile(package);
        assert!(accepted, "{report}");
        for (provider, requirement) in [
            ("DefaultMeter", "Meter::low"),
            ("FallbackMeter", "OtherMeter::high"),
        ] {
            let missing = package
                .lines()
                .filter(|line| !line.contains(provider))
                .collect::<Vec<_>>()
                .join("\n");
            let (accepted, report) = compile(&missing);
            assert!(!accepted, "{provider} missing: {report}");
            assert!(
                report.contains(requirement) && report.contains("no provider"),
                "{report}"
            );
        }
    }
}

#[test]
fn package_review_retains_executed_boundary_grants() {
    let build = include_str!("../../fixtures/build_boundaries/run/boundary_grant/build.omg");
    let source = include_str!("../../fixtures/build_boundaries/run/boundary_grant/main.omg");
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
    ];
    let audit = ["packages", "audit", "--details", "--target", "linux_x86_64"];
    for (enabled, expected) in [(true, 1), (false, 0)] {
        let acceptance = "Build::accept_boundary::<|app|::Writer>(builder);";
        let build = build.replace(acceptance, if enabled { acceptance } else { "" });
        let project = project::stage(
            "boundary-grant",
            &[("build.omg", &build), ("main.omg", source)],
        );
        let (approved, report) = project::status(&project::omega(project.path(), &update));
        assert!(approved, "{report}");
        let output = project::omega(project.path(), &audit);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let details = String::from_utf8(output.stdout).unwrap();
        let grant = r#"boundary-grant Provider "boundary_grant"::"main.omg::Writer" issued by "boundary_grant"::"build.omg::build""#;
        assert_eq!(details.matches(grant).count(), expected, "{details}");
        assert_eq!(
            details
                .matches("grants [ProviderApplication(None)]")
                .count(),
            expected,
            "{details}"
        );
    }
}

#[test]
fn package_review_retains_an_independent_provider_export() {
    let build = include_str!("../../fixtures/build_boundaries/run/provider_export/build.omg");
    let source = include_str!("../../fixtures/build_boundaries/run/provider_export/main.omg");
    let interface =
        include_str!("../../fixtures/build_boundaries/run/provider_export/interface/build.omg");
    let service =
        include_str!("../../fixtures/build_boundaries/run/provider_export/interface/main.omg");
    let stage = |supplier: &str| {
        project::stage(
            "independent-export",
            &[
                ("build.omg", build),
                ("main.omg", supplier),
                ("interface/build.omg", interface),
                ("interface/main.omg", service),
            ],
        )
    };
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
    ];
    let valid = stage(source);
    let (approved, report) = project::status(&project::omega(valid.path(), &update));
    assert!(approved, "{report}");

    // The source-only gate does not exercise retained package evidence.
    // Read it back and distinguish the export from a static provider slot.
    let audit = project::omega(
        valid.path(),
        &[
            "packages",
            "audit",
            "--details",
            "--target",
            "windows_x86_64",
        ],
    );
    assert!(
        audit.status.success(),
        "{}",
        String::from_utf8_lossy(&audit.stderr)
    );
    let details = String::from_utf8(audit.stdout).unwrap();
    assert!(details.contains(r#"provider-export "provider_export"::"main.omg::Writer" schema "output_api"::"main.omg::Output""#), "{details}");
    assert!(
        details.contains(r#""Output::value" -> "provider_export"::"main.omg::Writer::value""#),
        "{details}"
    );
    assert!(!details.contains("provider-plan "), "{details}");

    let missing = stage(&source.replace("machine value", "machine other"));
    let (approved, report) = project::status(&project::omega(missing.path(), &update));
    assert!(!approved, "{report}");
    assert!(report.contains("ContractMismatch"), "{report}");
}
