// End-to-end CLI checks that dependency provider defaults and library layouts are demanded and validated only for targets that actually select them.

use super::{project, support};

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};

fn repository() -> PathBuf {
    support::repository_root().to_path_buf()
}

fn omega(arguments: &[&str], directory: &Path) -> String {
    let output = project::omega(directory, arguments);
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn fixture() -> PathBuf {
    repository().join(
        "source-rust/application/tests/fixtures/providers/pass/default_provider_layout_demand_exit",
    )
}

/// A copy of the kept program whose Build keeps every kit default, with `main`
/// as its entry source.
fn default_only(name: &str, main_source: &str) -> TemporaryDirectory {
    let kit = repository()
        .join("source-rust/application/tests/fixtures/packages/layout-default-kit")
        .canonicalize()
        .expect("kit package");
    let build = std::fs::read_to_string(fixture().join("build.omg")).expect("kept Build");
    // The path becomes an Omega string literal, where a backslash starts an
    // escape. A Windows path needs each separator doubled.
    let location = kit
        .to_str()
        .expect("UTF-8 repository path")
        .replace('\\', "\\\\");
    let defaults = build
        .replace("../../../packages/layout-default-kit", &location)
        .lines()
        .filter(|line| !line.contains("select_provider") && !line.contains("Windows takes"))
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(defaults, build);
    project::stage(name, &[("build.omg", &defaults), ("main.omg", main_source)])
}

fn assert_runs_when_interpreted_and_built(root: &std::path::Path) {
    for command in ["run", "build"] {
        let result = project::observe(root, &[command, "build.omg"]);
        assert!(result.status.success(), "{result:?}");
    }
}

// `layout-default-kit` declares a Windows default for `Measure` whose
// `Overlapping` record places both fields at offset 0. Per
// `wiki/spec/layouts/plans.md` ("Layout demand and validation"), that layout
// must be demanded only when a target actually chooses the default — the kept
// fixture overrides Windows, so other targets lay out `PairMeasure` instead.
#[test]
fn a_chosen_dependency_default_is_laid_out_for_its_target_and_runs() {
    assert_runs_when_interpreted_and_built(&fixture());
}

#[test]
fn an_unchosen_dependency_default_is_never_laid_out() {
    let root = default_only(
        "unreached",
        "use {layout_default_kit}/main/layouts.omg;\n\nmachine main() {\n}\n",
    );
    assert_runs_when_interpreted_and_built(root.path());
}

#[test]
fn a_chosen_dependency_default_with_an_invalid_layout_is_refused() {
    let main_source = std::fs::read_to_string(fixture().join("main.omg")).expect("kept program");
    let root = default_only("reached", &main_source);
    // The authored Windows row must be valid even when the requested output is Linux.
    let (accepted, diagnostic) = project::status(&project::omega(
        root.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(!accepted, "the Windows provider has overlapping fields");
    assert!(
        diagnostic.contains(
            "layout policy for `Overlapping` on `windows_x86_64`: layout placements of field keys 1 and 2 overlap"
        ),
        "{diagnostic}"
    );
}

#[test]
fn an_inspected_helper_proves_the_target_providers_storage_recast() {
    // The Linux implementation decodes stat through a borrowed layout view.
    // The empty entry never calls metadata, but the helper still needs proof.
    let main_source = r#"use {system}/filesystem/filesystem.omg as fs;
use {omega}/language/core/authority/filesystem_authority.omg as auth;
machine entry_start() {}
machine unused() blocks? reaches |auth|::FilesystemMetadataQuery {
    _ = blocks? |fs|::Filesystem::metadata(|fs|::File { handle: 0 });
}
public boundary trait Reading { machine value() -> i32 reaches none; }
public ConstantReading satisfies Reading { machine value() -> i32 { 7 } }
"#;
    for (product, binding) in [
        (
            "Application",
            "Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);",
        ),
        (
            "Package",
            "Build::select_provider::<|app|::Reading, |app|::ConstantReading>(builder, linux_x86_64);",
        ),
    ] {
        let build = format!(
            r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/filesystem_authority.omg as auth;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::{product} {{ name: "inspected" }};
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let services: [BoundaryServiceReference; 1] = [Build::service::<|auth|::FilesystemMetadataQuery>(builder)];
    _ = |dependency|::add(builder, system, @services[..]);
    {binding}
}}
"#
        );
        let root = project::stage(
            "inspected-provider-recast",
            &[("build.omg", &build), ("main.omg", main_source)],
        );
        let (accepted, report) = project::status(&project::omega(
            root.path(),
            &["--check", "--target", "linux_x86_64", "build.omg"],
        ));
        assert!(accepted, "{product}: {report}");

        // close shares the dependency provider with metadata. Its body
        // never decodes stat, so the deferred view must stay out of Psi.
        if product == "Package" {
            let close = main_source.replace("Filesystem::metadata", "Filesystem::close");
            std::fs::write(root.path().join("main.omg"), close).unwrap();
            let (accepted, report) = project::status(&project::omega(
                root.path(),
                &["--check", "--target", "linux_x86_64", "build.omg"],
            ));
            assert!(accepted, "{report}");
        }
    }
}

#[test]
fn a_selected_provider_method_uses_only_the_layout_for_its_called_arguments() {
    let sample = repository()
        .join("samples/spec/layouts/fixed_layout_storage/compositions/semantic_only_policy");
    let build = std::fs::read_to_string(sample.join("build.omg")).unwrap();
    let source = std::fs::read_to_string(sample.join("main.omg")).unwrap();
    // The second field ends at byte 16. Argument 11 leaves only eight bytes.
    let source = source.replace("true -> 24u64", "true -> 8u64");
    let unused = "machine unused() -> u64 reaches ReadValue { ReadValue::read::<11u64>() }";
    let source = format!("{source}\n{unused}\n");
    let root = project::stage(
        "called-provider-layout",
        &[("build.omg", &build), ("main.omg", &source)],
    );
    let run = || {
        project::omega(
            root.path(),
            &["run", "--target", "linux_x86_64", "build.omg"],
        )
    };
    let (accepted, report) = project::status(&run());
    assert!(accepted, "{report}");

    let reached = source.replace("ReadValue::read::<7u64>()", "ReadValue::read::<11u64>()");
    std::fs::write(root.path().join("main.omg"), reached).unwrap();
    let (accepted, report) = project::status(&run());
    assert!(
        !accepted && report.contains("extends past the fixed storage size"),
        "{report}"
    );
}

/// Saves `module` and reopens the saved bytes. Encoding trusts its producer;
/// the reader is the boundary that validates a program it did not produce,
/// so an altered table has to be refused there.
fn reopen(
    module: terminal_psi::TerminalModule,
) -> Result<terminal_codec::ClosedTerminalModule, terminal_codec::CodecError> {
    let saved = terminal_codec::ClosedTerminalModule::new(module)?;
    terminal_codec::ClosedTerminalModule::from_semantic_bytes(saved.semantic_bytes())
}

#[test]
fn an_entryless_library_demands_only_the_selected_targets_layouts() {
    let root = project::stage(
        "entryless-layout-demand",
        &[(
            "build.omg",
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "layout_reach" };
        Build::select_provider::<|app|::Reading, |app|::ConstantReading>(builder, cross_platform_cli);
    }"#,
        )],
    );

    // The portable CLI profile has no C record geometry. Its selected provider can still return
    // a constant while an unrelated declaration in the same library mentions CLayout.
    for (formal, representation, refusal) in [
        ("", "|c_layout|::CLayout<Packet>", None),
        (
            "pair: @PacketPair",
            "|c_layout|::CLayout<Packet>",
            Some(
                "layout policy for `Packet` on `cross_platform_cli`: target has no complete layout facts",
            ),
        ),
        (
            "",
            "|layout|::LayoutStorage<Packet, |c_layout|::CAbiPolicy<OtherPacket>>",
            Some(
                "implementation `CAbiPolicy<OtherPacket>` supplies `Layout<OtherPacket>` but this parameter requires `Layout<Packet>`",
            ),
        ),
    ] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/c_layout.omg;
use {{omega}}/language/core/memory/layout.omg;
            public data Packet [copy] {{ a: i64; b: i64; }}
            public data OtherPacket [copy] {{ a: i64; b: i64; }}
            public data PacketPair = [{representation}; 2];
            public machine accepts_pair(pair: @PacketPair) reaches none {{}}
            public boundary trait Reading {{
                machine value({formal}) -> i32 reaches none;
            }}
            public ConstantReading satisfies Reading {{
                machine value({formal}) -> i32 reaches none {{ 7 }}
            }}"#
        );
        std::fs::write(root.path().join("main.omg"), source).unwrap();
        let output = project::omega(
            root.path(),
            &[
                "--emit-psi",
                "library.psi",
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), refusal.is_none(), "{stderr}");
        if let Some(reason) = refusal {
            assert!(stderr.contains(reason), "{stderr}");
            assert!(!stderr.contains("defect of the checker"), "{stderr}");
        } else {
            let bytes = std::fs::read(root.path().join("library.psi")).unwrap();
            let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
            let module = saved.semantic_module();
            let [pending] = module.layouts.target_layout_applications.as_slice() else {
                panic!("one unapplied CLayout for Packet");
            };
            assert!(pending.target_inputs.is_empty());
            assert!(pending.realizations.is_empty());
            assert_ne!(pending.record, pending.schema);
            let record = module.structural_type(pending.record).unwrap();
            assert!(
                matches!(record.shape, terminal_psi::StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::TargetLayout(id), ..
            } if id == pending.id)
            );

            // The original publication reopens; each altered copy below differs
            // from it in one table only.
            reopen(module.clone()).expect("the published library reopens");

            let mut wrong_policy = module.clone();
            assert_ne!(pending.policy_identity, pending.plan_identity);
            wrong_policy.layouts.target_layout_applications[0].policy_identity =
                pending.plan_identity;
            let error = reopen(wrong_policy).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("native layout changed its selected semantic policy"),
                "{error}"
            );

            // Even without target placements, the logical fields must match
            // their source schema. Reopening a mismatched carrier must fail.
            let mut altered = module.clone();
            let schema = altered
                .types
                .structural_types
                .iter_mut()
                .find(|declaration| declaration.id == pending.schema)
                .unwrap();
            let terminal_psi::StructuralTypeShape::Record { fields, .. } = &mut schema.shape else {
                panic!("Packet has a record schema");
            };
            fields[0].field_type =
                terminal_psi::StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::Boolean);
            let error = reopen(altered).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("layout record differs from its semantic field schema"),
                "{error}"
            );
        }
    }
}

#[test]
fn an_unreached_layout_constant_keeps_its_initializer_without_target_geometry() {
    use terminal_psi::{LayoutMeasurement, ScalarApplication};
    let root = project::stage(
        "entryless-layout-constant",
        &[
            (
                "build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "observed_packet" };
    }"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/memory/c_layout.omg;
        public data Packet [copy] { first: u8; second: u64; last: u16; }
        public const BYTES: u64 = size_of::<|c_layout|::CLayout<Packet>>();
        public machine packet_bytes() -> u64 reaches none { BYTES }
        machine extent() -> u64 reaches none { size_of::<|c_layout|::CLayout<Packet>>() }
        public data Envelope [copy] { bytes: [u8; extent()]; }
        public machine read(packet: @Envelope) -> u64 reaches none { 0u64 }"#,
            ),
        ],
    );
    let report = omega(
        &[
            "--emit-psi",
            "library.psi",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
        root.path(),
    );
    let bytes =
        std::fs::read(root.path().join("library.psi")).unwrap_or_else(|_| panic!("{report}"));
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = saved.semantic_module();
    let [pending] = module.layouts.target_layout_applications.as_slice() else {
        panic!("one authored layout for Packet");
    };
    assert!(pending.target_inputs.is_empty() && pending.realizations.is_empty());
    let applications = &module.scalars.scalar_applications;
    assert!(module.operations().any(|operation| matches!(operation.kind,
        terminal_psi::OperationKind::ReadScalarApplication { application }
            if matches!(applications.declaration(application), Some(ScalarApplication::Evaluate { .. })))));
    assert!(module.types.structural_types.iter().any(|record| matches!(
        &record.shape,
        terminal_psi::StructuralTypeShape::FixedArray { length: terminal_psi::ArrayExtent::Application(extent), .. }
            if matches!(applications.declaration(*extent), Some(ScalarApplication::Evaluate { .. }))
    )), "the array's own extent retains its checked evaluation");
    let recipes = applications.declarations();
    assert!(
        recipes
            .iter()
            .any(|row| matches!(row, ScalarApplication::Evaluate { .. }))
    );
    assert!(recipes.iter().any(|row| matches!(row,
        ScalarApplication::LayoutObservation { subject, measurement: LayoutMeasurement::Size, .. }
            if *subject == pending.record)));
}
