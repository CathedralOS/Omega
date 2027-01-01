// End-to-end integration tests for directional wire compatibility
// (`wiki/spec/build/configuration.md#directional-wire-compatibility`) and
// pre-failure `<build_dir>/04_wire_protocols.txt` publication.

use super::project;
use omega::build::{BuiltProject, ProjectBuildFailure, ProjectBuildRequest, build_project};
use std::fs;
use target::TargetProfile;

const WIRE_REPORT_FILENAME: &str = "04_wire_protocols.txt";

fn build_package_project(
    scratch: &platform_custody::temporary_directory::TemporaryDirectory,
    build_dir_name: &str,
) -> Result<BuiltProject, ProjectBuildFailure> {
    let build_dir = scratch.path().join(build_dir_name);
    let request = ProjectBuildRequest::new(scratch.path().join("build.omg"))
        .target(TargetProfile::host())
        .build_dir(build_dir)
        .offline(true);
    build_project(&request)
}

#[test]
fn wire_compatibility_unexecuted_demand_passes_without_report() {
    let scratch = project::stage(
        "wire-compat-unexecuted",
        &[
            (
                "build.omg",
                r#"use schemas.omg as schemas;

machine should_check(flag: bool8) -> bool8 { flag }

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "wire_unexec" };
    match should_check(false) {
        true -> {
            Build::require_wire_compatibility::<
                |schemas|::Edge,
                |schemas|::Lineage,
                |schemas|::LocalV2,
                |schemas|::PeerV1,
                Readable,
                Writable,
                PreserveUnknown,
                Canonical,
                CompleteMigration
            >(builder);
        },
        false -> {}
    };
}
"#,
            ),
            (
                "schemas.omg",
                r#"public data Edge { tag: u8; }
public data Lineage { tag: u8; }
public data LocalV2 {
    #1 id: u64;
    #2 required_new: u32;
}
public data PeerV1 {
    #1 id: u64;
}
"#,
            ),
        ],
    );

    let outcome = build_package_project(&scratch, "out");
    assert!(
        outcome.is_ok(),
        "unexecuted Build::require_wire_compatibility must pass: {:?}",
        outcome.err()
    );
    assert!(
        !scratch
            .path()
            .join("out")
            .join(WIRE_REPORT_FILENAME)
            .exists(),
        "unexecuted wire compatibility demand must not emit 04_wire_protocols.txt"
    );
}

#[test]
fn wire_compatibility_helper_unmet_readable_fails_and_writes_report_before_failure() {
    let scratch = project::stage(
        "wire-compat-helper-unmet-readable",
        &[
            (
                "build.omg",
                r#"use schemas.omg as schemas;

machine require_channel(builder: @mutable BuildPlan) {
    Build::require_wire_compatibility::<
        |schemas|::ChannelEdge,
        |schemas|::EventLineage,
        |schemas|::LocalV2,
        |schemas|::PeerV1,
        Readable
    >(builder);
}

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "wire_helper_fail" };
    require_channel(builder);
}
"#,
            ),
            (
                "schemas.omg",
                r#"use {omega}/language/core/wire/wire.omg as wire;

public data ChannelEdge { tag: u8; }
public data EventLineage { tag: u8; }
public data Policy { tag: u8; }

public data LocalV2 {
    #1 id: u64;
    #2 required_label: u32;
}

public data PeerV1 {
    #1 id: u64;
}

public LocalProjecting satisfies |wire|::ProjectingDecode<Policy, LocalV2> {
    machine decode_projecting(bytes: @[u8]) -> |wire|::DecodeResult<LocalV2> {
        |wire|::DecodeResult::<LocalV2>::Invalid
    }
}
"#,
            ),
        ],
    );

    let failure = build_package_project(&scratch, "out")
        .expect_err("unmet Readable demand executed via helper must fail the build");
    let diagnostics = failure.format_diagnostics();
    assert!(
        diagnostics.contains("Readable") || diagnostics.contains("wire compatibility"),
        "failure diagnostics should name the unmet Readable demand: {diagnostics}"
    );

    let report_path = scratch.path().join("out").join(WIRE_REPORT_FILENAME);
    assert!(
        report_path.is_file(),
        "04_wire_protocols.txt must be written BEFORE unmet demand fails the build"
    );
    let report = fs::read_to_string(&report_path).unwrap();
    assert!(report.contains("# 04_wire_protocols.txt"), "{report}");
    assert!(report.contains("Readable [demanded] UNMET:"), "{report}");
    assert!(report.contains("Writable [omitted]"), "{report}");
    assert!(report.contains("PreserveUnknown [omitted]"), "{report}");
    assert!(report.contains("Canonical [omitted]"), "{report}");
    assert!(report.contains("CompleteMigration [omitted]"), "{report}");
}

#[test]
fn wire_compatibility_omitted_unmet_facts_pass_and_report_all_five_facts() {
    let scratch = project::stage(
        "wire-compat-omitted-unmet-facts",
        &[
            (
                "build.omg",
                r#"use schemas.omg as schemas;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "wire_omitted_ok" };
    Build::require_wire_compatibility::<
        |schemas|::ChannelEdge,
        |schemas|::EventLineage,
        |schemas|::LocalV2,
        |schemas|::PeerV1,
        Readable
    >(builder);
}
"#,
            ),
            (
                "schemas.omg",
                r#"use {omega}/language/core/types/option.omg as opt;
use {omega}/language/core/wire/wire.omg as wire;

public data ChannelEdge { tag: u8; }
public data EventLineage { tag: u8; }
public data Policy { tag: u8; }

public data LocalV2 {
    #1 id: u64;
    #2 note: |opt|::Optional<u32>;
}

public data PeerV1 {
    #1 id: u64;
    #3 extra_peer: u8;
}

public LocalProjecting satisfies |wire|::ProjectingDecode<Policy, LocalV2> {
    machine decode_projecting(bytes: @[u8]) -> |wire|::DecodeResult<LocalV2> {
        |wire|::DecodeResult::<LocalV2>::Invalid
    }
}
"#,
            ),
        ],
    );

    let outcome = build_package_project(&scratch, "out");
    assert!(
        outcome.is_ok(),
        "omitted unmet facts (Canonical/PreserveUnknown/Writable/CompleteMigration) must not fail the build: {:?}",
        outcome.err()
    );

    let report_path = scratch.path().join("out").join(WIRE_REPORT_FILENAME);
    assert!(
        report_path.is_file(),
        "04_wire_protocols.txt must be emitted for executed demands"
    );
    let report = fs::read_to_string(&report_path).unwrap();
    assert!(
        report.contains("Readable [demanded] SATISFIED:"),
        "{report}"
    );
    assert!(report.contains("Writable [omitted] UNMET:"), "{report}");
    assert!(
        report.contains("PreserveUnknown [omitted] UNMET:"),
        "{report}"
    );
    assert!(report.contains("Canonical [omitted] UNMET:"), "{report}");
    assert!(
        report.contains("CompleteMigration [omitted] UNMET:"),
        "{report}"
    );
}

#[test]
fn wire_compatibility_strict_decode_rejects_preserve_unknown_and_writes_report() {
    let scratch = project::stage(
        "wire-compat-strict-preserve-unknown",
        &[
            (
                "build.omg",
                r#"use schemas.omg as schemas;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "wire_strict_fail" };
    Build::require_wire_compatibility::<
        |schemas|::RelayEdge,
        |schemas|::RelayLineage,
        |schemas|::LocalV1,
        |schemas|::PeerV1,
        PreserveUnknown
    >(builder);
}
"#,
            ),
            (
                "schemas.omg",
                r#"use {omega}/language/core/wire/wire.omg as wire;

public data RelayEdge { tag: u8; }
public data RelayLineage { tag: u8; }
public data Policy { tag: u8; }

public data LocalV1 {
    #1 id: u64;
}

public data PeerV1 {
    #1 id: u64;
}

public LocalStrict satisfies |wire|::StrictDecode<Policy, LocalV1> {
    machine decode_strict(bytes: @[u8]) -> |wire|::DecodeResult<LocalV1> {
        |wire|::DecodeResult::<LocalV1>::Invalid
    }
}
"#,
            ),
        ],
    );

    let failure = build_package_project(&scratch, "out")
        .expect_err("StrictDecode must never satisfy PreserveUnknown");
    let diagnostics = failure.format_diagnostics();
    assert!(
        diagnostics.contains("PreserveUnknown"),
        "failure diagnostics should explain PreserveUnknown refusal: {diagnostics}"
    );

    let report_path = scratch.path().join("out").join(WIRE_REPORT_FILENAME);
    assert!(
        report_path.is_file(),
        "04_wire_protocols.txt must be written before StrictDecode PreserveUnknown failure"
    );
    let report = fs::read_to_string(&report_path).unwrap();
    assert!(
        report.contains("PreserveUnknown [demanded] UNMET:"),
        "{report}"
    );
    assert!(report.contains("Strict"), "{report}");
}

#[test]
fn wire_compatibility_multi_hop_migration_passes_and_wrong_lineage_fails() {
    let schemas = r#"use {omega}/language/core/wire/format_lineage.omg as lineage;

public data StoreEdge { tag: u8; }
public data MainLineage { tag: u8; }
public data OtherLineage { tag: u8; }

public data V1 {
    #1 id: u64;
}

public data V2 {
    #1 id: u64;
}

public data V3 {
    #1 id: u64;
}

public V1ToV2 satisfies |lineage|::FormatMigration<MainLineage, V1, V2> {
    machine migrate(old: V1, out: @mutable V2) {
        out.id = old.id;
    }
}

public V2ToV3 satisfies |lineage|::FormatMigration<MainLineage, V2, V3> {
    machine migrate(old: V2, out: @mutable V3) {
        out.id = old.id;
    }
}
"#;

    // Positive twin: 2-hop V1 -> V2 -> V3 under MainLineage passes CompleteMigration.
    let pass_scratch = project::stage(
        "wire-compat-multihop-pass",
        &[
            (
                "build.omg",
                r#"use schemas.omg as schemas;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "wire_mig_pass" };
    Build::require_wire_compatibility::<
        |schemas|::StoreEdge,
        |schemas|::MainLineage,
        |schemas|::V3,
        |schemas|::V1,
        CompleteMigration
    >(builder);
}
"#,
            ),
            ("schemas.omg", schemas),
        ],
    );
    let pass_outcome = build_package_project(&pass_scratch, "out");
    assert!(
        pass_outcome.is_ok(),
        "2-hop FormatMigration<MainLineage, V1, V2> + <MainLineage, V2, V3> must pass: {:?}",
        pass_outcome.err()
    );
    let pass_report =
        fs::read_to_string(pass_scratch.path().join("out").join(WIRE_REPORT_FILENAME)).unwrap();
    assert!(
        pass_report.contains("CompleteMigration [demanded] SATISFIED:"),
        "{pass_report}"
    );
    assert!(
        pass_report.contains("migration_route: 2-hop"),
        "{pass_report}"
    );

    // Negative twin: demanding OtherLineage fails CompleteMigration and still writes 04_wire_protocols.txt.
    let fail_scratch = project::stage(
        "wire-compat-wrong-lineage-fail",
        &[
            (
                "build.omg",
                r#"use schemas.omg as schemas;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "wire_mig_fail" };
    Build::require_wire_compatibility::<
        |schemas|::StoreEdge,
        |schemas|::OtherLineage,
        |schemas|::V3,
        |schemas|::V1,
        CompleteMigration
    >(builder);
}
"#,
            ),
            ("schemas.omg", schemas),
        ],
    );
    let failure = build_package_project(&fail_scratch, "out")
        .expect_err("wrong lineage must fail CompleteMigration");
    assert!(
        failure.format_diagnostics().contains("CompleteMigration"),
        "{}",
        failure.format_diagnostics()
    );
    let fail_report_path = fail_scratch.path().join("out").join(WIRE_REPORT_FILENAME);
    assert!(
        fail_report_path.is_file(),
        "04_wire_protocols.txt must be written before wrong-lineage CompleteMigration failure"
    );
    let fail_report = fs::read_to_string(&fail_report_path).unwrap();
    assert!(
        fail_report.contains("CompleteMigration [demanded] UNMET:"),
        "{fail_report}"
    );
}

#[test]
fn wire_compatibility_non_root_dependency_demand_fails() {
    let scratch = project::stage(
        "wire-compat-non-root-dep",
        &[
            (
                "dep/build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "dep_wire" };
}
"#,
            ),
            (
                "dep/schemas.omg",
                r#"public data Edge { tag: u8; }
public data Lineage { tag: u8; }
public data V1 { #1 id: u64; }
"#,
            ),
            (
                "dep/helper.omg",
                r#"use schemas.omg as schemas;

public machine require_wire(builder: @mutable BuildPlan) {
    Build::require_wire_compatibility::<
        |schemas|::Edge,
        |schemas|::Lineage,
        |schemas|::V1,
        |schemas|::V1,
        CompleteMigration
    >(builder);
}
"#,
            ),
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "dep" }));
    builder.product = BuildProduct::InterpretedBuild { entry: "product.omg" };
}
"#,
            ),
            (
                "product.omg",
                r#"use {dep_wire}/helper.omg as dep_helper;
use schemas.omg as schemas;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "root_pkg" };
    |dep_helper|::require_wire(builder);
}
"#,
            ),
            (
                "schemas.omg",
                r#"public data Edge { tag: u8; }
public data Lineage { tag: u8; }
public data V1 { #1 id: u64; }
"#,
            ),
        ],
    );

    let failure = build_package_project(&scratch, "out")
        .expect_err("non-root dependency calling Build::require_wire_compatibility must fail");
    let diagnostics = failure.format_diagnostics();
    assert!(
        diagnostics.contains("root Build") || diagnostics.contains("non-root dependency"),
        "expected diagnostic refusing non-root dependency wire compatibility demand: {diagnostics}"
    );
}
