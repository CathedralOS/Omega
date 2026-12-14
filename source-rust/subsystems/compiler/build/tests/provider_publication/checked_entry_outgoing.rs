//! Read-only in-memory outgoing-operations queries on a checked Product.
//!
//! Exercises:
//! 1. Separate public and maintenance entries (plus complete empty bound and
//!    native emission from the exact same checked Product).
//! 2. A reachable callback (vs. dormant callback and unresolved formal callback).
//! 3. A replaceable provider (`CompositionMode::Independent`) accounting for
//!    the full replacement contract ceiling even when the selected body is pure.
//! 4. An opaque external call (`FunctionFieldBinding`) returning its admitted
//!    contract, assumptions, and incomplete coverage.

use project_build::{CheckedEntry, OutgoingCoverage, OutgoingOperationBinding};
use target::TargetProfile;

fn check_single_project(
    name: &str,
    build_source: &str,
    main_source: &str,
    target: TargetProfile,
) -> project_build::CheckedProduct {
    let dir =
        platform_custody::temporary_directory::TemporaryDirectory::create(name, false).unwrap();
    let build_path = dir.path().join("build.omg");
    std::fs::write(&build_path, build_source).unwrap();
    std::fs::write(dir.path().join("main.omg"), main_source).unwrap();
    let (returned, inputs) = super::run_project_build(&build_path, &[target]);
    let product = returned.open_product(Some(&inputs)).unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let mut timings = source_compiler::CompileTimings::default();
    stage
        .check_targets(&[target], None, &mut timings)
        .unwrap_or_else(|errors| panic!("checking `{name}` failed: {errors:?}"))
}

#[test]
fn separate_public_and_maintenance_entries_keep_their_own_outgoing_bounds() {
    let target = TargetProfile::LinuxX64;
    let checked = check_single_project(
        "checked-entry-public-maintenance",
        r#"use main.omg as app;
machine build(b: @mutable BuildPlan) {
    b.product = BuildProduct::Application { name: "service_app" };
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::PublicOutput, |app|::FixedPublicOutput>(b, linux_x86_64);
    Build::select_provider::<|app|::MaintenanceAdmin, |app|::FixedMaintenanceAdmin>(b, linux_x86_64);
}"#,
        r#"use {omega}/language/core/authority/network_authority.omg as net;
use {omega}/language/core/authority/process_authority.omg as process;

public boundary trait PublicOutput {
    machine emit() reaches |process|::StandardOutput;
}

public FixedPublicOutput satisfies PublicOutput {
    machine emit() reaches |process|::StandardOutput {}
}

public boundary trait MaintenanceAdmin {
    machine reset() reaches |net|::NetworkSend;
}

public FixedMaintenanceAdmin satisfies MaintenanceAdmin {
    machine reset() reaches |net|::NetworkSend {}
}

public machine pure_health() -> u64 reaches none { 42u64 }

public machine public_handler() reaches |process|::StandardOutput {
    PublicOutput::emit();
}

public machine maintenance_reset() reaches |net|::NetworkSend {
    MaintenanceAdmin::reset();
}

machine main() reaches |process|::StandardOutput {
    public_handler();
}"#,
        target,
    );

    // Pure entry establishes a complete empty bound.
    let health = checked
        .outgoing_operations(target, CheckedEntry::Named("pure_health"))
        .unwrap();
    assert!(health.is_complete_empty(), "{health:#?}");

    // Public handler sees PublicOutput::emit + StandardOutput/Process, never MaintenanceAdmin.
    let public = checked
        .outgoing_operations(target, CheckedEntry::Named("public_handler"))
        .unwrap();
    assert!(public.is_complete(), "{public:#?}");
    assert!(!public.is_complete_empty(), "{public:#?}");
    assert!(
        public
            .operations
            .iter()
            .any(|op| op.boundary_identity.contains("PublicOutput::emit")
                && matches!(op.binding, OutgoingOperationBinding::SelectedLocal { .. })),
        "{public:#?}"
    );
    assert!(
        !public
            .operations
            .iter()
            .any(|op| op.boundary_identity.contains("MaintenanceAdmin")),
        "{public:#?}"
    );
    assert!(
        public.services.iter().any(|s| s.contains("StandardOutput")),
        "{public:#?}"
    );
    assert!(
        !public.services.iter().any(|s| s.contains("NetworkSend")),
        "{public:#?}"
    );

    // Maintenance entry sees MaintenanceAdmin::reset + NetworkSend/Network, never PublicOutput.
    let maintenance = checked
        .outgoing_operations(target, CheckedEntry::Named("maintenance_reset"))
        .unwrap();
    assert!(maintenance.is_complete(), "{maintenance:#?}");
    assert!(
        maintenance
            .operations
            .iter()
            .any(|op| op.boundary_identity.contains("MaintenanceAdmin::reset")),
        "{maintenance:#?}"
    );
    assert!(
        !maintenance
            .operations
            .iter()
            .any(|op| op.boundary_identity.contains("PublicOutput")),
        "{maintenance:#?}"
    );
    assert!(
        maintenance
            .services
            .iter()
            .any(|s| s.contains("NetworkSend")),
        "{maintenance:#?}"
    );
    assert!(
        maintenance
            .services
            .iter()
            .any(|s| s.contains("path\\(Network\\)")),
        "{maintenance:#?}"
    );

    // ProductRoot matches main -> public_handler and excludes maintenance_reset.
    let root = checked
        .outgoing_operations(target, CheckedEntry::ProductRoot)
        .unwrap();
    assert!(root.is_complete(), "{root:#?}");
    assert_eq!(root.operations, public.operations);
    assert_eq!(root.services, public.services);

    // Negative twin: querying an absent entry fails explicitly.
    let missing = checked.outgoing_operations(target, CheckedEntry::Named("does_not_exist"));
    assert!(missing.is_err(), "absent entry must be rejected");

    // Native emission proceeds from the exact same checked Product without re-running Build.
    let native = checked
        .into_native_program(target)
        .unwrap()
        .emit(&[], &Default::default())
        .unwrap();
    let (artifact, _) = native.image.parts();
    assert!(matches!(
        artifact,
        native_artifact::RequestedNativeArtifact::Direct(_)
            | native_artifact::RequestedNativeArtifact::DynamicElf(_)
    ));
}

#[test]
fn reachable_callback_contributes_its_outgoing_operations_while_dormant_does_not() {
    let target = TargetProfile::LinuxX64;
    let checked = check_single_project(
        "checked-entry-callbacks",
        r#"use main.omg as app;
machine build(b: @mutable BuildPlan) {
    b.product = BuildProduct::Application { name: "callback_app" };
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::AlertSink, |app|::FixedAlertSink>(b, linux_x86_64);
    Build::select_provider::<|app|::AuditSink, |app|::FixedAuditSink>(b, linux_x86_64);
}"#,
        r#"use {omega}/language/core/authority/network_authority.omg as net;
use {omega}/language/core/authority/process_authority.omg as process;

public boundary trait AlertSink {
    machine alert() reaches |net|::NetworkSend;
}

public FixedAlertSink satisfies AlertSink {
    machine alert() reaches |net|::NetworkSend {}
}

public boundary trait AuditSink {
    machine record() reaches |process|::StandardOutput;
}

public FixedAuditSink satisfies AuditSink {
    machine record() reaches |process|::StandardOutput {}
}

data AlertCallback = machine() reaches |net|::NetworkSend;
data AuditCallback = machine() reaches |process|::StandardOutput;

machine emit_alert() reaches |net|::NetworkSend {
    AlertSink::alert();
}

machine emit_audit() reaches |process|::StandardOutput {
    AuditSink::record();
}

machine invoke_alert(cb: AlertCallback) invokes cb reaches |net|::NetworkSend {
    cb();
}

machine ignore_audit(cb: AuditCallback) reaches none {
    let _: AuditCallback = cb;
}

public machine with_active_callback() reaches |net|::NetworkSend {
    invoke_alert(emit_alert);
}

public machine with_dormant_callback() reaches none {
    ignore_audit(emit_audit);
}

public machine with_unknown_callback(cb: AlertCallback)
invokes cb
reaches |net|::NetworkSend
 {
    cb();
}

machine main() reaches |net|::NetworkSend {
    with_active_callback();
}"#,
        target,
    );

    let active = checked
        .outgoing_operations(target, CheckedEntry::Named("with_active_callback"))
        .unwrap();
    assert!(active.is_complete(), "{active:#?}");
    assert!(
        active
            .operations
            .iter()
            .any(|op| op.boundary_identity.contains("AlertSink::alert")),
        "{active:#?}"
    );
    assert!(
        active.services.iter().any(|s| s.contains("NetworkSend")),
        "{active:#?}"
    );
    assert!(
        !active
            .operations
            .iter()
            .any(|op| op.boundary_identity.contains("AuditSink::record")),
        "{active:#?}"
    );

    let dormant = checked
        .outgoing_operations(target, CheckedEntry::Named("with_dormant_callback"))
        .unwrap();
    assert!(dormant.is_complete_empty(), "{dormant:#?}");

    // Negative twin: an entry whose callback arrives as an unresolved formal
    // parameter reports incomplete coverage rather than a complete empty bound.
    let unknown = checked
        .outgoing_operations(target, CheckedEntry::Named("with_unknown_callback"))
        .unwrap();
    assert!(!unknown.is_complete(), "{unknown:#?}");
    assert!(!unknown.is_complete_empty(), "{unknown:#?}");
    let OutgoingCoverage::Incomplete(gaps) = &unknown.coverage else {
        panic!("expected incomplete coverage for unresolved callback parameter");
    };
    assert!(
        gaps.iter()
            .any(|gap| gap.reason.contains("unresolved formal parameter")),
        "{gaps:#?}"
    );
}

#[test]
fn replaceable_provider_accounts_for_replacement_contract_ceiling() {
    let target = TargetProfile::LinuxX64;

    // 1. Build an independent supplier whose current implementation is pure
    //    while its boundary contract permits NetworkSend.
    let supplier_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
        "checked-entry-replaceable-supplier",
        false,
    )
    .unwrap();
    let supplier_build = supplier_dir.path().join("build.omg");
    std::fs::write(
        &supplier_build,
        r#"machine build(b: @mutable BuildPlan) {
    b.product = BuildProduct::Package { name: "preview_pkg" };
}"#,
    )
    .unwrap();
    std::fs::write(
        supplier_dir.path().join("main.omg"),
        r#"use {omega}/language/core/authority/network_authority.omg as net;

public boundary trait Preview {
    machine render() reaches |net|::NetworkSend;
}

public QuietPreview satisfies Preview {
    machine render() reaches none {}
}"#,
    )
    .unwrap();

    // Ensure the bundled toolchain library root is configured before opening
    // the multi-package project through `package_manager`.
    let _ = package_compilation::toolchain_library::configure(
        &super::fixture_repository::root().join("source/library"),
    );

    // 2. Build a consumer application selecting QuietPreview as Independent (replaceable).
    let app_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
        "checked-entry-replaceable-app",
        false,
    )
    .unwrap();
    let app_build = app_dir.path().join("build.omg");
    std::fs::write(
        &app_build,
        format!(
            r#"use {{omega}}/build/dependency.omg as dep;
use {{omega}}/language/core/authority/network_authority.omg as net;
use {{preview_pkg}}/main.omg as preview;
use main.omg as app;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Application {{ name: "replaceable_app" }};
    let desc: DependencyDescription = |dep|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|net|::NetworkSend>(b)];
    _ = |dep|::add(b, desc, @allowed[..]);
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|preview|::Preview, |preview|::QuietPreview>(b, linux_x86_64, CompositionMode::Independent);
}}"#,
            supplier_dir.path().display().to_string().replace('\\', "/")
        ),
    )
    .unwrap();
    std::fs::write(
        app_dir.path().join("main.omg"),
        r#"use {omega}/language/core/authority/network_authority.omg as net;
use {preview_pkg}/main.omg as preview;

public machine pure_health() -> u64 reaches none { 7u64 }

public machine show_preview() reaches |preview|::Preview + |net|::NetworkSend {
    |preview|::Preview::render();
}

machine main() reaches |preview|::Preview + |net|::NetworkSend {
    show_preview();
}"#,
    )
    .unwrap();

    let build_out = app_dir.path().join(".omega-build");
    let product =
        package_manager::project::open_product(&app_build, target, true, &build_out, None)
            .unwrap_or_else(|err| panic!("opening replaceable app failed: {err:?}"));
    let stage = product.product_stage(&[target]).unwrap();
    let mut timings = source_compiler::CompileTimings::default();
    let checked = stage
        .check_targets(&[target], None, &mut timings)
        .unwrap_or_else(|errors| panic!("checking replaceable app failed: {errors:?}"));

    // Querying show_preview accounts for the replacement contract's NetworkSend ceiling
    // even though QuietPreview's current implementation reaches none.
    let preview = checked
        .outgoing_operations(target, CheckedEntry::Named("show_preview"))
        .unwrap();
    assert!(preview.is_complete(), "{preview:#?}");
    assert!(
        preview.operations.iter().any(|op| {
            op.boundary_identity.contains("Preview::render")
                && matches!(
                    &op.binding,
                    OutgoingOperationBinding::Replaceable {
                        replacement_ceiling,
                        ..
                    } if replacement_ceiling.iter().any(|s| s.contains("NetworkSend"))
                )
        }),
        "{preview:#?}"
    );
    assert!(
        preview.services.iter().any(|s| s.contains("NetworkSend")),
        "{preview:#?}"
    );
    assert!(
        preview
            .assumptions
            .iter()
            .any(|a| a.detail.contains("replaceable provider")),
        "{preview:#?}"
    );

    // Negative twin: pure_health does not reach the replaceable provider.
    let health = checked
        .outgoing_operations(target, CheckedEntry::Named("pure_health"))
        .unwrap();
    assert!(health.is_complete_empty(), "{health:#?}");
}

#[test]
fn opaque_external_call_returns_admitted_contract_and_incomplete_coverage() {
    let target = TargetProfile::LinuxX64;
    let checked = check_single_project(
        "checked-entry-opaque-external",
        r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/types/reflect.omg as reflect;
machine build<'selection>(b: @mutable BuildPlan) {
    b.product = BuildProduct::Application { name: "opaque_app" };
    let binding: |native|::FunctionFieldBinding<'selection> = |native|::FunctionFieldBinding {
        table: |reflect|::parameter(|app|::Firmware::write::table),
        field: |reflect|::field(|app|::Protocol::output),
    };
    Build::bind_native::<|app|::Firmware::write>(b, linux_x86_64, binding);
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
}"#,
        r#"use {omega}/language/core/authority/process_authority.omg as process;

public data Protocol { output: address; }

public boundary trait Firmware {
    machine write(table: @Protocol) reaches |process|::StandardOutput;
}

public machine pure_entry() -> u64 reaches none { 1u64 }

public machine call_firmware(table: @Protocol) reaches |process|::StandardOutput {
    Firmware::write(table);
}

machine main() reaches |process|::StandardOutput {
    let dummy: u8 = 0u8;
    let protocol: Protocol = Protocol { output: address_of(@dummy) };
    call_firmware(@protocol);
}"#,
        target,
    );

    // Opaque external call returns the known operation, its admitted contract
    // service authority, the assumption it depends on, and Incomplete coverage.
    let opaque = checked
        .outgoing_operations(target, CheckedEntry::Named("call_firmware"))
        .unwrap();
    assert!(!opaque.is_complete(), "{opaque:#?}");
    assert!(!opaque.is_complete_empty(), "{opaque:#?}");
    assert!(
        opaque.operations.iter().any(|op| {
            op.boundary_identity.contains("Firmware::write")
                && matches!(op.binding, OutgoingOperationBinding::OpaqueExternal { .. })
        }),
        "{opaque:#?}"
    );
    assert!(
        opaque.services.iter().any(|s| s.contains("StandardOutput")),
        "{opaque:#?}"
    );
    assert!(
        opaque
            .assumptions
            .iter()
            .any(|a| a.detail.contains("admitted boundary contract")),
        "{opaque:#?}"
    );
    let OutgoingCoverage::Incomplete(gaps) = &opaque.coverage else {
        panic!("expected incomplete coverage for opaque external call");
    };
    assert!(
        gaps.iter().any(|gap| gap.target.contains("Firmware::write")
            && gap
                .reason
                .contains("cannot be verified beyond its admitted boundary contract")),
        "{gaps:#?}"
    );

    // Negative twin: pure_entry (and ProductRoot) does not reach the opaque call
    // and retains a complete empty bound.
    let pure = checked
        .outgoing_operations(target, CheckedEntry::Named("pure_entry"))
        .unwrap();
    assert!(pure.is_complete_empty(), "{pure:#?}");
}

#[test]
fn transitive_dependency_deferred_service_ceiling_is_resolved_on_middle_edge() {
    let target = TargetProfile::LinuxX64;
    let _ = package_compilation::toolchain_library::configure(
        &super::fixture_repository::root().join("source/library"),
    );

    // 1. Leaf package defines a custom boundary service and a replaceable
    //    boundary operation whose contract reaches that service.
    let leaf_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
        "transitive-deferred-service-leaf",
        false,
    )
    .unwrap();
    std::fs::write(
        leaf_dir.path().join("build.omg"),
        r#"use main.omg as leaf;
machine build(b: @mutable BuildPlan) {
    b.product = BuildProduct::Package { name: "leaf_pkg" };
    Build::select_provider::<|leaf|::LeafOp, |leaf|::LeafImpl>(b, linux_x86_64);
}"#,
    )
    .unwrap();
    std::fs::write(
        leaf_dir.path().join("main.omg"),
        r#"public boundary trait LeafService {}

public boundary trait LeafOp {
    machine ping() reaches LeafService;
}

public LeafImpl satisfies LeafOp {
    machine ping() reaches none {}
}

public machine invoke_leaf() reaches LeafOp + LeafService {
    LeafOp::ping();
}"#,
    )
    .unwrap();

    let run_case = |mid_grants_service: bool| {
        let mid_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
            if mid_grants_service {
                "transitive-deferred-service-mid-allow"
            } else {
                "transitive-deferred-service-mid-deny"
            },
            false,
        )
        .unwrap();
        let mid_allowed = if mid_grants_service {
            r#"let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|leaf|::LeafOp>(b),
        Build::service::<|leaf|::LeafService>(b)
    ];"#
        } else {
            r#"let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|leaf|::LeafOp>(b)
    ];"#
        };
        std::fs::write(
            mid_dir.path().join("build.omg"),
            format!(
                r#"use {{omega}}/build/dependency.omg as dep;
use {{leaf_pkg}}/main.omg as leaf;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Package {{ name: "mid_pkg" }};
    let leaf_desc: DependencyDescription = |dep|::from_source(Source::Path {{ location: "{}" }});
    {mid_allowed}
    _ = |dep|::add(b, leaf_desc, @allowed[..]);
}}"#,
                leaf_dir.path().display().to_string().replace('\\', "/")
            ),
        )
        .unwrap();
        std::fs::write(
            mid_dir.path().join("main.omg"),
            r#"use {leaf_pkg}/main.omg as leaf;

public machine forward() reaches |leaf|::LeafOp + |leaf|::LeafService {
    |leaf|::invoke_leaf();
}"#,
        )
        .unwrap();

        let app_dir = platform_custody::temporary_directory::TemporaryDirectory::create(
            if mid_grants_service {
                "transitive-deferred-service-app-allow"
            } else {
                "transitive-deferred-service-app-deny"
            },
            false,
        )
        .unwrap();
        let app_build = app_dir.path().join("build.omg");
        std::fs::write(
            &app_build,
            format!(
                r#"use {{omega}}/build/dependency.omg as dep;
use {{leaf_pkg}}/main.omg as leaf;
use main.omg as app;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Application {{ name: "transitive_deferred_app" }};
    let leaf_desc: DependencyDescription = |dep|::from_source(Source::Path {{ location: "{}" }});
    _ = |dep|::add(b, leaf_desc);
    let mid_desc: DependencyDescription = |dep|::from_source(Source::Path {{ location: "{}" }});
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|leaf|::LeafOp>(b),
        Build::service::<|leaf|::LeafService>(b)
    ];
    _ = |dep|::add(b, mid_desc, @allowed[..]);
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
}}"#,
                leaf_dir.path().display().to_string().replace('\\', "/"),
                mid_dir.path().display().to_string().replace('\\', "/")
            ),
        )
        .unwrap();
        std::fs::write(
            app_dir.path().join("main.omg"),
            r#"use {leaf_pkg}/main.omg as leaf;
use {mid_pkg}/main.omg as mid;

machine main() reaches |leaf|::LeafOp + |leaf|::LeafService {
    |mid|::forward();
}"#,
        )
        .unwrap();

        let build_out = app_dir.path().join(".omega-build");
        let product =
            package_manager::project::open_product(&app_build, target, true, &build_out, None)
                .unwrap_or_else(|err| panic!("opening app failed: {err:?}"));
        let stage = product.product_stage(&[target]).unwrap();
        let mut timings = source_compiler::CompileTimings::default();
        stage.check(target, &mut timings)
    };

    // Positive twin: mid grants LeafOp + LeafService via deferred Build::service
    // references on the mid -> leaf edge; the whole app passes checking.
    run_case(true).unwrap_or_else(|errors| {
        panic!("expected transitive deferred service ceiling to pass, got: {errors:#?}")
    });

    // Negative twin: mid omits LeafService from its mid -> leaf ceiling;
    // checking must refuse the reach ceiling violation on that edge.
    let errors = run_case(false).expect_err("expected mid -> leaf reach ceiling refusal");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("LeafService") && rendered.contains("reach ceiling"),
        "expected reach ceiling diagnostic mentioning LeafService, got: {rendered}"
    );
}

