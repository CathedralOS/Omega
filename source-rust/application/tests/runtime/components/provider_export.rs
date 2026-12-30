use super::project;
use component_description::{
    COMPONENT_DESCRIPTION_SCHEMA, encode_component_description_checked,
    inventory::derive_component_inventory,
    records::{ComponentDescription, DescriptionFrontier, ExportSurface},
};
use platform_custody::temporary_directory::TemporaryDirectory;
use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
use semantic_vocabulary::{BoundaryMachineId, IntegerValue};
use std::{fs, path::Path, sync::Arc};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation,
    TerminalRuntimeSupplyRequest, TerminalScalarValue,
};
use terminal_runtime::embedding::OwnedPsiProvider;
use terminal_work::WorkMeter;

fn stage_supplier_fixture(
    directory_prefix: &str,
    fixture_directory: &Path,
) -> (TemporaryDirectory, String, String) {
    let build = fs::read_to_string(fixture_directory.join("build.omg")).unwrap();
    let main_source = fs::read_to_string(fixture_directory.join("main.omg")).unwrap();
    let interface_build =
        fs::read_to_string(fixture_directory.join("interface/build.omg")).unwrap();
    let interface_source =
        fs::read_to_string(fixture_directory.join("interface/main.omg")).unwrap();
    let scratch_directory = project::stage(
        directory_prefix,
        &[
            ("build.omg", &build),
            ("main.omg", &main_source),
            ("interface/build.omg", &interface_build),
            ("interface/main.omg", &interface_source),
        ],
    );
    (scratch_directory, build, main_source)
}

fn supplier_artifact(project_root: &Path) -> CanonicalTerminalArtifact {
    project::assert_omega_succeeds(
        project_root,
        &[
            "--emit-psi",
            "supplier.psi",
            "--target",
            "windows_x86_64",
            "build.omg",
        ],
    );
    CanonicalTerminalArtifact::from_bytes(&fs::read(project_root.join("supplier.psi")).unwrap())
        .unwrap()
}

fn supplier_description(artifact: &CanonicalTerminalArtifact) -> Vec<u8> {
    let inventory = derive_component_inventory(artifact.semantic_module()).unwrap();
    encode_component_description_checked(&ComponentDescription {
        schema: COMPONENT_DESCRIPTION_SCHEMA,
        frontier: DescriptionFrontier::TerminalArtifactClosure,
        artifact_bytes: artifact.to_bytes(),
        imports: Vec::new(),
        exports: inventory
            .export_contracts
            .iter()
            .map(|contract| ExportSurface {
                identity: contract.identity.clone(),
            })
            .collect(),
        entries: inventory.entries,
        outgoing: Vec::new(),
        service_bounds: inventory.service_bounds,
        custody: inventory.custody,
        providers: Vec::new(),
        provider_closure_digest: [5; 32],
        obligations: Vec::new(),
        assumptions: Vec::new(),
        realization_identity: None,
    })
    .unwrap()
}

fn no_runtime_supplies() -> TerminalRuntimeSupplyRequest<'static> {
    TerminalRuntimeSupplyRequest {
        native_code_layouts: None,
        x86_flags: None,
        memory_ordering: None,
        entry: None,
        installation: None,
        host_imports: &[],
        external_completions: &[],
        target_machines: None,
        target_layouts: None,
    }
}

fn invoke_value(
    provider: &OwnedPsiProvider,
    receiver: &psi_authorization::AuthorizedTerminalArtifact,
    requirement: BoundaryMachineId,
) -> IntegerValue {
    let member = provider.get(receiver).unwrap().member(requirement).unwrap();
    let mut instance = member.start(TerminalInstantiation::default()).unwrap();
    match instance.invoke(&mut WorkMeter::with_budget(1000)).unwrap() {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer { value, .. },
        )) => value,
        other => panic!("exported provider did not return an integer: {other:?}"),
    }
}

fn first_action_identity(
    artifact: &CanonicalTerminalArtifact,
) -> component_description::inspection::ActionIdentity {
    let inspector =
        component_description::inspect_component(&artifact.to_bytes(), Default::default()).unwrap();
    inspector
        .export_at(0)
        .unwrap()
        .actions()
        .unwrap()
        .action_at(0)
        .unwrap()
        .identity
}

#[test]
fn supplier_export_survives_without_a_static_provider_selection() {
    let fixture = project::repository_root().join("samples/spec/build/provider_export");
    let (scratch_directory, _, _) = stage_supplier_fixture("provider-export-publication", &fixture);
    let artifact = supplier_artifact(scratch_directory.path());
    let module = artifact.semantic_module();
    assert!(module.interfaces.provider_selections.is_empty());
    let [export] = module.interfaces.provider_exports.as_slice() else {
        panic!("expected one independently published provider export");
    };
    // The schema is imported from output_api. Writer is local to the supplier.
    let schema = module.identities.text(export.schema_declaration).unwrap();
    let digest = schema
        .strip_prefix("nominal(package-owner(32:")
        .and_then(|text| text.strip_suffix("),path(Output))"))
        .unwrap_or_else(|| panic!("expected package-owned Output, got {schema}"));
    assert_eq!(digest.len(), 64);
    assert!(digest.bytes().all(|byte| byte.is_ascii_hexdigit()));
    assert_eq!(
        module.identities.text(export.provider_identity),
        Some("Writer")
    );
    let [member] = export.members.as_slice() else {
        panic!("expected one checked exported method");
    };
    let [candidate] = module.interfaces.provider_candidates.as_slice() else {
        panic!("expected one checked provider candidate");
    };
    assert_eq!(member.boundary, candidate.boundary);
    assert_eq!(member.machine, candidate.candidate);
}

#[test]
fn independent_supplier_replacement_preserves_the_old_provider_on_refusal() {
    let fixture = project::repository_root().join("samples/spec/build/provider_export");
    let (scratch_directory, _, first_source) =
        stage_supplier_fixture("owned-provider-replacement", &fixture);
    let second_source = first_source.replace("1u8", "2u8");
    assert_ne!(first_source, second_source);
    let first_artifact = supplier_artifact(scratch_directory.path());
    project::write(scratch_directory.path(), &[("main.omg", &second_source)]);
    let second_artifact = supplier_artifact(scratch_directory.path());
    let original = first_action_identity(&first_artifact);
    let replacement = first_action_identity(&second_artifact);
    assert_eq!(
        original.declared_type_signature,
        replacement.declared_type_signature
    );
    assert_ne!(original.artifact, replacement.artifact);
    assert_ne!(original, replacement);
    let first_description = supplier_description(&first_artifact);
    let second_description = supplier_description(&second_artifact);
    let trust = HostProducerTrust::accept("owned provider source test");
    let first = authorize_terminal_artifact(Arc::new(first_artifact), Some(&trust)).unwrap();
    let second = authorize_terminal_artifact(Arc::new(second_artifact), Some(&trust)).unwrap();
    let export = &first
        .artifact()
        .semantic_module()
        .interfaces
        .provider_exports[0];
    let (declaration, application, requirement) = (
        export.schema_declaration,
        export.schema_application,
        export.members[0].boundary,
    );
    let first_schema = first
        .artifact()
        .semantic_module()
        .service_schema(declaration, application)
        .unwrap();
    let second_export = &second
        .artifact()
        .semantic_module()
        .interfaces
        .provider_exports[0];
    let second_schema = second
        .artifact()
        .semantic_module()
        .service_schema(
            second_export.schema_declaration,
            second_export.schema_application,
        )
        .unwrap();
    assert_eq!(
        first_schema.surface, second_schema.surface,
        "first: {:#?}\nsecond: {:#?}",
        first_schema.surface, second_schema.surface
    );

    let installed = OwnedPsiProvider::load(
        &first,
        declaration,
        application,
        first.clone(),
        &first_description,
        no_runtime_supplies(),
    )
    .unwrap();
    assert_eq!(
        invoke_value(&installed, &first, requirement),
        IntegerValue::Unsigned(1)
    );

    assert!(
        installed
            .replace_from(
                &first,
                declaration,
                application,
                second.clone(),
                &[],
                no_runtime_supplies(),
            )
            .is_err()
    );
    assert_eq!(
        invoke_value(&installed, &first, requirement),
        IntegerValue::Unsigned(1)
    );

    let replacement = installed
        .replace_from(
            &first,
            declaration,
            application,
            second,
            &second_description,
            no_runtime_supplies(),
        )
        .unwrap();
    assert_eq!(
        invoke_value(&replacement, &first, requirement),
        IntegerValue::Unsigned(2)
    );
    installed.retire().unwrap();
    replacement.retire().unwrap();
}

#[test]
fn saved_supplier_inspection_is_bounded_and_only_lists_explicit_actions() {
    use component_description::{
        inspect_component,
        inspection::{SchemaAvailability, SchemaUnavailable},
    };
    use terminal_codec::PsiLoadLimits;
    use terminal_psi::StructuralAccess;

    let fixture = project::fixture_directory("runtime/run/provider_inspection");
    let (scratch_directory, build, _) =
        stage_supplier_fixture("bounded-provider-inspection", &fixture);
    let artifact = supplier_artifact(scratch_directory.path());
    let bytes = artifact.to_bytes();
    let limits = PsiLoadLimits {
        max_input_bytes: Some(bytes.len() as u64),
        ..Default::default()
    };
    assert!(
        inspect_component(
            &bytes,
            PsiLoadLimits {
                max_input_bytes: Some(bytes.len() as u64 - 1),
                ..limits
            }
        )
        .is_err()
    );
    assert!(
        inspect_component(
            &bytes,
            PsiLoadLimits {
                work_units: 0,
                ..limits
            }
        )
        .is_err()
    );
    assert!(inspect_component(&bytes[..bytes.len() - 1], limits).is_err());

    let inspector = inspect_component(&bytes, limits).unwrap();
    assert_eq!(inspector.export_count(), 1);
    assert!(inspector.export_at(1).is_none());
    let export = inspector.export_at(0).unwrap();
    assert_eq!(export.provider(), "Writer");
    assert!(
        inspector
            .unique_export(export.declaration(), export.application())
            .is_some()
    );
    assert!(
        inspector
            .unique_export("Output", export.application())
            .is_none()
    );
    let actions = export.actions().unwrap();
    assert_eq!(actions.action_count(), 2);
    assert!(actions.action_at(2).is_none());
    let sample = actions.action_at(0).unwrap();
    assert_eq!(sample.name, "sample");
    assert_eq!(sample.identity.artifact, artifact.manifest().identity());
    assert_eq!(sample.parameter_count(), 3);
    assert!(sample.parameter_at(3).is_none());
    let enabled = sample.parameter_at(0).unwrap();
    let reading = sample.parameter_at(1).unwrap();
    let fallback = sample.parameter_at(2).unwrap();
    assert_eq!(enabled.access, StructuralAccess::Owned);
    assert_eq!(reading.access, StructuralAccess::SharedBorrow);
    assert_eq!(fallback.access, StructuralAccess::Owned);
    assert_ne!(enabled.type_identity, fallback.type_identity);
    let result = sample.result_of().unwrap();
    assert_eq!(result.type_identity, fallback.type_identity);
    assert_eq!(
        reading.schema,
        SchemaAvailability::Unavailable(SchemaUnavailable::NotRetained)
    );
    assert_eq!(result.schema, reading.schema);
    assert_eq!(result.memberships().count(), 0);
    let effects = sample.effects_of();
    assert!(effects.reaches.is_empty() && effects.crashes.is_empty());
    assert!(!effects.may_suspend && !effects.may_block);
    let clear = actions.action_at(1).unwrap();
    assert_eq!(clear.name, "clear");
    assert!(clear.result_of().is_none());
    assert_ne!(clear.identity, sample.identity);

    let selected = build.replace(
        "Build::export_provider::<|api|::Output, |supplier|::Writer>(builder)",
        "Build::select_provider::<|api|::Output, |supplier|::Writer>(builder, windows_x86_64)",
    );
    assert_ne!(build, selected);
    project::write(scratch_directory.path(), &[("build.omg", &selected)]);
    let private = supplier_artifact(scratch_directory.path());
    assert!(
        !private
            .semantic_module()
            .interfaces
            .provider_candidates
            .is_empty()
    );
    let hidden = inspect_component(&private.to_bytes(), Default::default()).unwrap();
    assert_eq!(hidden.export_count(), 0);
    assert!(hidden.export_at(0).is_none());
}

fn read_wasm_uleb128(bytes: &[u8], cursor: &mut usize) -> u32 {
    let mut value = 0u32;
    let mut shift = 0u32;
    loop {
        let byte = bytes[*cursor];
        *cursor += 1;
        value |= u32::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return value;
        }
        shift += 7;
        assert!(shift < 35, "malformed LEB128 in wasm section");
    }
}

fn parse_wasm_imports_and_exports(wasm_bytes: &[u8]) -> (usize, Vec<(String, u8)>) {
    assert!(
        wasm_bytes.len() >= 8 && &wasm_bytes[..8] == b"\0asm\x01\0\0\0",
        "expected core Wasm module header"
    );
    let mut cursor = 8usize;
    let mut import_count = 0usize;
    let mut exports = Vec::new();
    while cursor < wasm_bytes.len() {
        let section_id = wasm_bytes[cursor];
        cursor += 1;
        let section_len = read_wasm_uleb128(wasm_bytes, &mut cursor) as usize;
        let section_end = cursor + section_len;
        if section_id == 2 {
            let mut section_cursor = cursor;
            import_count = read_wasm_uleb128(wasm_bytes, &mut section_cursor) as usize;
        } else if section_id == 7 {
            let mut section_cursor = cursor;
            let count = read_wasm_uleb128(wasm_bytes, &mut section_cursor) as usize;
            for _ in 0..count {
                let name_len = read_wasm_uleb128(wasm_bytes, &mut section_cursor) as usize;
                let name =
                    std::str::from_utf8(&wasm_bytes[section_cursor..section_cursor + name_len])
                        .expect("valid UTF-8 wasm export name")
                        .to_owned();
                section_cursor += name_len;
                let kind = wasm_bytes[section_cursor];
                section_cursor += 1;
                let _index = read_wasm_uleb128(wasm_bytes, &mut section_cursor);
                exports.push((name, kind));
            }
        }
        cursor = section_end;
    }
    (import_count, exports)
}

#[test]
fn wasm_shared_library_and_application_emit_provider_exports_with_canonical_names() {
    let scratch = project::stage(
        "wasm-provider-export-canonical",
        &[
            (
                "interface/build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "output_api" };
}
"#,
            ),
            (
                "interface/main.omg",
                r#"public boundary trait Output {
    machine value() -> u8 reaches none;
}
"#,
            ),
            (
                "other_interface/build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "other_api" };
}
"#,
            ),
            (
                "other_interface/main.omg",
                r#"public boundary trait Output {
    machine value() -> u8 reaches none;
}
"#,
            ),
            (
                "reaction_interface/build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "reaction_api" };
}
"#,
            ),
            (
                "reaction_interface/main.omg",
                r#"public data Observation {
    kind: u32;
    amount: u32;
}

public data Command {
    code: u32;
    total: u32;
}

public boundary trait Reaction {
    machine react(observation: Observation) -> Command reaches none;
}
"#,
            ),
        ],
    );
    let root = scratch.path();

    // 1. Provider-only SharedLibrary emits `output_api::Output::value` with zero imports.
    let provider_only_build = r#"use {omega}/build/dependency.omg;
use {output_api}/main.omg as api;
use main.omg as supplier;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "provider_only" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "interface" }));
    Build::export_provider::<|api|::Output, |supplier|::Writer>(builder);
}
"#;
    let provider_only_main = r#"use {output_api}/main.omg as api;

Writer satisfies |api|::Output {
    machine value() -> u8 reaches none {
        1u8
    }
}
"#;
    project::write(
        root,
        &[
            ("build.omg", provider_only_build),
            ("main.omg", provider_only_main),
        ],
    );
    project::assert_omega_succeeds(
        root,
        &[
            "build",
            "--target",
            "wasm32_freestanding",
            "--build-dir",
            "out_provider_only",
            "build.omg",
        ],
    );
    let provider_only_path = root.join("out_provider_only/provider_only.wasm");
    let (imports, exports) =
        parse_wasm_imports_and_exports(&fs::read(&provider_only_path).unwrap());
    assert_eq!(imports, 0, "provider-only wasm must have zero imports");
    assert_eq!(
        exports,
        vec![
            ("memory".to_owned(), 2),
            ("output_api::Output::value".to_owned(), 0),
        ]
    );

    // 2. Renaming the private implementation does not change the public coordinate.
    project::write(
        root,
        &[
            (
                "build.omg",
                &provider_only_build.replace("Writer", "AltWriter"),
            ),
            (
                "main.omg",
                &provider_only_main.replace("Writer", "AltWriter"),
            ),
        ],
    );
    project::assert_omega_succeeds(
        root,
        &[
            "build",
            "--target",
            "wasm32_freestanding",
            "--build-dir",
            "out_renamed",
            "build.omg",
        ],
    );
    let (renamed_imports, renamed_exports) = parse_wasm_imports_and_exports(
        &fs::read(root.join("out_renamed/provider_only.wasm")).unwrap(),
    );
    assert_eq!(renamed_imports, 0);
    assert_eq!(renamed_exports, exports);

    // 3. Mixed Build::export_provider (two same-named traits across packages + structured reaction)
    //    alongside Build::export_native (`WasmExport { name: "ping" }`).
    let mixed_build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;
use {output_api}/main.omg as api;
use {other_api}/main.omg as other_api;
use {reaction_api}/main.omg as reaction_api;
use main.omg as supplier;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "mixed_plugin" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "interface" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "other_interface" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "reaction_interface" }));
    Build::export_provider::<|api|::Output, |supplier|::Writer>(builder);
    Build::export_provider::<|other_api|::Output, |supplier|::OtherWriter>(builder);
    Build::export_provider::<|reaction_api|::Reaction, |supplier|::Reactor>(builder);
    Build::export_native::<|supplier|::ping>(
        builder,
        wasm32_freestanding,
        |native|::ForeignExport::WasmExport { name: "ping" }
    );
}
"#;
    let mixed_main = r#"use {omega}/language/core/numeric/numeric_policy.omg;
use {output_api}/main.omg as api;
use {other_api}/main.omg as other_api;
use {reaction_api}/main.omg as reaction_api;

Writer satisfies |api|::Output {
    machine value() -> u8 reaches none {
        1u8
    }
}

OtherWriter satisfies |other_api|::Output {
    machine value() -> u8 reaches none {
        2u8
    }
}

Reactor satisfies |reaction_api|::Reaction {
    machine react(observation: |reaction_api|::Observation) -> |reaction_api|::Command reaches none {
        |reaction_api|::Command {
            code: observation.kind,
            total: observation.amount +% 10u32,
        }
    }
}

public machine ping() -> u32 {
    17u32
}
"#;
    project::write(
        root,
        &[("build.omg", mixed_build), ("main.omg", mixed_main)],
    );
    project::assert_omega_succeeds(
        root,
        &[
            "build",
            "--target",
            "wasm32_freestanding",
            "--build-dir",
            "out_mixed",
            "build.omg",
        ],
    );
    let mixed_path = root.join("out_mixed/mixed_plugin.wasm");
    let (mixed_imports, mixed_exports) =
        parse_wasm_imports_and_exports(&fs::read(&mixed_path).unwrap());
    assert_eq!(mixed_imports, 0);
    assert!(mixed_exports.contains(&("memory".to_owned(), 2)));
    assert!(mixed_exports.contains(&("ping".to_owned(), 0)));
    assert!(mixed_exports.contains(&("output_api::Output::value".to_owned(), 0)));
    assert!(mixed_exports.contains(&("other_api::Output::value".to_owned(), 0)));
    assert!(mixed_exports.contains(&("reaction_api::Reaction::react".to_owned(), 0)));

    // 4. Negative twin: explicit WasmExport colliding with a provider export rejects.
    let colliding_build = mixed_build.replace(
        r#"ForeignExport::WasmExport { name: "ping" }"#,
        r#"ForeignExport::WasmExport { name: "output_api::Output::value" }"#,
    );
    project::write(root, &[("build.omg", &colliding_build)]);
    let (accepted, diagnostic) = project::status(&project::omega(
        root,
        &[
            "build",
            "--target",
            "wasm32_freestanding",
            "--build-dir",
            "out_colliding",
            "build.omg",
        ],
    ));
    assert!(
        !accepted && diagnostic.contains("duplicate WebAssembly export name"),
        "expected duplicate WebAssembly export name refusal, got: {diagnostic}"
    );

    // 5. Application with ProgramEntry + Build::export_provider emits both `_start` and the provider export.
    let application_build = r#"use {omega}/build/dependency.omg;
use {output_api}/main.omg as api;
use main.omg as supplier;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app_with_provider" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "interface" }));
    Build::export_provider::<|api|::Output, |supplier|::Writer>(builder);
    Build::bind(builder, wasm32_freestanding::ProgramEntry, |supplier|::entry);
}
"#;
    let application_main = r#"use {output_api}/main.omg as api;

Writer satisfies |api|::Output {
    machine value() -> u8 reaches none {
        1u8
    }
}

public machine entry() {}
"#;
    project::write(
        root,
        &[
            ("build.omg", application_build),
            ("main.omg", application_main),
        ],
    );
    project::assert_omega_succeeds(
        root,
        &[
            "build",
            "--target",
            "wasm32_freestanding",
            "--build-dir",
            "out_app",
            "build.omg",
        ],
    );
    let (app_imports, app_exports) = parse_wasm_imports_and_exports(
        &fs::read(root.join("out_app/app_with_provider.wasm")).unwrap(),
    );
    assert_eq!(app_imports, 0);
    assert!(app_exports.contains(&("memory".to_owned(), 2)));
    assert!(app_exports.contains(&("_start".to_owned(), 0)));
    assert!(app_exports.contains(&("output_api::Output::value".to_owned(), 0)));

    // 6. Execute the emitted core Wasm modules in Node's V8 WebAssembly engine when available.
    if let Ok(check) = std::process::Command::new("node").arg("--version").output()
        && check.status.success()
    {
        let script = r#"
const fs = require("fs");
const [providerPath, mixedPath, appPath] = process.argv.slice(1);
const providerMod = new WebAssembly.Module(fs.readFileSync(providerPath));
if (WebAssembly.Module.imports(providerMod).length !== 0) {
    throw new Error("provider module had ambient imports");
}
const providerInst = new WebAssembly.Instance(providerMod);
if (providerInst.exports["output_api::Output::value"]() !== 1) {
    throw new Error("provider value() != 1");
}

const mixedMod = new WebAssembly.Module(fs.readFileSync(mixedPath));
if (WebAssembly.Module.imports(mixedMod).length !== 0) {
    throw new Error("mixed module had ambient imports");
}
const mixedInst = new WebAssembly.Instance(mixedMod);
if (mixedInst.exports["ping"]() !== 17) {
    throw new Error("ping() != 17");
}
if (mixedInst.exports["output_api::Output::value"]() !== 1) {
    throw new Error("output_api::Output::value() != 1");
}
if (mixedInst.exports["other_api::Output::value"]() !== 2) {
    throw new Error("other_api::Output::value() != 2");
}
const mem = new DataView(mixedInst.exports.memory.buffer);
const inPtr = 1024;
const outPtr = 1056;
mem.setUint32(inPtr, 7, true);
mem.setUint32(inPtr + 4, 32, true);
mixedInst.exports["reaction_api::Reaction::react"](inPtr, outPtr);
const code = mem.getUint32(outPtr, true);
const total = mem.getUint32(outPtr + 4, true);
if (code !== 7 || total !== 42) {
    throw new Error(`unexpected structured reaction output: code=${code}, total=${total}`);
}

const appMod = new WebAssembly.Module(fs.readFileSync(appPath));
if (WebAssembly.Module.imports(appMod).length !== 0) {
    throw new Error("app module had ambient imports");
}
const appInst = new WebAssembly.Instance(appMod);
appInst.exports["_start"]();
if (appInst.exports["output_api::Output::value"]() !== 1) {
    throw new Error("app output_api::Output::value() != 1");
}
"#;
        let run = std::process::Command::new("node")
            .args(["-e", script, "--"])
            .arg(&provider_only_path)
            .arg(&mixed_path)
            .arg(root.join("out_app/app_with_provider.wasm"))
            .output()
            .expect("run node WebAssembly check");
        assert!(
            run.status.success(),
            "Node WebAssembly execution failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
    }
}
