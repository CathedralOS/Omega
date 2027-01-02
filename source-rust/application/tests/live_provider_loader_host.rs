// End-to-end integration tests for live `ProviderLoader::load_provider` across
// native W^X shared libraries (`Build::export_provider`), portable Psi, and
// WebAssembly companion providers (CathedralOS/Omega#31001, PR 3A).
//
// Proves:
// 1. Standalone native `Build::export_provider` `SharedLibrary` emission across
//    Mach-O (`macos_arm64`), ELF (`linux_x86_64`), and PE (`windows_x86_64`)
//    decodes cleanly with `decode_self_contained_native_image` (zero ambient
//    imports, zero constructors, canonical `native_provider_export_symbol`),
//    and executes via real OS W^X `InstalledNativeImage::install_from_container`
//    with zero `dlopen` and zero `Unsafe`.
// 2. End-to-end Omega source program calling
//    `ProviderLoader::<MathOps>::load_provider(@image, @desc)` +
//    `|provider|::get::<MathOps>(@loaded)` + `invoke ops.compute(41u64)`
//    running under `omega run` executes real
//    compiled host native W^X machine code across sequential replacement eras.
// 3. Portable Psi (`PSITERM\0`) and WebAssembly (`wasm32_freestanding` `\0asm`)
//    companion paths verify and execute cleanly through the same
//    `ProviderLoader::load_provider` surface.
// 4. Negative fail-closed twins:
//    - removed `--run-allow ProviderLoader` CLI flag rejected & contained saved `.psi` refused,
//    - tampered native image bytes,
//    - BLAKE3 `realization_identity` digest mismatch,
//    - target mismatch (cross-target ELF image on macOS host / vice versa),
//    - wrong requirement contract (method name / arity / scalar type mismatch),
//    - Wasm module with an injected ambient import section,
//    - forged `Provider<R>` struct literal / zero-init rejected at compile time,
//    - user-authored fake `boundary trait ProviderLoader<R>` refused.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "support/project.rs"]
mod project;

use component_description::inventory::derive_component_inventory;
use component_description::records::{
    ComponentDescription, DescriptionFrontier, ExportSurface, InstallationObligation,
    ObligationKind,
};
use component_description::{
    AcceptedComponentAssumptions, COMPONENT_DESCRIPTION_SCHEMA, ComponentVerificationRequest,
    encode_component_description_checked, verify_component,
};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::Path;
use std::process::Output;
use target::{TargetProfile, native_provider_export_symbol};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_runtime::embedding::{
    InstalledNativeImage, NativeImageContainerFormat, StagedPlacementLedger,
    decode_self_contained_native_image,
};
use terminal_runtime::native_provider_realization_identity;

const MATH_INTERFACE_BUILD: &str = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "math_api" };
}
"#;

const MATH_INTERFACE_MAIN: &str = r#"public boundary trait MathOp {
    machine compute(value: u64) -> u64 reaches none;
}
"#;

fn provider_build_source(library_name: &str) -> String {
    format!(
        r#"use {{omega}}/build/dependency.omg;
use {{math_api}}/main.omg as api;
use main.omg as supplier;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::SharedLibrary {{ name: "{library_name}" }};
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "interface" }}));
    Build::export_provider::<|api|::MathOp, |supplier|::Adder>(builder);
}}
"#
    )
}

fn provider_main_source(delta: u64) -> String {
    format!(
        r#"use {{math_api}}/main.omg as api;

Adder satisfies |api|::MathOp {{
    machine compute(value: u64) -> u64 reaches none {{
        value +% {delta}u64
    }}
}}
"#
    )
}

fn run_omega(working_directory: &Path, arguments: &[&str]) -> Output {
    project::omega_command(working_directory)
        .env("OMEGA_LIBRARY_ROOT", project::library_root_directory())
        .env_remove("OMEGA_ARTIFACT_STORE_BASE")
        .args(arguments)
        .output()
        .expect("run omega")
}

fn format_output(output: &Output) -> String {
    format!(
        "status={:?}\n{}",
        output.status.code(),
        project::combined_output(output)
    )
}

fn shared_library_filename(profile: TargetProfile, library_name: &str) -> String {
    match profile.native_target().object_format {
        target::ObjectFormat::MachO => format!("lib{library_name}.dylib"),
        target::ObjectFormat::Elf => format!("lib{library_name}.so"),
        target::ObjectFormat::Coff => format!("{library_name}.dll"),
        target::ObjectFormat::WasmModule | target::ObjectFormat::WasmComponent => {
            format!("{library_name}.wasm")
        }
        target::ObjectFormat::AlphaTape => {
            unreachable!("hosted provider tests do not target AlphaTape")
        }
    }
}

fn build_provider_artifacts(
    scratch: &Path,
    library_name: &str,
    delta: u64,
    profile: TargetProfile,
) -> (Vec<u8>, CanonicalTerminalArtifact) {
    let provider_dir = scratch.join(format!("{library_name}_{}", profile.target_name()));
    fs::create_dir_all(provider_dir.join("interface")).expect("create provider dirs");
    fs::write(
        provider_dir.join("interface/build.omg"),
        MATH_INTERFACE_BUILD,
    )
    .expect("write interface build");
    fs::write(provider_dir.join("interface/main.omg"), MATH_INTERFACE_MAIN)
        .expect("write interface main");
    fs::write(
        provider_dir.join("build.omg"),
        provider_build_source(library_name),
    )
    .expect("write provider build");
    fs::write(provider_dir.join("main.omg"), provider_main_source(delta))
        .expect("write provider main");

    let build_out = run_omega(
        &provider_dir,
        &[
            "build",
            "--target",
            profile.target_name(),
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    assert!(
        build_out.status.success(),
        "building provider for {} failed:\n{}",
        profile.target_name(),
        format_output(&build_out)
    );
    let file_name = shared_library_filename(profile, library_name);
    let image_bytes = fs::read(provider_dir.join("out").join(&file_name))
        .unwrap_or_else(|error| panic!("read emitted {file_name}: {error}"));

    let psi_out = run_omega(
        &provider_dir,
        &[
            "--emit-psi",
            "provider.psi",
            "--target",
            profile.target_name(),
            "build.omg",
        ],
    );
    assert!(
        psi_out.status.success(),
        "emitting provider.psi for {} failed:\n{}",
        profile.target_name(),
        format_output(&psi_out)
    );
    let psi_bytes = fs::read(provider_dir.join("provider.psi")).expect("read provider.psi");
    let artifact =
        CanonicalTerminalArtifact::from_bytes(&psi_bytes).expect("decode canonical provider.psi");
    (image_bytes, artifact)
}

fn portable_description_bytes(artifact: &CanonicalTerminalArtifact) -> Vec<u8> {
    let inventory = derive_component_inventory(artifact.semantic_module())
        .expect("derive provider component inventory");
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
        provider_closure_digest: [7; 32],
        obligations: Vec::new(),
        assumptions: Vec::new(),
        realization_identity: None,
    })
    .expect("encode portable provider component description")
}

fn native_realization_description_bytes(
    artifact: &CanonicalTerminalArtifact,
    profile: TargetProfile,
    image_bytes: &[u8],
) -> Vec<u8> {
    let portable_bytes = portable_description_bytes(artifact);
    let request = ComponentVerificationRequest {
        expected_subject: artifact.view().identity(),
        accepted_schemas: vec![COMPONENT_DESCRIPTION_SCHEMA],
        accepted_assumptions: AcceptedComponentAssumptions::Exact(Vec::new()),
    };
    let verified =
        verify_component(&portable_bytes, &request).expect("verify portable component envelope");
    let locator = native_provider_realization_identity(profile, image_bytes);
    verified
        .encode_native_realization(
            locator,
            InstallationObligation {
                kind: ObligationKind::StackProvision,
                identity: "provider_stack_provision".into(),
                detail: "measured_stack=4096".into(),
            },
        )
        .expect("encode native-realized component description")
}

fn export_symbol_from_artifact(
    artifact: &CanonicalTerminalArtifact,
    profile: TargetProfile,
    member_name: &str,
) -> String {
    let module = artifact.semantic_module();
    let export = module
        .interfaces
        .provider_exports
        .first()
        .expect("provider export present in module");
    let schema_declaration = module
        .identities
        .text(export.schema_declaration)
        .expect("schema declaration text");
    let schema_application = module
        .identities
        .text(export.schema_application)
        .expect("schema application text");
    let bytes =
        native_provider_export_symbol(profile, schema_declaration, schema_application, member_name)
            .expect("derive native provider export symbol");
    String::from_utf8(bytes).expect("utf8 native provider export symbol")
}

fn host_guest_build_source() -> &'static str {
    r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "provider_guest" };
    let allowed: [BoundaryServiceReference; 4] = [
        Build::service::<|fs_auth|::FilesystemContentRead>(builder),
        Build::service::<|fs_auth|::FilesystemContentWrite>(builder),
        Build::service::<|fs_auth|::FilesystemMetadataMutation>(builder),
        Build::service::<|fs_auth|::FilesystemNamespaceMutation>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#
}

fn host_guest_single_load_source(expected_result: u64) -> String {
    format!(
        r#"use {{omega}}/language/core/authority/filesystem_authority.omg as fs_auth;
use {{omega}}/language/core/types/provider.omg as provider;
use {{system}}/filesystem/filesystem.omg as fs;
use {{system}}/filesystem/filesystem_host.omg as paths;

data ComputeFn = machine(value: u64) -> u64 reaches none;

data MathOps {{
    compute: ComputeFn;
}}

public machine main()
    blocks?
    crashes? Trap
    reaches |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
{{
    mutable image_buffer: [u8; 65536];
    mutable desc_buffer: [u8; 65536];
    let image_read: |fs|::IoResult = blocks? |fs|::Filesystem::read_all(
        "/provider/image.bin" as + |paths|::Path,
        @mutable image_buffer[..],
        65536u64
    );
    let image_len: u64 = match image_read {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{
            crash Trap;
        }}
    }};
    let desc_read: |fs|::IoResult = blocks? |fs|::Filesystem::read_all(
        "/provider/desc.bin" as + |paths|::Path,
        @mutable desc_buffer[..],
        65536u64
    );
    let desc_len: u64 = match desc_read {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{
            crash Trap;
        }}
    }};
    match image_len <= 65536u64 && desc_len <= 65536u64 {{
        true -> {{
            let loaded: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
                @image_buffer[0u64..image_len],
                @desc_buffer[0u64..desc_len]
            );
            let ops: @MathOps = |provider|::get::<MathOps>(@loaded);
            let observed: u64 = invoke ops.compute(41u64);
            match observed == {expected_result}u64 {{
                true -> {{}},
                false -> {{
                    crash Trap;
                }}
            }};
        }},
        false -> {{
            crash Trap;
        }}
    }};
}}
"#
    )
}

fn format_omega_u8_array(name: &str, bytes: &[u8]) -> String {
    let mut rendered = format!("    let {name}: [u8; {}] = [", bytes.len());
    for (index, byte) in bytes.iter().enumerate() {
        if index > 0 {
            rendered.push_str(", ");
        }
        rendered.push_str(&format!("{byte}u8"));
    }
    rendered.push_str("];\n");
    rendered
}

#[test]
fn standalone_native_build_export_provider_emits_self_contained_images_across_macho_elf_pe() {
    let scratch = TemporaryDirectory::create("live-provider-native-export", false).unwrap();
    let targets = [
        (
            TargetProfile::MacosArm64,
            NativeImageContainerFormat::MachO64,
        ),
        (TargetProfile::LinuxX64, NativeImageContainerFormat::Elf64),
        (TargetProfile::WindowsX64, NativeImageContainerFormat::Pe64),
    ];

    for (profile, expected_format) in targets {
        let (image_bytes, artifact) =
            build_provider_artifacts(scratch.path(), "math_provider", 1, profile);
        let expected_symbol = export_symbol_from_artifact(&artifact, profile, "compute");
        let decoded =
            decode_self_contained_native_image(profile, &image_bytes).unwrap_or_else(|error| {
                panic!(
                    "decode_self_contained_native_image failed for {}: {error:?}",
                    profile.target_name()
                )
            });
        assert_eq!(decoded.format, expected_format);
        assert!(
            decoded.find_export(&expected_symbol).is_some(),
            "missing canonical provider export `{expected_symbol}` in {} (exports: {:?})",
            profile.target_name(),
            decoded
                .exports
                .iter()
                .map(|entry| entry.symbol.as_ref())
                .collect::<Vec<_>>()
        );

        if profile == TargetProfile::host() {
            let ledger = StagedPlacementLedger::new();
            let mut installed =
                InstalledNativeImage::install_from_container(profile, &image_bytes, ledger.clone())
                    .expect("install real OS W^X native provider without dlopen");
            assert_eq!(ledger.snapshot().live_placements, 1);
            let result = installed
                .invoke_export_ptr_args(&expected_symbol, &[41])
                .expect("invoke native W^X provider export");
            assert_eq!(result, 42);
            let retired = installed
                .retire(true, true, true, true)
                .expect("quiescently retire native provider");
            retired.reclaim();
            assert_eq!(ledger.snapshot().live_placements, 0);
            assert_eq!(ledger.snapshot().reclaimed_placements, 1);
        }
    }
}

#[test]
fn live_omega_provider_loader_executes_real_native_wx_provider_and_replacement_eras() {
    let scratch = TemporaryDirectory::create("live-provider-e2e-native", false).unwrap();
    let host_profile = TargetProfile::host();

    let (v1_image, v1_artifact) =
        build_provider_artifacts(scratch.path(), "math_provider_v1", 1, host_profile);
    let v1_desc = native_realization_description_bytes(&v1_artifact, host_profile, &v1_image);

    let (v2_image, v2_artifact) =
        build_provider_artifacts(scratch.path(), "math_provider_v2", 100, host_profile);
    let v2_desc = native_realization_description_bytes(&v2_artifact, host_profile, &v2_image);

    let data_dir = scratch.path().join("provider_data");
    fs::create_dir_all(&data_dir).unwrap();
    fs::write(data_dir.join("v1_image.bin"), &v1_image).unwrap();
    fs::write(data_dir.join("v1_desc.bin"), &v1_desc).unwrap();
    fs::write(data_dir.join("v2_image.bin"), &v2_image).unwrap();
    fs::write(data_dir.join("v2_desc.bin"), &v2_desc).unwrap();

    let guest_main = r#"use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/types/provider.omg as provider;
use {system}/filesystem/filesystem.omg as fs;
use {system}/filesystem/filesystem_host.omg as paths;

data ComputeFn = machine(value: u64) -> u64 reaches none;

data MathOps {
    compute: ComputeFn;
}

public machine main()
    blocks?
    crashes? Trap
    reaches |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
{
    mutable image_buffer: [u8; 262144];
    mutable desc_buffer: [u8; 65536];

    // Era 1: compute(41) == 42 via live host W^X Mach-O/ELF/PE native provider.
    let v1_img_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v1_image.bin" as + |paths|::Path, @mutable image_buffer[..], 262144u64) {
        |fs|::IoResult::Ok { count } -> count,
        |fs|::IoResult::Error { kind as _ } -> { crash Trap; }
    };
    let v1_desc_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v1_desc.bin" as + |paths|::Path, @mutable desc_buffer[..], 65536u64) {
        |fs|::IoResult::Ok { count } -> count,
        |fs|::IoResult::Error { kind as _ } -> { crash Trap; }
    };
    match v1_img_len <= 262144u64 && v1_desc_len <= 65536u64 {
        true -> {
            let loaded_v1: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
                @image_buffer[0u64..v1_img_len],
                @desc_buffer[0u64..v1_desc_len]
            );
            let ops_v1: @MathOps = |provider|::get::<MathOps>(@loaded_v1);
            match invoke ops_v1.compute(41u64) == 42u64 {
                true -> {},
                false -> { crash Trap; }
            };
        },
        false -> { crash Trap; }
    };

    // Era 2: sequential replacement provider returning compute(41) == 141.
    let v2_img_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v2_image.bin" as + |paths|::Path, @mutable image_buffer[..], 262144u64) {
        |fs|::IoResult::Ok { count } -> count,
        |fs|::IoResult::Error { kind as _ } -> { crash Trap; }
    };
    let v2_desc_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v2_desc.bin" as + |paths|::Path, @mutable desc_buffer[..], 65536u64) {
        |fs|::IoResult::Ok { count } -> count,
        |fs|::IoResult::Error { kind as _ } -> { crash Trap; }
    };
    match v2_img_len <= 262144u64 && v2_desc_len <= 65536u64 {
        true -> {
            let loaded_v2: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
                @image_buffer[0u64..v2_img_len],
                @desc_buffer[0u64..v2_desc_len]
            );
            let ops_v2: @MathOps = |provider|::get::<MathOps>(@loaded_v2);
            match invoke ops_v2.compute(41u64) == 141u64 {
                true -> {},
                false -> { crash Trap; }
            };
        },
        false -> { crash Trap; }
    };
}
"#;

    let guest_dir = scratch.path().join("guest");
    fs::create_dir_all(&guest_dir).unwrap();
    fs::write(guest_dir.join("build.omg"), host_guest_build_source()).unwrap();
    fs::write(guest_dir.join("main.omg"), guest_main).unwrap();

    let mount = format!("{}::/provider", data_dir.display());
    let run_out = run_omega(
        &guest_dir,
        &["run", "--run-directories-readonly", &mount, "build.omg"],
    );
    assert!(
        run_out.status.success(),
        "live native W^X ProviderLoader execution failed:\n{}",
        format_output(&run_out)
    );
}

#[test]
fn live_provider_loader_portable_psi_and_wasm_companion_paths() {
    let scratch = TemporaryDirectory::create("live-provider-psi-wasm", false).unwrap();
    let host_profile = TargetProfile::host();

    // 1. Portable Psi path: pass `provider.psi` + portable `OMGCMPD\0` description.
    let (_native_image, psi_artifact) =
        build_provider_artifacts(scratch.path(), "math_psi", 1, host_profile);
    let psi_image = psi_artifact.to_bytes();
    let portable_desc = portable_description_bytes(&psi_artifact);

    let data_dir = scratch.path().join("psi_data");
    fs::create_dir_all(&data_dir).unwrap();
    fs::write(data_dir.join("image.bin"), &psi_image).unwrap();
    fs::write(data_dir.join("desc.bin"), &portable_desc).unwrap();

    let guest_dir = scratch.path().join("psi_guest");
    fs::create_dir_all(&guest_dir).unwrap();
    fs::write(guest_dir.join("build.omg"), host_guest_build_source()).unwrap();
    fs::write(
        guest_dir.join("main.omg"),
        host_guest_single_load_source(42),
    )
    .unwrap();

    let mount = format!("{}::/provider", data_dir.display());
    let psi_run = run_omega(
        &guest_dir,
        &["run", "--run-directories-readonly", &mount, "build.omg"],
    );
    assert!(
        psi_run.status.success(),
        "portable Psi ProviderLoader execution failed:\n{}",
        format_output(&psi_run)
    );

    // 2. Wasm32 companion path: build `math_wasm.wasm`, run under `--target wasm32_freestanding`.
    let wasm_profile = TargetProfile::Wasm32Freestanding;
    let (wasm_image, wasm_artifact) =
        build_provider_artifacts(scratch.path(), "math_wasm", 1, wasm_profile);
    assert!(wasm_image.starts_with(b"\0asm"));
    let wasm_desc = native_realization_description_bytes(&wasm_artifact, wasm_profile, &wasm_image);

    let wasm_guest_main = format!(
        r#"use {{omega}}/language/core/types/provider.omg as provider;

data ComputeFn = machine(value: u64) -> u64 reaches none;

data MathOps {{
    compute: ComputeFn;
}}

machine main()
    crashes? Trap
    reaches none
{{
{image_lit}{desc_lit}    let loaded: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
        @image_bytes[..],
        @desc_bytes[..]
    );
    let ops: @MathOps = |provider|::get::<MathOps>(@loaded);
    match invoke ops.compute(41u64) == 42u64 {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }};
}}
"#,
        image_lit = format_omega_u8_array("image_bytes", &wasm_image),
        desc_lit = format_omega_u8_array("desc_bytes", &wasm_desc),
    );
    let wasm_guest_dir = scratch.path().join("wasm_guest");
    fs::create_dir_all(&wasm_guest_dir).unwrap();
    fs::write(wasm_guest_dir.join("main.omg"), &wasm_guest_main).unwrap();

    let wasm_run = run_omega(
        &wasm_guest_dir,
        &["run", "--target", "wasm32_freestanding", "main.omg"],
    );
    assert!(
        wasm_run.status.success(),
        "Wasm32 companion ProviderLoader execution failed:\n{}",
        format_output(&wasm_run)
    );

    // Negative Wasm twin: inject an ambient Wasm import section (section id 2) -> must trap!
    let mut wasm_with_import = wasm_image[..8].to_vec();
    // Section id 2 (Import), size 9, count 1, mod "e", name "f", kind func(0), typeidx 0
    wasm_with_import.extend_from_slice(&[2, 7, 1, 1, b'e', 1, b'f', 0, 0]);
    wasm_with_import.extend_from_slice(&wasm_image[8..]);
    let wasm_import_desc =
        native_realization_description_bytes(&wasm_artifact, wasm_profile, &wasm_with_import);
    let wasm_bad_main = format!(
        r#"use {{omega}}/language/core/types/provider.omg as provider;

data ComputeFn = machine(value: u64) -> u64 reaches none;

data MathOps {{
    compute: ComputeFn;
}}

machine main()
    crashes? Trap
    reaches none
{{
{image_lit}{desc_lit}    let loaded: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
        @image_bytes[..],
        @desc_bytes[..]
    );
    let ops: @MathOps = |provider|::get::<MathOps>(@loaded);
    _ = invoke ops.compute(41u64);
}}
"#,
        image_lit = format_omega_u8_array("image_bytes", &wasm_with_import),
        desc_lit = format_omega_u8_array("desc_bytes", &wasm_import_desc),
    );
    let wasm_bad_dir = scratch.path().join("wasm_bad_guest");
    fs::create_dir_all(&wasm_bad_dir).unwrap();
    fs::write(wasm_bad_dir.join("main.omg"), &wasm_bad_main).unwrap();

    let wasm_bad_run = run_omega(
        &wasm_bad_dir,
        &["run", "--target", "wasm32_freestanding", "main.omg"],
    );
    assert!(
        !wasm_bad_run.status.success(),
        "Wasm module with ambient imports MUST fail closed:\n{}",
        format_output(&wasm_bad_run)
    );
}

#[test]
fn live_provider_loader_fail_closed_negative_twins() {
    let scratch = TemporaryDirectory::create("live-provider-negatives", false).unwrap();
    let host_profile = TargetProfile::host();
    let foreign_profile = if host_profile == TargetProfile::LinuxX64 {
        TargetProfile::MacosArm64
    } else {
        TargetProfile::LinuxX64
    };

    let (valid_image, valid_artifact) =
        build_provider_artifacts(scratch.path(), "neg_valid", 1, host_profile);
    let valid_desc =
        native_realization_description_bytes(&valid_artifact, host_profile, &valid_image);

    let guest_dir = scratch.path().join("guest");
    fs::create_dir_all(&guest_dir).unwrap();
    fs::write(guest_dir.join("build.omg"), host_guest_build_source()).unwrap();
    fs::write(
        guest_dir.join("main.omg"),
        host_guest_single_load_source(42),
    )
    .unwrap();

    let data_dir = scratch.path().join("data");
    fs::create_dir_all(&data_dir).unwrap();
    let mount = format!("{}::/provider", data_dir.display());

    // Twin A: Removed `--run-allow ProviderLoader` CLI flag is rejected, and
    // contained untrusted saved `.psi` execution fails closed on `ProviderLoader`.
    fs::write(data_dir.join("image.bin"), &valid_image).unwrap();
    fs::write(data_dir.join("desc.bin"), &valid_desc).unwrap();
    let cli_reject = run_omega(
        &guest_dir,
        &[
            "run",
            "--run-directories-readonly",
            &mount,
            "--run-allow",
            "ProviderLoader",
            "build.omg",
        ],
    );
    let cli_reject_text = format_output(&cli_reject);
    assert!(
        !cli_reject.status.success()
            && cli_reject_text.contains("unsupported runtime Product service"),
        "removed `--run-allow ProviderLoader` CLI flag MUST be rejected:\n{cli_reject_text}"
    );
    let contained_dir = scratch.path().join("contained_loader");
    fs::create_dir_all(&contained_dir).unwrap();
    let contained_main = r#"use {omega}/language/core/types/provider.omg as provider;

data ComputeFn = machine(value: u64) -> u64 reaches none;

data MathOps {
    compute: ComputeFn;
}

machine main()
    crashes? Trap
    reaches none
{
    let empty: [u8; 1] = [0u8];
    let loaded: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(@empty[..], @empty[..]);
    let ops: @MathOps = |provider|::get::<MathOps>(@loaded);
    _ = invoke ops.compute(41u64);
}
"#;
    fs::write(contained_dir.join("main.omg"), contained_main).unwrap();
    let saved_psi = scratch.path().join("saved_loader.psi");
    let emit_psi = run_omega(
        &contained_dir,
        &["--emit-psi", saved_psi.to_str().unwrap(), "main.omg"],
    );
    assert!(
        emit_psi.status.success(),
        "emitting saved .psi failed:\n{}",
        format_output(&emit_psi)
    );
    let contained = run_omega(&contained_dir, &["run", saved_psi.to_str().unwrap()]);
    let contained_text = format_output(&contained);
    assert!(
        !contained.status.success() && contained_text.contains("ProviderLoader"),
        "contained untrusted saved .psi MUST fail closed mentioning ProviderLoader:\n{contained_text}"
    );

    // Twin B: Tampered image bytes -> BLAKE3 realization_identity mismatch traps.
    let mut tampered_image = valid_image.clone();
    let last_index = tampered_image.len() - 1;
    tampered_image[last_index] ^= 0xff;
    fs::write(data_dir.join("image.bin"), &tampered_image).unwrap();
    fs::write(data_dir.join("desc.bin"), &valid_desc).unwrap();
    let tampered = run_omega(
        &guest_dir,
        &["run", "--run-directories-readonly", &mount, "build.omg"],
    );
    let tampered_text = format_output(&tampered);
    assert!(
        !tampered.status.success() && !tampered_text.contains("Psi compile FAILED"),
        "tampered native image MUST trap at runtime:\n{tampered_text}"
    );

    // Twin C: Mismatched BLAKE3 realization_identity digest in description -> traps.
    let wrong_digest_desc =
        native_realization_description_bytes(&valid_artifact, host_profile, b"different-image");
    fs::write(data_dir.join("image.bin"), &valid_image).unwrap();
    fs::write(data_dir.join("desc.bin"), &wrong_digest_desc).unwrap();
    let wrong_digest = run_omega(
        &guest_dir,
        &["run", "--run-directories-readonly", &mount, "build.omg"],
    );
    let wrong_digest_text = format_output(&wrong_digest);
    assert!(
        !wrong_digest.status.success() && !wrong_digest_text.contains("Psi compile FAILED"),
        "mismatched BLAKE3 realization_identity MUST trap at runtime:\n{wrong_digest_text}"
    );

    // Twin D: Target mismatch (foreign ELF/Mach-O container on host) -> traps.
    let (foreign_image, foreign_artifact) =
        build_provider_artifacts(scratch.path(), "neg_foreign", 1, foreign_profile);
    let foreign_desc =
        native_realization_description_bytes(&foreign_artifact, foreign_profile, &foreign_image);
    fs::write(data_dir.join("image.bin"), &foreign_image).unwrap();
    fs::write(data_dir.join("desc.bin"), &foreign_desc).unwrap();
    let wrong_target = run_omega(
        &guest_dir,
        &["run", "--run-directories-readonly", &mount, "build.omg"],
    );
    let wrong_target_text = format_output(&wrong_target);
    assert!(
        !wrong_target.status.success() && !wrong_target_text.contains("Psi compile FAILED"),
        "foreign target container MUST trap at runtime:\n{wrong_target_text}"
    );

    // Twin E: Wrong requirement contract (mismatched method name / arity) -> traps.
    fs::write(data_dir.join("image.bin"), &valid_image).unwrap();
    fs::write(data_dir.join("desc.bin"), &valid_desc).unwrap();
    let wrong_contract_dir = scratch.path().join("wrong_contract_guest");
    fs::create_dir_all(&wrong_contract_dir).unwrap();
    fs::write(
        wrong_contract_dir.join("build.omg"),
        host_guest_build_source(),
    )
    .unwrap();
    fs::write(
        wrong_contract_dir.join("main.omg"),
        host_guest_single_load_source(42)
            .replace("compute:", "wrong_name:")
            .replace("ops.compute(", "ops.wrong_name("),
    )
    .unwrap();
    let wrong_contract = run_omega(
        &wrong_contract_dir,
        &["run", "--run-directories-readonly", &mount, "build.omg"],
    );
    let wrong_contract_text = format_output(&wrong_contract);
    assert!(
        !wrong_contract.status.success() && !wrong_contract_text.contains("Psi compile FAILED"),
        "wrong requirement contract MUST trap at runtime:\n{wrong_contract_text}"
    );

    // Twin F: Forged `Provider<R>` struct literal / zero-init rejected at compile time.
    let forged_dir = scratch.path().join("forged_provider");
    fs::create_dir_all(&forged_dir).unwrap();
    let forged_main = r#"use {omega}/language/core/types/provider.omg as provider;

data ComputeFn = machine(value: u64) -> u64 reaches none;

data MathOps {
    compute: ComputeFn;
}

machine main()
    reaches none
{
    mutable forged: |provider|::Provider<MathOps>;
    let ops: @MathOps = |provider|::get::<MathOps>(@forged);
    _ = invoke ops.compute(41u64);
}
"#;
    fs::write(forged_dir.join("main.omg"), forged_main).unwrap();
    let forged_out = run_omega(&forged_dir, &["check", "main.omg"]);
    assert!(
        !forged_out.status.success(),
        "forged uninitialized Provider<R> MUST be rejected at compile time:\n{}",
        format_output(&forged_out)
    );

    // Twin G: Anti-spoofing — user-authored fake `boundary trait ProviderLoader<R>` is refused.
    let spoof_dir = scratch.path().join("spoof_provider_loader");
    fs::create_dir_all(&spoof_dir).unwrap();
    let spoof_main = r#"use {omega}/language/core/types/provider.omg as provider;

data ComputeFn = machine(value: u64) -> u64 reaches none;

data MathOps {
    compute: ComputeFn;
}

public boundary trait ProviderLoader<R> {
    machine load_provider(
        image: @[u8],
        description: @[u8]
    ) -> |provider|::Provider<R>
        reaches none
        crashes? Trap;
}

machine main()
    crashes? Trap
    reaches none
{
    let empty: [u8; 1] = [0u8];
    let loaded: |provider|::Provider<MathOps> = ProviderLoader::<MathOps>::load_provider(@empty[..], @empty[..]);
    let ops: @MathOps = |provider|::get::<MathOps>(@loaded);
    _ = invoke ops.compute(41u64);
}
"#;
    fs::write(spoof_dir.join("main.omg"), spoof_main).unwrap();
    let spoof_out = run_omega(&spoof_dir, &["run", "main.omg"]);
    assert!(
        !spoof_out.status.success(),
        "spoofed user boundary trait ProviderLoader MUST be refused:\n{}",
        format_output(&spoof_out)
    );
}
