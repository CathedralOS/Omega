// Final acceptance test suite for CathedralOS/Omega#31001 (PR 4):
//
// Proves all remaining end-to-end guarantees for W^X native execution and live
// `ProviderLoader<R>::load_provider`:
// 1. End-to-end Chi -> Psi -> Native Mach-O/ELF/PE -> W^X `CodePlacement` ->
//    `ProviderLoader::load_provider` -> `Provider::get` (zero `Unsafe`, zero
//    `dlopen`, zero shell-out), including in-process `CompilerInvocation` +
//    `ProviderLoader` inside a single live Omega guest program across v1/v2
//    replacement eras and rejection of unexported private Chi machines.
// 2. Multi-method `Provider<R>` trait dispatch (`add` + `mul_add`) on real W^X
//    native machine code via `Build::export_provider`.
// 3. Compile-time loan-conflict positive/negative twins for owned `Provider<R>`
//    (`wiki/spec/build/component_publication.md#owned-runtime-providers`).
// 4. Sequential replacement, failed-replacement preservation, era retirement,
//    and zero-leak `StagedPlacementAccounting` proof across host drop.
// 5. Unauthorized native code (`LC_LOAD_DYLIB`/`DT_NEEDED`/PE Import Directory
//    and `LC_ROUTINES_64`/`DT_INIT_ARRAY`/PE `AddressOfEntryPoint`) with a
//    matching BLAKE3 `realization_identity` rejected fail-closed through live
//    `ProviderLoader::load_provider` with 0 leaked OS pages.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "support/project.rs"]
mod project;

use std::fs;
use std::path::Path;
use std::process::Output;

use chi::{
    ChiBinaryOp, ChiBorrowMode, ChiBuilder, ChiModule, ChiOrigin, ChiOverflowPolicy, ChiRanking,
    ChiScalarType, ChiSecrecy, ChiType, MachineSpec,
};
use chi_admission::ReceivingEnvironment;
use chi_wire::{ChiDecodeLimits, decode_and_admit_chi, encode_chi};
use compiler::chi_to_psi::{ChiCompiledProgram, compile_admitted_chi};
use compiler::{
    Artifact, CompileOptions, CompileRequest, NativeTarget, Program, TargetProviderInstallation,
    authorize_chi_program,
};
use component_description::inventory::derive_component_inventory;
use component_description::records::{
    ComponentDescription, DescriptionFrontier, ExportSurface, InstallationObligation,
    ObligationKind,
};
use component_description::{
    AcceptedComponentAssumptions, COMPONENT_DESCRIPTION_SCHEMA, ComponentVerificationRequest,
    encode_component_description_checked, verify_component,
};
use omega::provider_loader::ToolchainProviderLoaderHost;
use platform_custody::temporary_directory::TemporaryDirectory;
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use target::{
    ForeignSharedLibraryExportRequest, ForeignSharedLibraryExportTarget,
    ForeignSharedLibraryRequest, NativeApplicationMetadata, TargetProfile,
};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_runtime::embedding::{
    NativeImageContainerFormat, StagedPlacementLedger, decode_self_contained_native_image,
};
use terminal_runtime::{
    ProviderInvokeError, ProviderLoadHostError, ProviderLoadHostRequest, ProviderLoaderHost,
    ProviderOperationContract, native_provider_realization_identity,
};

const MATH_INTERFACE_BUILD: &str = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "math_api" };
}
"#;

const MATH_INTERFACE_MAIN: &str = r#"public boundary trait MathOp {
    machine compute(value: u64) -> u64 reaches none;
}
"#;

const ARITHMETIC_INTERFACE_BUILD: &str = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "arith_api" };
}
"#;

const ARITHMETIC_INTERFACE_MAIN: &str = r#"public boundary trait Arithmetic {
    machine add(left: u64, right: u64) -> u64 reaches none;
    machine mul_add(left: u64, right: u64, bias: u64) -> u64 reaches none;
}
"#;

fn u64_scalar() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 scalar"))
}

fn single_compute_contract(operation_name: &str) -> [ProviderOperationContract; 1] {
    [ProviderOperationContract {
        field_name: Box::from(operation_name),
        parameter_types: Box::from([u64_scalar()]),
        result_type: Some(u64_scalar()),
    }]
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
            unreachable!("hosted acceptance tests do not target AlphaTape")
        }
    }
}

fn portable_description_bytes(artifact: &CanonicalTerminalArtifact) -> Vec<u8> {
    let inventory =
        derive_component_inventory(artifact.semantic_module()).expect("derive component inventory");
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
    .expect("encode portable component description")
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

fn build_math_provider_artifacts(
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
        ),
    )
    .expect("write provider build");
    fs::write(
        provider_dir.join("main.omg"),
        format!(
            r#"use {{math_api}}/main.omg as api;

Adder satisfies |api|::MathOp {{
    machine compute(value: u64) -> u64 reaches none {{
        value +% {delta}u64
    }}
}}
"#
        ),
    )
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
        "building MathOp provider failed:\n{}",
        format_output(&build_out)
    );
    let file_name = shared_library_filename(profile, library_name);
    let image_bytes = fs::read(provider_dir.join("out").join(&file_name)).expect("read dylib");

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
        "emitting provider.psi failed:\n{}",
        format_output(&psi_out)
    );
    let psi_bytes = fs::read(provider_dir.join("provider.psi")).expect("read provider.psi");
    let artifact =
        CanonicalTerminalArtifact::from_bytes(&psi_bytes).expect("decode provider.psi artifact");
    (image_bytes, artifact)
}

fn build_arithmetic_provider_artifacts(
    scratch: &Path,
    library_name: &str,
    profile: TargetProfile,
) -> (Vec<u8>, CanonicalTerminalArtifact) {
    let provider_dir = scratch.join(format!("{library_name}_{}", profile.target_name()));
    fs::create_dir_all(provider_dir.join("interface")).expect("create arith provider dirs");
    fs::write(
        provider_dir.join("interface/build.omg"),
        ARITHMETIC_INTERFACE_BUILD,
    )
    .expect("write arith interface build");
    fs::write(
        provider_dir.join("interface/main.omg"),
        ARITHMETIC_INTERFACE_MAIN,
    )
    .expect("write arith interface main");
    fs::write(
        provider_dir.join("build.omg"),
        format!(
            r#"use {{omega}}/build/dependency.omg;
use {{arith_api}}/main.omg as api;
use main.omg as supplier;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::SharedLibrary {{ name: "{library_name}" }};
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "interface" }}));
    Build::export_provider::<|api|::Arithmetic, |supplier|::Calculator>(builder);
}}
"#
        ),
    )
    .expect("write arith provider build");
    fs::write(
        provider_dir.join("main.omg"),
        r#"use {arith_api}/main.omg as api;

Calculator satisfies |api|::Arithmetic {
    machine add(left: u64, right: u64) -> u64 reaches none {
        left +% right
    }

    machine mul_add(left: u64, right: u64, bias: u64) -> u64 reaches none {
        (left *% right) +% bias
    }
}
"#,
    )
    .expect("write arith provider main");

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
        "building multi-method Arithmetic provider failed:\n{}",
        format_output(&build_out)
    );
    let file_name = shared_library_filename(profile, library_name);
    let image_bytes =
        fs::read(provider_dir.join("out").join(&file_name)).expect("read arith shared library");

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
        "emitting arith provider.psi failed:\n{}",
        format_output(&psi_out)
    );
    let psi_bytes = fs::read(provider_dir.join("provider.psi")).expect("read arith provider.psi");
    let artifact =
        CanonicalTerminalArtifact::from_bytes(&psi_bytes).expect("decode arith provider.psi");
    (image_bytes, artifact)
}

fn host_guest_build_source(app_name: &str) -> String {
    format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/filesystem_authority.omg as fs_auth;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{app_name}" }};
    let allowed: [BoundaryServiceReference; 4] = [
        Build::service::<|fs_auth|::FilesystemContentRead>(builder),
        Build::service::<|fs_auth|::FilesystemContentWrite>(builder),
        Build::service::<|fs_auth|::FilesystemMetadataMutation>(builder),
        Build::service::<|fs_auth|::FilesystemNamespaceMutation>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}}
"#
    )
}

/// Build a canonical `CHI\0` wire module implementing
/// `compute(value: u64) -> u64 = value *% factor +% offset`, optionally
/// including an unexported private helper machine `secret_helper(value: u64) -> u64`.
fn build_chi_linear_compute_wire_bytes(
    factor: u64,
    offset: u64,
    include_private_helper: bool,
) -> Vec<u8> {
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let u64_wrapping = builder.add_type(ChiType::Scalar {
        scalar: ChiScalarType::U64,
        secrecy: ChiSecrecy::Public,
        policy: ChiOverflowPolicy::Wrapping,
    });

    let value_param = builder.make_param("value", u64_wrapping, ChiBorrowMode::Owned);
    let param_expr = builder.expr_param(0, ChiOrigin::None);
    let factor_expr = builder.expr_const_int(
        i128::from(factor),
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let offset_expr = builder.expr_const_int(
        i128::from(offset),
        ChiScalarType::U64,
        ChiSecrecy::Public,
        ChiOverflowPolicy::Wrapping,
        ChiOrigin::None,
    );
    let product_expr =
        builder.expr_binary(ChiBinaryOp::Mul, param_expr, factor_expr, ChiOrigin::None);
    let sum_expr =
        builder.expr_binary(ChiBinaryOp::Add, product_expr, offset_expr, ChiOrigin::None);
    let return_stmt = builder.stmt_return(Some(sum_expr), ChiOrigin::None);

    let compute_id = builder.add_machine(MachineSpec {
        name: "compute",
        is_public: true,
        parent_machine: None,
        parameters: &[value_param],
        return_type: u64_wrapping,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: ChiRanking::None,
        body_stmts: &[return_stmt],
        origin: ChiOrigin::None,
    });

    if include_private_helper {
        let helper_param = builder.make_param("value", u64_wrapping, ChiBorrowMode::Owned);
        let helper_input = builder.expr_param(0, ChiOrigin::None);
        let helper_bias = builder.expr_const_int(
            99,
            ChiScalarType::U64,
            ChiSecrecy::Public,
            ChiOverflowPolicy::Wrapping,
            ChiOrigin::None,
        );
        let helper_sum =
            builder.expr_binary(ChiBinaryOp::Add, helper_input, helper_bias, ChiOrigin::None);
        let helper_ret = builder.stmt_return(Some(helper_sum), ChiOrigin::None);
        let _private_id = builder.add_machine(MachineSpec {
            name: "secret_helper",
            is_public: false,
            parent_machine: None,
            parameters: &[helper_param],
            return_type: u64_wrapping,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: ChiRanking::None,
            body_stmts: &[helper_ret],
            origin: ChiOrigin::None,
        });
    }

    builder.set_entry_machine(compute_id);
    encode_chi(storage.view()).expect("encode Chi linear compute wire bytes")
}

/// Compile `CHI\0` wire bytes through the exact same `decode_and_admit_chi` ->
/// `compile_admitted_chi` -> `ForeignSharedLibrary` native pipeline used by
/// `ToolchainCompilerInvocationHost::compile_chi_to_native`.
fn compile_chi_wire_to_native_image(
    chi_wire_bytes: &[u8],
    profile: TargetProfile,
) -> (Vec<u8>, ChiCompiledProgram) {
    let environment = ReceivingEnvironment::new();
    let admitted = decode_and_admit_chi(chi_wire_bytes, &ChiDecodeLimits::default(), &environment)
        .expect("admit Chi wire bytes");
    let compiled = compile_admitted_chi(&admitted, &environment).expect("compile admitted Chi");
    let authorized = authorize_chi_program(&compiled).expect("authorize Chi program");

    let entry_id = compiled.entry();
    let entry_name = compiled
        .machines()
        .iter()
        .find_map(|(name, machine_id)| (*machine_id == entry_id).then_some(name.as_ref()))
        .unwrap_or("main");
    let is_macos = matches!(profile, TargetProfile::MacosArm64 | TargetProfile::MacosX64);
    let is_windows = matches!(
        profile,
        TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
    );
    let is_wasm = profile.is_wasm();
    let file_name = if is_macos {
        "libchi_module.dylib".to_owned()
    } else if is_windows {
        "chi_module.dll".to_owned()
    } else if is_wasm {
        "chi_module.wasm".to_owned()
    } else {
        "libchi_module.so".to_owned()
    };
    let export_name = if is_macos {
        format!("_{entry_name}").into_bytes()
    } else {
        entry_name.as_bytes().to_vec()
    };
    let application = NativeApplicationMetadata {
        foreign_shared_library: Some(ForeignSharedLibraryRequest {
            library_name: b"chi_module".to_vec(),
            file_name,
            exports: vec![ForeignSharedLibraryExportRequest {
                declaration_path: entry_name.to_owned(),
                target: ForeignSharedLibraryExportTarget::Function {
                    machine_id: entry_id.get(),
                },
                export_name,
                ordinal: None,
                section: Vec::new(),
            }],
        }),
        ..Default::default()
    };
    let installation = TargetProviderInstallation::new(
        compiled.psi().manifest().identity(),
        profile,
        Default::default(),
    );
    let output = compiler::compile(
        CompileRequest::Native {
            program: Program::Psi {
                program: authorized,
                target: NativeTarget {
                    profile,
                    installation,
                    requested_boundaries: Vec::new(),
                    application,
                    optimizations: &Default::default(),
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        CompileOptions::default(),
    )
    .expect("compile Chi program to native shared library");

    let native_product = match output.artifact {
        Artifact::Native(product) => product,
        Artifact::Psi(_) | Artifact::Runtime(_) => {
            panic!("expected native artifact from Chi native compilation")
        }
    };
    let image_bytes = if let Some(native) = native_product.retained_native_artifact() {
        native.image().output().bytes.to_vec()
    } else if let Some(elf) = native_product.retained_dynamic_elf_artifact() {
        elf.image().output().bytes.to_vec()
    } else if let Some(wasm) = native_product.retained_wasm_artifact() {
        wasm.wasm_bytes().to_vec()
    } else {
        panic!("unsupported Chi native container artifact");
    };
    (image_bytes, compiled)
}

fn mutate_macho_command_id(bytes: &mut [u8], from_id: u32, to_id: u32) {
    let command_count = u32::from_le_bytes(bytes[16..20].try_into().unwrap()) as usize;
    let mut cursor = 32usize;
    for _ in 0..command_count {
        let cmd = u32::from_le_bytes(bytes[cursor..cursor + 4].try_into().unwrap());
        let cmdsize =
            u32::from_le_bytes(bytes[cursor + 4..cursor + 8].try_into().unwrap()) as usize;
        if cmd == from_id {
            bytes[cursor..cursor + 4].copy_from_slice(&to_id.to_le_bytes());
            return;
        }
        cursor += cmdsize;
    }
    panic!("Mach-O load command {from_id:#x} not found in container");
}

fn inject_unauthorized_ambient_import(profile: TargetProfile, valid_image: &[u8]) -> Vec<u8> {
    let mut mutated = valid_image.to_vec();
    match profile.native_target().object_format {
        target::ObjectFormat::MachO => {
            // Mutate LC_ID_DYLIB (0x0d) -> LC_LOAD_DYLIB (0x0c) to inject a forbidden ambient dylib.
            mutate_macho_command_id(&mut mutated, 0x0d, 0x0c);
        }
        target::ObjectFormat::Elf => {
            // Replace first PT_DYNAMIC entry tag with DT_NEEDED (1).
            let phoff = u64::from_le_bytes(mutated[32..40].try_into().unwrap()) as usize;
            let phnum = u16::from_le_bytes(mutated[56..58].try_into().unwrap()) as usize;
            let mut dynamic_offset = None;
            for header_index in 0..phnum {
                let offset = phoff + header_index * 56;
                let p_type = u32::from_le_bytes(mutated[offset..offset + 4].try_into().unwrap());
                if p_type == 2 {
                    dynamic_offset = Some(u64::from_le_bytes(
                        mutated[offset + 8..offset + 16].try_into().unwrap(),
                    ) as usize);
                    break;
                }
            }
            let dyn_off = dynamic_offset.expect("ELF PT_DYNAMIC");
            mutated[dyn_off..dyn_off + 8].copy_from_slice(&1u64.to_le_bytes());
        }
        target::ObjectFormat::Coff => {
            // Set non-empty PE Import Directory (data directory index 1).
            let pe_offset = u32::from_le_bytes(mutated[0x3c..0x40].try_into().unwrap()) as usize;
            let import_dir = pe_offset + 24 + 112 + 8;
            mutated[import_dir..import_dir + 4].copy_from_slice(&0x2000u32.to_le_bytes());
            mutated[import_dir + 4..import_dir + 8].copy_from_slice(&40u32.to_le_bytes());
        }
        target::ObjectFormat::WasmModule
        | target::ObjectFormat::WasmComponent
        | target::ObjectFormat::AlphaTape => {
            unreachable!("native host target required")
        }
    }
    mutated
}

fn inject_unauthorized_constructor(profile: TargetProfile, valid_image: &[u8]) -> Vec<u8> {
    let mut mutated = valid_image.to_vec();
    match profile.native_target().object_format {
        target::ObjectFormat::MachO => {
            // Mutate LC_UUID (0x1b) -> LC_ROUTINES_64 (0x1a) to inject a forbidden constructor.
            mutate_macho_command_id(&mut mutated, 0x1b, 0x1a);
        }
        target::ObjectFormat::Elf => {
            // Replace first PT_DYNAMIC entry tag with DT_INIT_ARRAY (25).
            let phoff = u64::from_le_bytes(mutated[32..40].try_into().unwrap()) as usize;
            let phnum = u16::from_le_bytes(mutated[56..58].try_into().unwrap()) as usize;
            let mut dynamic_offset = None;
            for header_index in 0..phnum {
                let offset = phoff + header_index * 56;
                let p_type = u32::from_le_bytes(mutated[offset..offset + 4].try_into().unwrap());
                if p_type == 2 {
                    dynamic_offset = Some(u64::from_le_bytes(
                        mutated[offset + 8..offset + 16].try_into().unwrap(),
                    ) as usize);
                    break;
                }
            }
            let dyn_off = dynamic_offset.expect("ELF PT_DYNAMIC");
            mutated[dyn_off..dyn_off + 8].copy_from_slice(&25u64.to_le_bytes());
        }
        target::ObjectFormat::Coff => {
            // Set non-zero PE AddressOfEntryPoint (DllMain constructor).
            let pe_offset = u32::from_le_bytes(mutated[0x3c..0x40].try_into().unwrap()) as usize;
            let opt_offset = pe_offset + 24;
            mutated[opt_offset + 16..opt_offset + 20].copy_from_slice(&0x1000u32.to_le_bytes());
        }
        target::ObjectFormat::WasmModule
        | target::ObjectFormat::WasmComponent
        | target::ObjectFormat::AlphaTape => {
            unreachable!("native host target required")
        }
    }
    mutated
}

// ---------------------------------------------------------------------------
// 1. End-to-End Chi -> Psi -> Native Mach-O/ELF/PE -> W^X CodePlacement ->
//    ProviderLoader::load_provider -> Provider::get (Zero Unsafe, Zero dlopen)
// ---------------------------------------------------------------------------

#[test]
fn chi_to_psi_to_native_wx_provider_loader_end_to_end_and_replacement() {
    let scratch = TemporaryDirectory::create("chi-to-provider-wx-e2e", false).unwrap();
    let host_profile = TargetProfile::host();

    // Build two distinct CHI0 modules:
    //   v1: compute(value) = value *% 3 +% 7 (plus unexported private `secret_helper`)
    //   v2: compute(value) = value *% 10 +% 2
    let v1_chi_wire = build_chi_linear_compute_wire_bytes(3, 7, true);
    let v2_chi_wire = build_chi_linear_compute_wire_bytes(10, 2, false);

    // 1A. Cross-target Mach-O, ELF, and PE self-contained container decoding.
    let cross_targets = [
        (
            TargetProfile::MacosArm64,
            NativeImageContainerFormat::MachO64,
            "_compute",
        ),
        (
            TargetProfile::LinuxX64,
            NativeImageContainerFormat::Elf64,
            "compute",
        ),
        (
            TargetProfile::WindowsX64,
            NativeImageContainerFormat::Pe64,
            "compute",
        ),
    ];
    for (profile, expected_format, expected_symbol) in cross_targets {
        let (image_bytes, _compiled) = compile_chi_wire_to_native_image(&v1_chi_wire, profile);
        let decoded =
            decode_self_contained_native_image(profile, &image_bytes).unwrap_or_else(|error| {
                panic!(
                    "Chi native container failed decode for {}: {error}",
                    profile.target_name()
                )
            });
        assert_eq!(decoded.format, expected_format);
        assert!(
            decoded.find_export(expected_symbol).is_some(),
            "missing Chi export `{expected_symbol}` in {}",
            profile.target_name()
        );
    }

    // 1B. Direct host verification via ToolchainProviderLoaderHost:
    //     - v1 executes compute(10) == 37 on real W^X host silicon,
    //     - requesting unexported private `secret_helper` fails closed with 0 leaked pages,
    //     - v2 executes compute(10) == 102,
    //     - dropping host reclaims all OS placements cleanly.
    let (v1_host_image, v1_compiled) = compile_chi_wire_to_native_image(&v1_chi_wire, host_profile);
    let (v2_host_image, v2_compiled) = compile_chi_wire_to_native_image(&v2_chi_wire, host_profile);
    let v1_desc =
        native_realization_description_bytes(v1_compiled.psi(), host_profile, &v1_host_image);
    let v2_desc =
        native_realization_description_bytes(v2_compiled.psi(), host_profile, &v2_host_image);

    let ledger = StagedPlacementLedger::new();
    {
        let host = ToolchainProviderLoaderHost::with_ledger(ledger.clone());
        let compute_contract = single_compute_contract("compute");
        let era1 = host
            .load_native_or_psi_provider(ProviderLoadHostRequest {
                target_profile: host_profile,
                image_bytes: &v1_host_image,
                description_bytes: &v1_desc,
                expected_operations: &compute_contract,
            })
            .expect("load verified Chi v1 native provider");
        assert_eq!(era1.operation_count, 1);
        assert_eq!(host.accounting().live_placements, 1);
        assert_eq!(
            host.invoke_provider_operation(era1.era_pin, 0, &[10])
                .expect("invoke Chi v1 compute(10)"),
            37
        );

        // Private unexported helper `secret_helper` MUST be refused fail-closed!
        let private_contract = single_compute_contract("secret_helper");
        let private_result = host.load_native_or_psi_provider(ProviderLoadHostRequest {
            target_profile: host_profile,
            image_bytes: &v1_host_image,
            description_bytes: &v1_desc,
            expected_operations: &private_contract,
        });
        assert!(
            matches!(
                private_result,
                Err(ProviderLoadHostError::RequirementMismatch(_))
            ),
            "unexported private Chi machine MUST be refused, got: {private_result:?}"
        );
        assert_eq!(host.accounting().live_placements, 1);

        let era2 = host
            .load_native_or_psi_provider(ProviderLoadHostRequest {
                target_profile: host_profile,
                image_bytes: &v2_host_image,
                description_bytes: &v2_desc,
                expected_operations: &compute_contract,
            })
            .expect("load verified Chi v2 native provider");
        assert_eq!(host.accounting().live_placements, 2);
        assert_eq!(
            host.invoke_provider_operation(era2.era_pin, 0, &[10])
                .expect("invoke Chi v2 compute(10)"),
            102
        );
    }
    assert_eq!(ledger.snapshot().live_placements, 0);
    assert_eq!(ledger.snapshot().live_bytes, 0);
    assert_eq!(ledger.snapshot().quarantined_placements, 0);
    assert_eq!(ledger.snapshot().reclaimed_placements, 2);

    // 1C. Single live Omega guest program under
    //     `omega run --run-allow CompilerInvocation --run-allow ProviderLoader`:
    //     compiles BOTH v1 and v2 CHI0 wire modules IN-PROCESS via
    //     `CompilerInvocation::compile_chi_to_native`, installs each into W^X
    //     memory via `ProviderLoader::<MathOps>::load_provider`, invokes
    //     `ops.compute(10u64)` -> 37 (v1), sequentially replaces with v2, and
    //     invokes `ops.compute(10u64)` -> 102 (v2)!
    let (arch_variant, os_variant) = match host_profile {
        TargetProfile::MacosArm64 => ("Arm64", "MacOs"),
        TargetProfile::MacosX64 => ("X86_64", "MacOs"),
        TargetProfile::LinuxX64 => ("X86_64", "Linux"),
        TargetProfile::LinuxArm64 => ("Arm64", "Linux"),
        TargetProfile::WindowsX64 => ("X86_64", "Windows"),
        TargetProfile::WindowsArm64 => ("Arm64", "Windows"),
        other @ (TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator) => {
            panic!("unsupported host profile for live Chi-to-Provider test: {other:?}")
        }
    };

    let data_dir = scratch.path().join("chi_provider_data");
    fs::create_dir_all(&data_dir).unwrap();
    fs::write(data_dir.join("v1_chi.bin"), &v1_chi_wire).unwrap();
    fs::write(data_dir.join("v1_desc.bin"), &v1_desc).unwrap();
    fs::write(data_dir.join("v2_chi.bin"), &v2_chi_wire).unwrap();
    fs::write(data_dir.join("v2_desc.bin"), &v2_desc).unwrap();

    let guest_main = format!(
        r#"use {{omega}}/compiler/chi.omg;
use {{omega}}/compiler/compiler.omg;
use {{omega}}/language/core/authority/filesystem_authority.omg as fs_auth;
use {{omega}}/language/core/types/provider.omg as provider;
use {{system}}/filesystem/filesystem.omg as fs;
use {{system}}/filesystem/filesystem_host.omg as paths;

data ComputeFn = machine(value: u64) -> u64 reaches none;

data MathOps {{
    compute: ComputeFn;
}}

machine empty_diagnostic() -> |compiler|::CompileDiagnostic
    reaches none
{{
    |compiler|::CompileDiagnostic {{
        severity: |compiler|::CompileDiagnosticSeverity::Note,
        code: 0u32,
        origin: |chi|::ChiOrigin::None,
        byte_offset: 0u64,
        message_start: 0u32,
        message_len: 0u32
    }}
}}

machine compile_succeeded(status: |compiler|::CompileStatus) -> bool8
    reaches none
{{
    transition status {{
        |compiler|::CompileStatus::Succeeded -> true,
        |compiler|::CompileStatus::AdmissionRefused -> false,
        |compiler|::CompileStatus::CheckRefused -> false,
        |compiler|::CompileStatus::EmissionRefused -> false,
        |compiler|::CompileStatus::OutputBufferTooSmall -> false,
        |compiler|::CompileStatus::UnsupportedTarget -> false
    }}
}}

public machine main()
    blocks?
    crashes? Trap
    reaches |compiler|::CompilerInvocation
        + |fs_auth|::FilesystemContentRead
        + |fs_auth|::FilesystemContentWrite
        + |fs_auth|::FilesystemMetadataMutation
        + |fs_auth|::FilesystemNamespaceMutation
{{
    mutable chi_buffer: [u8; 4096];
    mutable native_buffer: [u8; 262144];
    mutable desc_buffer: [u8; 65536];
    mutable diagnostics: [|compiler|::CompileDiagnostic; 4] = [
        empty_diagnostic(),
        empty_diagnostic(),
        empty_diagnostic(),
        empty_diagnostic()
    ];
    mutable diag_text: [u8; 2048];

    let target: |compiler|::TargetEnvironment = |compiler|::TargetEnvironment {{
        architecture: |compiler|::TargetArchitecture::{arch_variant},
        operating_system: |compiler|::TargetOperatingSystem::{os_variant}
    }};
    let session: |compiler|::CompilerSession = |compiler|::open_session(target);

    // Era 1: compile v1 CHI0 -> native in-process, install via ProviderLoader, execute 10 * 3 + 7 == 37.
    let v1_chi_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v1_chi.bin" as + |paths|::Path, @mutable chi_buffer[..], 4096u64) {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{ crash Trap; }}
    }};
    let v1_desc_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v1_desc.bin" as + |paths|::Path, @mutable desc_buffer[..], 65536u64) {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{ crash Trap; }}
    }};
    match v1_chi_len <= 4096u64 && v1_desc_len <= 65536u64 {{
        true -> {{
            let v1_req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
                session,
                |chi|::ChiArtifact::WireBytes {{ bytes: @chi_buffer[0u64..v1_chi_len] }}
            );
            let v1_compiled: |compiler|::CompileResult = |compiler|::compile_chi_to_native(
                v1_req,
                @mutable native_buffer[..],
                @mutable diagnostics[..],
                @mutable diag_text[..]
            );
            match compile_succeeded(v1_compiled.status) && v1_compiled.output_bytes_written <= 262144u64 {{
                true -> {{
                    mutable loaded: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
                        @native_buffer[0u64..v1_compiled.output_bytes_written],
                        @desc_buffer[0u64..v1_desc_len]
                    );
                    let ops_v1: @MathOps = |provider|::get::<MathOps>(@loaded);
                    let result_v1: u64 = invoke ops_v1.compute(10u64);
                    match result_v1 == 37u64 {{
                        true -> {{}},
                        false -> {{ crash Trap; }}
                    }};

                    // Era 2: compile v2 CHI0 -> native in-process, sequentially replace `loaded`, execute 10 * 10 + 2 == 102.
                    let v2_chi_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v2_chi.bin" as + |paths|::Path, @mutable chi_buffer[..], 4096u64) {{
                        |fs|::IoResult::Ok {{ count }} -> count,
                        |fs|::IoResult::Error {{ kind as _ }} -> {{ crash Trap; }}
                    }};
                    let v2_desc_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v2_desc.bin" as + |paths|::Path, @mutable desc_buffer[..], 65536u64) {{
                        |fs|::IoResult::Ok {{ count }} -> count,
                        |fs|::IoResult::Error {{ kind as _ }} -> {{ crash Trap; }}
                    }};
                    match v2_chi_len <= 4096u64 && v2_desc_len <= 65536u64 {{
                        true -> {{
                            let v2_req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
                                session,
                                |chi|::ChiArtifact::WireBytes {{ bytes: @chi_buffer[0u64..v2_chi_len] }}
                            );
                            let v2_compiled: |compiler|::CompileResult = |compiler|::compile_chi_to_native(
                                v2_req,
                                @mutable native_buffer[..],
                                @mutable diagnostics[..],
                                @mutable diag_text[..]
                            );
                            match compile_succeeded(v2_compiled.status) && v2_compiled.output_bytes_written <= 262144u64 {{
                                true -> {{
                                    let next_provider: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
                                        @native_buffer[0u64..v2_compiled.output_bytes_written],
                                        @desc_buffer[0u64..v2_desc_len]
                                    );
                                    |provider|::replace::<MathOps>(@mutable loaded, move next_provider);
                                    let ops_v2: @MathOps = |provider|::get::<MathOps>(@loaded);
                                    let result_v2: u64 = invoke ops_v2.compute(10u64);
                                    match result_v2 == 102u64 {{
                                        true -> {{}},
                                        false -> {{ crash Trap; }}
                                    }};
                                }},
                                false -> {{ crash Trap; }}
                            }};
                        }},
                        false -> {{ crash Trap; }}
                    }};
                }},
                false -> {{ crash Trap; }}
            }};
        }},
        false -> {{ crash Trap; }}
    }};
}}
"#
    );

    let guest_dir = scratch.path().join("chi_guest");
    fs::create_dir_all(&guest_dir).unwrap();
    fs::write(
        guest_dir.join("build.omg"),
        host_guest_build_source("chi_provider_guest"),
    )
    .unwrap();
    fs::write(guest_dir.join("main.omg"), &guest_main).unwrap();

    let mount = format!("{}::/provider", data_dir.display());
    let run_out = run_omega(
        &guest_dir,
        &[
            "run",
            "--run-directories-readonly",
            &mount,
            "--run-allow",
            "CompilerInvocation",
            "--run-allow",
            "ProviderLoader",
            "build.omg",
        ],
    );
    assert!(
        run_out.status.success(),
        "live in-process Chi -> native -> W^X ProviderLoader execution failed:\n{}",
        format_output(&run_out)
    );
}

// ---------------------------------------------------------------------------
// 2. Multi-Method `Provider<R>` Trait Dispatch on Real W^X Native Code
// ---------------------------------------------------------------------------

#[test]
fn multi_method_provider_trait_dispatch_on_real_wx_native_code() {
    let scratch = TemporaryDirectory::create("multi-method-provider-wx", false).unwrap();
    let host_profile = TargetProfile::host();

    let (arith_image, arith_artifact) =
        build_arithmetic_provider_artifacts(scratch.path(), "arith_provider", host_profile);
    let arith_desc =
        native_realization_description_bytes(&arith_artifact, host_profile, &arith_image);

    let data_dir = scratch.path().join("arith_data");
    fs::create_dir_all(&data_dir).unwrap();
    fs::write(data_dir.join("image.bin"), &arith_image).unwrap();
    fs::write(data_dir.join("desc.bin"), &arith_desc).unwrap();

    let guest_main = r#"use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/types/provider.omg as provider;
use {system}/filesystem/filesystem.omg as fs;
use {system}/filesystem/filesystem_host.omg as paths;

data AddFn = machine(left: u64, right: u64) -> u64 reaches none;
data MulAddFn = machine(left: u64, right: u64, bias: u64) -> u64 reaches none;

data ArithmeticOps {
    add: AddFn;
    mul_add: MulAddFn;
}

public machine main()
    blocks?
    crashes? Trap
    reaches |fs_auth|::FilesystemContentRead
        + |fs_auth|::FilesystemContentWrite
        + |fs_auth|::FilesystemMetadataMutation
        + |fs_auth|::FilesystemNamespaceMutation
{
    mutable image_buffer: [u8; 65536];
    mutable desc_buffer: [u8; 65536];
    let image_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/image.bin" as + |paths|::Path, @mutable image_buffer[..], 65536u64) {
        |fs|::IoResult::Ok { count } -> count,
        |fs|::IoResult::Error { kind as _ } -> { crash Trap; }
    };
    let desc_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/desc.bin" as + |paths|::Path, @mutable desc_buffer[..], 65536u64) {
        |fs|::IoResult::Ok { count } -> count,
        |fs|::IoResult::Error { kind as _ } -> { crash Trap; }
    };
    match image_len <= 65536u64 && desc_len <= 65536u64 {
        true -> {
            let loaded: |provider|::Provider<ArithmeticOps> = |provider|::ProviderLoader::<ArithmeticOps>::load_provider(
                @image_buffer[0u64..image_len],
                @desc_buffer[0u64..desc_len]
            );
            let ops: @ArithmeticOps = |provider|::get::<ArithmeticOps>(@loaded);
            let sum_value: u64 = invoke ops.add(17u64, 25u64);
            let fused_value: u64 = invoke ops.mul_add(6u64, 7u64, 9u64);
            match sum_value == 42u64 && fused_value == 51u64 {
                true -> {},
                false -> { crash Trap; }
            };
        },
        false -> { crash Trap; }
    };
}
"#;

    let guest_dir = scratch.path().join("arith_guest");
    fs::create_dir_all(&guest_dir).unwrap();
    fs::write(
        guest_dir.join("build.omg"),
        host_guest_build_source("multi_method_guest"),
    )
    .unwrap();
    fs::write(guest_dir.join("main.omg"), guest_main).unwrap();

    let mount = format!("{}::/provider", data_dir.display());
    let run_out = run_omega(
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
    assert!(
        run_out.status.success(),
        "multi-method Provider<R> W^X native dispatch failed:\n{}",
        format_output(&run_out)
    );
}

// ---------------------------------------------------------------------------
// 3. Compile-Time Loan-Conflict Rejection Twin
//    (`wiki/spec/build/component_publication.md#owned-runtime-providers`)
// ---------------------------------------------------------------------------

#[test]
fn compile_time_loan_conflict_rejection_twin_for_owned_provider() {
    let scratch = TemporaryDirectory::create("provider-loan-conflict-twin", false).unwrap();
    let host_profile = TargetProfile::host();

    let (v1_image, v1_artifact) =
        build_math_provider_artifacts(scratch.path(), "loan_math_v1", 1, host_profile);
    let v1_desc = native_realization_description_bytes(&v1_artifact, host_profile, &v1_image);
    let (v2_image, v2_artifact) =
        build_math_provider_artifacts(scratch.path(), "loan_math_v2", 100, host_profile);
    let v2_desc = native_realization_description_bytes(&v2_artifact, host_profile, &v2_image);

    let data_dir = scratch.path().join("loan_data");
    fs::create_dir_all(&data_dir).unwrap();
    fs::write(data_dir.join("v1_image.bin"), &v1_image).unwrap();
    fs::write(data_dir.join("v1_desc.bin"), &v1_desc).unwrap();
    fs::write(data_dir.join("v2_image.bin"), &v2_image).unwrap();
    fs::write(data_dir.join("v2_desc.bin"), &v2_desc).unwrap();

    let loan_program_template = |invoke_block: &str| -> String {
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
    reaches |fs_auth|::FilesystemContentRead
        + |fs_auth|::FilesystemContentWrite
        + |fs_auth|::FilesystemMetadataMutation
        + |fs_auth|::FilesystemNamespaceMutation
{{
    mutable v1_image_buf: [u8; 65536];
    mutable v1_desc_buf: [u8; 65536];
    mutable v2_image_buf: [u8; 65536];
    mutable v2_desc_buf: [u8; 65536];

    let v1_img_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v1_image.bin" as + |paths|::Path, @mutable v1_image_buf[..], 65536u64) {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{ crash Trap; }}
    }};
    let v1_desc_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v1_desc.bin" as + |paths|::Path, @mutable v1_desc_buf[..], 65536u64) {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{ crash Trap; }}
    }};
    let v2_img_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v2_image.bin" as + |paths|::Path, @mutable v2_image_buf[..], 65536u64) {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{ crash Trap; }}
    }};
    let v2_desc_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/v2_desc.bin" as + |paths|::Path, @mutable v2_desc_buf[..], 65536u64) {{
        |fs|::IoResult::Ok {{ count }} -> count,
        |fs|::IoResult::Error {{ kind as _ }} -> {{ crash Trap; }}
    }};

    match v1_img_len <= 65536u64 && v1_desc_len <= 65536u64 && v2_img_len <= 65536u64 && v2_desc_len <= 65536u64 {{
        true -> {{
            mutable preview: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
                @v1_image_buf[0u64..v1_img_len],
                @v1_desc_buf[0u64..v1_desc_len]
            );
            let next: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
                @v2_image_buf[0u64..v2_img_len],
                @v2_desc_buf[0u64..v2_desc_len]
            );
{invoke_block}
        }},
        false -> {{ crash Trap; }}
    }};
}}
"#
        )
    };

    // Positive twin: invoke extracted callable BEFORE replacing `preview` via `|provider|::replace`.
    let positive_source = loan_program_template(
        r#"            let operations: @MathOps = |provider|::get::<MathOps>(@preview);
            let compute_fn: ComputeFn = operations.compute;
            let first: u64 = invoke compute_fn(41u64);
            |provider|::replace::<MathOps>(@mutable preview, move next);
            let second_ops: @MathOps = |provider|::get::<MathOps>(@preview);
            let second: u64 = invoke second_ops.compute(41u64);
            match first == 42u64 && second == 141u64 {
                true -> {},
                false -> { crash Trap; }
            };"#,
    );
    let positive_dir = scratch.path().join("positive_loan_twin");
    fs::create_dir_all(&positive_dir).unwrap();
    fs::write(
        positive_dir.join("build.omg"),
        host_guest_build_source("loan_positive"),
    )
    .unwrap();
    fs::write(positive_dir.join("main.omg"), &positive_source).unwrap();

    let mount = format!("{}::/provider", data_dir.display());
    let positive_run = run_omega(
        &positive_dir,
        &[
            "run",
            "--run-directories-readonly",
            &mount,
            "--run-allow",
            "ProviderLoader",
            "build.omg",
        ],
    );
    assert!(
        positive_run.status.success(),
        "positive owned-provider loan twin must compile and execute cleanly:\n{}",
        format_output(&positive_run)
    );

    // Negative twin A: exclusive replacement via `|provider|::replace(@mutable preview, move next)`
    // BEFORE invoking `compute_fn` extracted from `|provider|::get(@preview)` MUST be rejected at compile time!
    let negative_replace_source = loan_program_template(
        r#"            let operations: @MathOps = |provider|::get::<MathOps>(@preview);
            let compute_fn: ComputeFn = operations.compute;
            |provider|::replace::<MathOps>(@mutable preview, move next);
            let stale: u64 = invoke compute_fn(41u64);
            match stale == 42u64 {
                true -> {},
                false -> { crash Trap; }
            };"#,
    );
    let negative_replace_dir = scratch.path().join("negative_loan_replace_twin");
    fs::create_dir_all(&negative_replace_dir).unwrap();
    fs::write(
        negative_replace_dir.join("build.omg"),
        host_guest_build_source("loan_negative_replace"),
    )
    .unwrap();
    fs::write(
        negative_replace_dir.join("main.omg"),
        &negative_replace_source,
    )
    .unwrap();

    let negative_replace_check = run_omega(&negative_replace_dir, &["check", "build.omg"]);
    let negative_replace_text = format_output(&negative_replace_check);
    assert!(
        !negative_replace_check.status.success(),
        "negative owned-provider replace loan conflict MUST be rejected at compile time:\n{negative_replace_text}"
    );
    assert!(
        !negative_replace_text.contains("not allowed to write"),
        "negative replace twin must fail on loan/borrow conflict, not write-access policy:\n{negative_replace_text}"
    );

    // Negative twin B: moving `preview` BEFORE invoking `compute_fn` MUST also be rejected at compile time!
    let negative_move_source = loan_program_template(
        r#"            let operations: @MathOps = |provider|::get::<MathOps>(@preview);
            let compute_fn: ComputeFn = operations.compute;
            let _moved_out: |provider|::Provider<MathOps> = move preview;
            let stale: u64 = invoke compute_fn(41u64);
            let _keep_next: |provider|::Provider<MathOps> = move next;
            match stale == 42u64 {
                true -> {},
                false -> { crash Trap; }
            };"#,
    );
    let negative_move_dir = scratch.path().join("negative_loan_move_twin");
    fs::create_dir_all(&negative_move_dir).unwrap();
    fs::write(
        negative_move_dir.join("build.omg"),
        host_guest_build_source("loan_negative_move"),
    )
    .unwrap();
    fs::write(negative_move_dir.join("main.omg"), &negative_move_source).unwrap();

    let negative_move_check = run_omega(&negative_move_dir, &["check", "build.omg"]);
    let negative_move_text = format_output(&negative_move_check);
    assert!(
        !negative_move_check.status.success(),
        "negative owned-provider move loan conflict MUST be rejected at compile time:\n{negative_move_text}"
    );

    // Negative twin C: direct external mutation of `preview.storage.installation.handle` MUST still fail closed!
    let negative_tamper_source = loan_program_template(
        r#"            preview.storage.installation.handle = 0u64;
            let _keep_next: |provider|::Provider<MathOps> = move next;"#,
    );
    let negative_tamper_dir = scratch.path().join("negative_handle_tamper_twin");
    fs::create_dir_all(&negative_tamper_dir).unwrap();
    fs::write(
        negative_tamper_dir.join("build.omg"),
        host_guest_build_source("loan_negative_tamper"),
    )
    .unwrap();
    fs::write(
        negative_tamper_dir.join("main.omg"),
        &negative_tamper_source,
    )
    .unwrap();

    let negative_tamper_check = run_omega(&negative_tamper_dir, &["check", "build.omg"]);
    assert!(
        !negative_tamper_check.status.success(),
        "direct external mutation of ProviderInstallation.handle MUST be rejected at compile time:\n{}",
        format_output(&negative_tamper_check)
    );
}

// ---------------------------------------------------------------------------
// 4. Sequential Replacement, Failed-Replacement Preservation & Zero-Leak
//    `StagedPlacementAccounting` Proof
// ---------------------------------------------------------------------------

#[test]
fn sequential_replacement_failed_candidate_preservation_and_zero_leak_accounting() {
    let scratch = TemporaryDirectory::create("provider-accounting-proof", false).unwrap();
    let host_profile = TargetProfile::host();

    let (era1_image, era1_artifact) =
        build_math_provider_artifacts(scratch.path(), "acct_era1", 1, host_profile);
    let era1_desc = native_realization_description_bytes(&era1_artifact, host_profile, &era1_image);

    let (era2_image, era2_artifact) =
        build_math_provider_artifacts(scratch.path(), "acct_era2", 100, host_profile);
    let era2_desc = native_realization_description_bytes(&era2_artifact, host_profile, &era2_image);

    let ledger = StagedPlacementLedger::new();
    let compute_contract = single_compute_contract("compute");

    {
        let host = ToolchainProviderLoaderHost::with_ledger(ledger.clone());

        // Step 1: Load Era 1 and verify accounting.
        let era1 = host
            .load_native_or_psi_provider(ProviderLoadHostRequest {
                target_profile: host_profile,
                image_bytes: &era1_image,
                description_bytes: &era1_desc,
                expected_operations: &compute_contract,
            })
            .expect("load Era 1 native provider");
        assert_eq!(
            host.invoke_provider_operation(era1.era_pin, 0, &[41])
                .expect("invoke Era 1"),
            42
        );
        let after_era1 = host.accounting();
        assert_eq!(after_era1.live_placements, 1);
        assert!(after_era1.live_bytes > 0);
        assert_eq!(after_era1.quarantined_placements, 0);
        assert_eq!(after_era1.reclaimed_placements, 0);

        // Step 2: Attempt tampered Era 2 candidate -> fails closed, Era 1 stays live & callable, 0 pages leaked.
        let mut tampered_era2 = era2_image.clone();
        let last_byte_index = tampered_era2.len() - 1;
        tampered_era2[last_byte_index] ^= 0xff;
        let tampered_result = host.load_native_or_psi_provider(ProviderLoadHostRequest {
            target_profile: host_profile,
            image_bytes: &tampered_era2,
            description_bytes: &era2_desc,
            expected_operations: &compute_contract,
        });
        assert!(
            matches!(
                tampered_result,
                Err(ProviderLoadHostError::DigestMismatch(_))
            ),
            "tampered Era 2 MUST fail with DigestMismatch, got: {tampered_result:?}"
        );
        assert_eq!(
            host.invoke_provider_operation(era1.era_pin, 0, &[41])
                .expect("Era 1 must remain callable after failed replacement"),
            42
        );
        let after_failed_tamper = host.accounting();
        assert_eq!(after_failed_tamper.live_placements, 1);
        assert_eq!(after_failed_tamper.live_bytes, after_era1.live_bytes);
        assert_eq!(after_failed_tamper.quarantined_placements, 0);

        // Also attempt wrong-contract Era 2 -> fails closed with 0 leaked pages.
        let wrong_contract = single_compute_contract("nonexistent_method");
        let wrong_contract_result = host.load_native_or_psi_provider(ProviderLoadHostRequest {
            target_profile: host_profile,
            image_bytes: &era2_image,
            description_bytes: &era2_desc,
            expected_operations: &wrong_contract,
        });
        assert!(
            matches!(
                wrong_contract_result,
                Err(ProviderLoadHostError::RequirementMismatch(_))
            ),
            "wrong contract MUST fail with RequirementMismatch, got: {wrong_contract_result:?}"
        );
        assert_eq!(host.accounting().live_placements, 1);

        // Step 3: Load valid Era 2, verify both eras, then retire Era 1.
        let era2 = host
            .load_native_or_psi_provider(ProviderLoadHostRequest {
                target_profile: host_profile,
                image_bytes: &era2_image,
                description_bytes: &era2_desc,
                expected_operations: &compute_contract,
            })
            .expect("load valid Era 2 native provider");
        assert_eq!(host.accounting().live_placements, 2);
        assert_eq!(
            host.invoke_provider_operation(era2.era_pin, 0, &[41])
                .expect("invoke Era 2"),
            141
        );

        let retirement = host
            .retire_provider(era1.era_pin)
            .expect("retire Era 1 cleanly");
        assert_eq!(retirement.era_pin, era1.era_pin);
        assert!(!retirement.quarantined);
        let after_retire = host.accounting();
        assert_eq!(after_retire.live_placements, 1);
        assert_eq!(after_retire.reclaimed_placements, 1);
        assert!(after_retire.reclaimed_bytes > 0);
        assert_eq!(after_retire.quarantined_placements, 0);

        // Invoking retired Era 1 MUST fail closed with RetiredEra.
        let retired_invoke = host.invoke_provider_operation(era1.era_pin, 0, &[41]);
        assert_eq!(
            retired_invoke,
            Err(ProviderInvokeError::RetiredEra(era1.era_pin))
        );
        // Era 2 remains callable.
        assert_eq!(
            host.invoke_provider_operation(era2.era_pin, 0, &[41])
                .expect("Era 2 stays callable after Era 1 retirement"),
            141
        );
    }

    // Step 4: After dropping ToolchainProviderLoaderHost, ALL OS placements are reclaimed!
    let final_accounting = ledger.snapshot();
    assert_eq!(final_accounting.live_placements, 0);
    assert_eq!(final_accounting.live_bytes, 0);
    assert_eq!(final_accounting.quarantined_placements, 0);
    assert_eq!(final_accounting.quarantined_bytes, 0);
    assert_eq!(final_accounting.reclaimed_placements, 2);
    assert!(final_accounting.reclaimed_bytes > 0);
}

// ---------------------------------------------------------------------------
// 5. Unauthorized Native Code Rejection THROUGH LIVE `ProviderLoader::load_provider`
// ---------------------------------------------------------------------------

#[test]
fn unauthorized_native_image_rejected_through_live_provider_loader_with_zero_leaks() {
    let scratch = TemporaryDirectory::create("provider-unauthorized-native", false).unwrap();
    let host_profile = TargetProfile::host();

    let (valid_image, valid_artifact) =
        build_math_provider_artifacts(scratch.path(), "unauth_base", 1, host_profile);

    // Inject BOTH an unauthorized ambient import (LC_LOAD_DYLIB / DT_NEEDED / PE Import Dir)
    // AND an unauthorized constructor (LC_ROUTINES_64 / DT_INIT_ARRAY / PE AddressOfEntryPoint),
    // and bind EACH unauthorized image's exact BLAKE3 realization_identity into a freshly
    // signed OMGCMPD0 component description so the digest check passes!
    let unauthorized_ambient_image = inject_unauthorized_ambient_import(host_profile, &valid_image);
    let unauthorized_ambient_desc = native_realization_description_bytes(
        &valid_artifact,
        host_profile,
        &unauthorized_ambient_image,
    );

    let unauthorized_ctor_image = inject_unauthorized_constructor(host_profile, &valid_image);
    let unauthorized_ctor_desc = native_realization_description_bytes(
        &valid_artifact,
        host_profile,
        &unauthorized_ctor_image,
    );

    // 5A. Direct ToolchainProviderLoaderHost verification: MUST return UnauthorizedNativeImage
    //     with 0 leaked OS placements!
    let ledger = StagedPlacementLedger::new();
    let compute_contract = single_compute_contract("compute");
    {
        let host = ToolchainProviderLoaderHost::with_ledger(ledger.clone());
        let ambient_err = host.load_native_or_psi_provider(ProviderLoadHostRequest {
            target_profile: host_profile,
            image_bytes: &unauthorized_ambient_image,
            description_bytes: &unauthorized_ambient_desc,
            expected_operations: &compute_contract,
        });
        assert!(
            matches!(
                ambient_err,
                Err(ProviderLoadHostError::UnauthorizedNativeImage(_))
            ),
            "ambient import container MUST be refused with UnauthorizedNativeImage, got: {ambient_err:?}"
        );
        assert_eq!(host.accounting().live_placements, 0);
        assert_eq!(host.accounting().live_bytes, 0);

        let ctor_err = host.load_native_or_psi_provider(ProviderLoadHostRequest {
            target_profile: host_profile,
            image_bytes: &unauthorized_ctor_image,
            description_bytes: &unauthorized_ctor_desc,
            expected_operations: &compute_contract,
        });
        assert!(
            matches!(
                ctor_err,
                Err(ProviderLoadHostError::UnauthorizedNativeImage(_))
            ),
            "constructor container MUST be refused with UnauthorizedNativeImage, got: {ctor_err:?}"
        );
        assert_eq!(host.accounting().live_placements, 0);
        assert_eq!(host.accounting().live_bytes, 0);
    }
    assert_eq!(ledger.snapshot().live_placements, 0);
    assert_eq!(ledger.snapshot().live_bytes, 0);
    assert_eq!(ledger.snapshot().quarantined_placements, 0);

    // 5B. Live `omega run --run-allow ProviderLoader` verification for both unauthorized images.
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
    reaches |fs_auth|::FilesystemContentRead
        + |fs_auth|::FilesystemContentWrite
        + |fs_auth|::FilesystemMetadataMutation
        + |fs_auth|::FilesystemNamespaceMutation
{
    mutable image_buffer: [u8; 65536];
    mutable desc_buffer: [u8; 65536];
    let image_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/image.bin" as + |paths|::Path, @mutable image_buffer[..], 65536u64) {
        |fs|::IoResult::Ok { count } -> count,
        |fs|::IoResult::Error { kind as _ } -> { crash Trap; }
    };
    let desc_len: u64 = match blocks? |fs|::Filesystem::read_all("/provider/desc.bin" as + |paths|::Path, @mutable desc_buffer[..], 65536u64) {
        |fs|::IoResult::Ok { count } -> count,
        |fs|::IoResult::Error { kind as _ } -> { crash Trap; }
    };
    match image_len <= 65536u64 && desc_len <= 65536u64 {
        true -> {
            let loaded: |provider|::Provider<MathOps> = |provider|::ProviderLoader::<MathOps>::load_provider(
                @image_buffer[0u64..image_len],
                @desc_buffer[0u64..desc_len]
            );
            let ops: @MathOps = |provider|::get::<MathOps>(@loaded);
            _ = invoke ops.compute(41u64);
        },
        false -> { crash Trap; }
    };
}
"#;

    let guest_dir = scratch.path().join("unauth_guest");
    fs::create_dir_all(&guest_dir).unwrap();
    fs::write(
        guest_dir.join("build.omg"),
        host_guest_build_source("unauth_guest"),
    )
    .unwrap();
    fs::write(guest_dir.join("main.omg"), guest_main).unwrap();

    let data_dir = scratch.path().join("unauth_data");
    fs::create_dir_all(&data_dir).unwrap();
    let mount = format!("{}::/provider", data_dir.display());

    for (label, image_bytes, desc_bytes) in [
        (
            "ambient import",
            &unauthorized_ambient_image,
            &unauthorized_ambient_desc,
        ),
        (
            "constructor",
            &unauthorized_ctor_image,
            &unauthorized_ctor_desc,
        ),
    ] {
        fs::write(data_dir.join("image.bin"), image_bytes).unwrap();
        fs::write(data_dir.join("desc.bin"), desc_bytes).unwrap();
        let run_out = run_omega(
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
        let output_text = format_output(&run_out);
        assert!(
            !run_out.status.success() && !output_text.contains("Psi compile FAILED"),
            "unauthorized {label} native image with valid digest MUST trap at runtime:\n{output_text}"
        );
    }
}
