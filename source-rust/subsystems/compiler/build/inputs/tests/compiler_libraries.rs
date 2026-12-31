// Integration tests for offline `{omega}/compiler/{chi,psi,compiler}.omg`
// toolchain mount resolution, authentication, fail-closed missing imports, and
// anti-spoofing guarantees across both Build and Product scopes.

use artifacts::compile_timings::CompileTimings;
use language_core::bundled_files::CompilerLibraryFile;
use package_compilation::source_assembly::{
    AssembledSyntax, CapturedBuildEntry, ImmutableSourceParseCheckpoint, ProjectCore,
};
use package_compilation::source_imports::bundled_compiler_root;
use platform_custody::temporary_directory::TemporaryDirectory;
use source_admission::SourceOrigin;
use source_provenance::DependencyScope;
use std::path::Path;

fn ensure_worktree_library_root() {
    let library_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../source/library")
        .canonicalize()
        .expect("workspace source/library exists");
    let _ = package_compilation::toolchain_library::configure(&library_root);
}

fn assemble_product_from_main(
    main_path: &Path,
    project: &mut ProjectCore,
) -> Result<AssembledSyntax, Vec<diagnostics::Diagnostic>> {
    let mut catalogue = source_compiler::CompilationSources::default();
    let mut timings = CompileTimings::default();
    let checkpoint = ImmutableSourceParseCheckpoint::prepare_in_project(
        CapturedBuildEntry::Initial(main_path),
        None,
        None,
        project,
        &mut timings,
        &mut catalogue,
    )?;
    let (_, mut build) =
        checkpoint.assemble(None, &Default::default(), &mut timings, &mut catalogue)?;
    let continuation = build
        .product_sources
        .take()
        .expect("direct main.omg keeps deferred Product continuation");
    let (_, product) = continuation.assemble(
        None,
        Default::default(),
        &[],
        &[],
        &Default::default(),
        &mut timings,
        &mut catalogue,
    )?;
    Ok(product)
}

fn assemble_build_from_script(
    build_path: &Path,
    project: &mut ProjectCore,
) -> Result<AssembledSyntax, Vec<diagnostics::Diagnostic>> {
    let mut catalogue = source_compiler::CompilationSources::default();
    let mut timings = CompileTimings::default();
    let checkpoint = ImmutableSourceParseCheckpoint::prepare_in_project(
        CapturedBuildEntry::Initial(build_path),
        None,
        None,
        project,
        &mut timings,
        &mut catalogue,
    )?;
    let (_, build) =
        checkpoint.assemble(None, &Default::default(), &mut timings, &mut catalogue)?;
    Ok(build)
}

fn check_product_syntax(assembled: &AssembledSyntax) {
    let mut timings = CompileTimings::default();
    let stage = source_compiler::StageSource {
        parsed: std::sync::Arc::new(assembled.parsed.clone()),
        product: source_compiler::compile_product::ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: semantic_vocabulary::source_selections::ProductTarget::MacosArm64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: None,
            root_binding_requests: &[],
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms: 64,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        },
    };
    source_compiler::check(stage, &mut timings)
        .expect("full source-to-psi product check should succeed");
}

fn check_build_syntax(assembled: &AssembledSyntax) {
    let mut timings = CompileTimings::default();
    let stage = assembled
        .build_stage_source()
        .expect("build stage source should exist");
    stage
        .prepare_side_table(&Default::default(), &mut timings)
        .expect("Build stage side-table checking should succeed");
}

#[test]
fn product_and_build_import_chi_offline_under_reaches_none_with_zero_compiler_linkage() {
    ensure_worktree_library_root();
    let compiler_root = bundled_compiler_root().expect("bundled compiler root resolves");

    let directory = TemporaryDirectory::create("chi-offline-builder-only", false).unwrap();
    let main_path = directory.path().join("main.omg");
    std::fs::write(
        &main_path,
        r#"use {omega}/compiler/chi.omg as chi;

public machine build_scalar_header() -> u32
    reaches none
{
    mutable header_bytes: [u8; 12];
    let write_result: |chi|::ChiWireWriteResult = |chi|::write_wire_header(@mutable header_bytes[..], 0u64);
    let version: u32 = match write_result {
        |chi|::ChiWireWriteResult::BufferTooSmall -> 0u32,
        |chi|::ChiWireWriteResult::Ok { next_offset as _ } -> {
            let inspect_result: |chi|::ChiWireHeaderResult = |chi|::inspect_wire_header(@header_bytes[..]);
            match inspect_result {
                |chi|::ChiWireHeaderResult::Ok { header } -> header.format_version,
                |chi|::ChiWireHeaderResult::Truncated -> 0u32,
                |chi|::ChiWireHeaderResult::InvalidMagic -> 0u32,
                |chi|::ChiWireHeaderResult::UnsupportedVersion { found_version as _ } -> 0u32,
                |chi|::ChiWireHeaderResult::NonZeroFlags { found_flags as _ } -> 0u32
            }
        }
    };
    version
}
"#,
    )
    .unwrap();

    let mut project = ProjectCore::default();
    let product = assemble_product_from_main(&main_path, &mut project)
        .expect("Product importing {omega}/compiler/chi.omg must assemble offline");

    let chi_files: Vec<_> = product
        .parsed
        .files
        .selected_files()
        .filter(|file| {
            file.dependency_scope == DependencyScope::Product
                && file.path.as_ref() == compiler_root.join("chi.omg").as_path()
        })
        .collect();
    assert_eq!(chi_files.len(), 1, "expected exactly one Product chi.omg");
    assert_eq!(chi_files[0].origin, SourceOrigin::ToolchainLibrary);
    assert_eq!(chi_files[0].package_identity, None);
    assert_eq!(
        product
            .parsed
            .files
            .compiler_library_file(chi_files[0].source_id),
        Some(CompilerLibraryFile::Chi)
    );

    // Builder-only consumer must have ZERO linkage to compiler.omg or psi.omg.
    assert!(
        !product.parsed.files.selected_files().any(|file| {
            matches!(
                product.parsed.files.compiler_library_file(file.source_id),
                Some(CompilerLibraryFile::Psi | CompilerLibraryFile::Compiler)
            )
        }),
        "builder-only consumer must not admit psi.omg or compiler.omg"
    );
    check_product_syntax(&product);

    // Build scope must also resolve and check {omega}/compiler/chi.omg offline.
    let build_dir = TemporaryDirectory::create("chi-offline-build-scope", false).unwrap();
    let build_path = build_dir.path().join("build.omg");
    std::fs::write(
        &build_path,
        r#"use {omega}/compiler/chi.omg as chi;

machine build(builder: @mutable BuildPlan) {
    let tag: u8 = |chi|::scalar_type_wire_tag(|chi|::ChiScalarType::U64);
    let _is_five: bool8 = tag == 5u8;
    builder.product = BuildProduct::Package { name: "chi_build_consumer" };
}
"#,
    )
    .unwrap();
    let build = assemble_build_from_script(&build_path, &mut project)
        .expect("Build script importing {omega}/compiler/chi.omg must assemble offline");
    let build_chi = build
        .parsed
        .files
        .selected_files()
        .find(|file| {
            file.dependency_scope == DependencyScope::Build
                && file.path.as_ref() == compiler_root.join("chi.omg").as_path()
        })
        .expect("Build scope must admit {omega}/compiler/chi.omg");
    assert_eq!(build_chi.origin, SourceOrigin::ToolchainLibrary);
    assert_eq!(
        build
            .parsed
            .files
            .compiler_library_file(build_chi.source_id),
        Some(CompilerLibraryFile::Chi)
    );
    check_build_syntax(&build);
}

#[test]
fn psi_and_compiler_interfaces_resolve_and_type_check_in_product_and_build() {
    ensure_worktree_library_root();
    let directory = TemporaryDirectory::create("psi-and-compiler-interfaces", false).unwrap();
    let main_path = directory.path().join("main.omg");
    std::fs::write(
        &main_path,
        r#"use {omega}/compiler/chi.omg as chi;
use {omega}/compiler/psi.omg as psi;
use {omega}/compiler/compiler.omg as compiler;

public machine inspect_interfaces(
    psi_bytes: @[u8],
    chi_bytes: @[u8]
) -> bool8
    reaches none
{
    let psi_header: |psi|::PsiHeaderInspection = |psi|::inspect_psi_header(psi_bytes);
    let chi_artifact: |chi|::ChiArtifact = |chi|::wrap_wire_bytes(chi_bytes);
    let session: |compiler|::CompilerSession = |compiler|::CompilerSession {
        session_token: 0u64,
        target: |compiler|::TargetEnvironment {
            architecture: |compiler|::TargetArchitecture::Arm64,
            operating_system: |compiler|::TargetOperatingSystem::MacOs
        }
    };
    let request: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(session, chi_artifact);
    let psi_ok: bool8 = match psi_header {
        |psi|::PsiHeaderInspection::Ok { header as _ } -> true,
        |psi|::PsiHeaderInspection::Truncated -> false,
        |psi|::PsiHeaderInspection::InvalidMagic -> false,
        |psi|::PsiHeaderInspection::UnsupportedFormatMarker { found_marker as _ } -> false,
        |psi|::PsiHeaderInspection::UnsupportedVocabularyMarker { found_marker as _ } -> false
    };
    psi_ok && request.require_deterministic_output
}
"#,
    )
    .unwrap();

    let mut project = ProjectCore::default();
    let product = assemble_product_from_main(&main_path, &mut project)
        .expect("Product importing chi, psi, and compiler must assemble");

    for expected in CompilerLibraryFile::ALL {
        assert!(
            product.parsed.files.selected_files().any(|file| {
                file.dependency_scope == DependencyScope::Product
                    && file.origin == SourceOrigin::ToolchainLibrary
                    && product.parsed.files.compiler_library_file(file.source_id) == Some(expected)
            }),
            "missing authenticated Product compiler library {expected:?}"
        );
    }
    check_product_syntax(&product);
}

#[test]
fn missing_compiler_library_fails_closed_in_both_build_and_product_scopes() {
    ensure_worktree_library_root();
    let mut project = ProjectCore::default();

    // Even when a project-local `compiler/nonexistent.omg` exists, `{omega}/compiler/nonexistent.omg`
    // MUST fail closed and never search project directories or attempt a Git fetch.
    let product_dir = TemporaryDirectory::create("missing-compiler-lib-product", false).unwrap();
    std::fs::create_dir_all(product_dir.path().join("compiler")).unwrap();
    std::fs::write(
        product_dir.path().join("compiler/nonexistent.omg"),
        "public machine spoof() {}\n",
    )
    .unwrap();
    let main_path = product_dir.path().join("main.omg");
    std::fs::write(
        &main_path,
        "use {omega}/compiler/nonexistent.omg as missing;\npublic machine entry() { |missing|::spoof(); }\n",
    )
    .unwrap();

    let product_errors = assemble_product_from_main(&main_path, &mut project)
        .err()
        .expect("missing {omega}/compiler/nonexistent.omg must fail closed in Product scope");
    assert!(
        product_errors.iter().any(|diagnostic| {
            diagnostic.refusal_kind
                == Some(diagnostics::RefusalKind::Build(
                    diagnostics::BuildRefusalKind::SourceImportInvalid,
                ))
        }),
        "expected SourceImportInvalid refusal, got {product_errors:?}"
    );

    let build_dir = TemporaryDirectory::create("missing-compiler-lib-build", false).unwrap();
    std::fs::create_dir_all(build_dir.path().join("compiler")).unwrap();
    std::fs::write(
        build_dir.path().join("compiler/nonexistent.omg"),
        "public machine spoof() {}\n",
    )
    .unwrap();
    let build_path = build_dir.path().join("build.omg");
    std::fs::write(
        &build_path,
        r#"use {omega}/compiler/nonexistent.omg as missing;
machine build(builder: @mutable BuildPlan) {
    |missing|::spoof();
    builder.product = BuildProduct::Package { name: "missing_compiler_build" };
}
"#,
    )
    .unwrap();

    let build_errors = assemble_build_from_script(&build_path, &mut project)
        .err()
        .expect("missing {omega}/compiler/nonexistent.omg must fail closed in Build scope");
    assert!(
        build_errors.iter().any(|diagnostic| {
            diagnostic.refusal_kind
                == Some(diagnostics::RefusalKind::Build(
                    diagnostics::BuildRefusalKind::SourceImportInvalid,
                ))
        }),
        "expected SourceImportInvalid refusal in Build scope, got {build_errors:?}"
    );
}

#[test]
fn project_local_compiler_chi_cannot_spoof_toolchain_compiler_chi() {
    ensure_worktree_library_root();
    let compiler_root = bundled_compiler_root().expect("bundled compiler root resolves");
    let real_chi_bytes = std::fs::read_to_string(compiler_root.join("chi.omg")).unwrap();

    let directory = TemporaryDirectory::create("compiler-chi-anti-spoof", false).unwrap();
    std::fs::create_dir_all(directory.path().join("compiler")).unwrap();
    // Place a byte-identical copy of toolchain `chi.omg` in the project directory.
    std::fs::write(directory.path().join("compiler/chi.omg"), &real_chi_bytes).unwrap();
    let main_path = directory.path().join("main.omg");
    std::fs::write(
        &main_path,
        r#"use {omega}/compiler/chi.omg as toolchain_chi;
use compiler/chi.omg as local_chi;

public machine verify_both() -> u8
    reaches none
{
    let toolchain_tag: u8 = |toolchain_chi|::scalar_type_wire_tag(|toolchain_chi|::ChiScalarType::U32);
    let local_tag: u8 = |local_chi|::scalar_type_wire_tag(|local_chi|::ChiScalarType::U32);
    toolchain_tag +| local_tag
}
"#,
    )
    .unwrap();

    let mut project = ProjectCore::default();
    let product = assemble_product_from_main(&main_path, &mut project)
        .expect("project importing both toolchain and local compiler/chi.omg should assemble");

    let canonical_local = directory
        .path()
        .join("compiler/chi.omg")
        .canonicalize()
        .unwrap();
    let canonical_toolchain = compiler_root.join("chi.omg");
    assert_ne!(canonical_local, canonical_toolchain);

    let toolchain_file = product
        .parsed
        .files
        .selected_files()
        .find(|file| {
            file.dependency_scope == DependencyScope::Product
                && file.path.as_ref() == canonical_toolchain.as_path()
        })
        .expect("toolchain {omega}/compiler/chi.omg must be admitted");
    assert_eq!(toolchain_file.origin, SourceOrigin::ToolchainLibrary);
    assert_eq!(
        product
            .parsed
            .files
            .compiler_library_file(toolchain_file.source_id),
        Some(CompilerLibraryFile::Chi)
    );

    let local_file = product
        .parsed
        .files
        .selected_files()
        .find(|file| {
            file.dependency_scope == DependencyScope::Product
                && file.path.as_ref() == canonical_local.as_path()
        })
        .expect("project-local compiler/chi.omg must remain separate");
    assert_eq!(local_file.origin, SourceOrigin::User);
    assert_eq!(
        product
            .parsed
            .files
            .compiler_library_file(local_file.source_id),
        None,
        "project-local compiler/chi.omg must NEVER authenticate as a toolchain compiler library"
    );
    check_product_syntax(&product);
}
