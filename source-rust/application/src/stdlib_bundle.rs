//! Explicit emission of shipped Format 332 bundled `omega::` stdlib `.psi`
//! artifacts (`<out>/build/<pkg>.psi` and `<out>/product/<target>/<pkg>.psi`).
//!
//! Run the `emit_stdlib_psi` example to emit per-package Build and Product
//! artifacts and a target-specific core Product. Each emission reads live
//! sources from `source/library`, binds
//! every artifact with `compiler_identity::compiler_identity()` + live BLAKE3
//! `source_digest` + whole-file BLAKE3, writes atomically, and self-verifies
//! each emitted file via zero-copy `MappedPsiFile::open`.

use package_compilation::stdlib_bundle::{self, StdlibProduct};
use source_compiler::compile_product::compile_product_via_side_tables_with_proof_session;
use std::path::{Path, PathBuf};
use target::TargetProfile;
use terminal_codec::{CanonicalTerminalArtifact, MappedPsiFile, TerminalPublication};

/// Summary of emitted stdlib `.psi` artifacts.
#[derive(Debug, Clone)]
pub struct EmittedStdlibBundle {
    pub build_artifacts: Vec<(String, PathBuf, usize)>,
    pub product_artifacts: Vec<(String, String, PathBuf, usize)>,
}

fn write_atomic(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .ok_or_else(|| format!("invalid output path {}", path.display()))?;
    std::fs::create_dir_all(parent)
        .map_err(|error| format!("cannot create directory {}: {error}", parent.display()))?;
    let temp = parent.join(format!(
        ".{}.tmp-{}",
        path.file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("stdlib"),
        std::process::id()
    ));
    std::fs::write(&temp, bytes)
        .map_err(|error| format!("cannot write {}: {error}", temp.display()))?;
    if path.exists() {
        let _ = std::fs::remove_file(path);
    }
    std::fs::rename(&temp, path).map_err(|error| {
        let _ = std::fs::remove_file(&temp);
        format!(
            "cannot rename {} -> {}: {error}",
            temp.display(),
            path.display()
        )
    })
}

/// Emits verified Format 332 Build and Product stdlib `.psi` bundles for all
/// packages listed in `source/library/packages.tsv` into `output_dir`.
pub fn emit_stdlib_bundle(
    output_dir: &Path,
    targets: &[TargetProfile],
) -> Result<EmittedStdlibBundle, String> {
    let owned_dir = output_dir.to_path_buf();
    let owned_targets = targets.to_vec();
    worker_budget::within_budget(move || {
        stdlib_bundle::with_stdlib_psi_disabled(|| {
            emit_stdlib_bundle_inner(&owned_dir, &owned_targets)
        })
    })
}

fn emit_stdlib_bundle_inner(
    output_dir: &Path,
    targets: &[TargetProfile],
) -> Result<EmittedStdlibBundle, String> {
    let library_root = package_compilation::toolchain_library::root()?;
    let catalog = stdlib_bundle::bundled_package_entries(&library_root)?;
    if catalog.iter().any(|(name, _)| {
        [StdlibProduct::Core, StdlibProduct::Buffers]
            .iter()
            .any(|product| product.name().eq_ignore_ascii_case(name))
    }) {
        return Err("bundled package name collides with a standard library inventory".into());
    }
    let compiler_id = compiler_identity::compiler_identity();

    let mut build_artifacts = Vec::new();
    let mut product_artifacts = Vec::new();

    // 1. Emit Build `.psi` for every bundled package without cross-package
    //    Build-time imports (e.g. `system`, `hardware`, `allocation`).
    for (package_name, directory) in &catalog {
        let package_dir = library_root.join(directory);
        let build_omg = package_dir.join("build.omg");
        if !build_omg.is_file() {
            continue;
        }
        let capture = package_compilation::capture_anonymous_compilation_source(&package_dir)
            .map_err(|rows| diagnostics::join_messages(&rows))?;
        let mut project_core = package_compilation::source_assembly::ProjectCore::default();
        let mut catalogue = source_compiler::CompilationSources::default();
        let mut timings = source_compiler::CompileTimings::default();
        let assembled = package_compilation::source_assembly::assemble_stdlib_build_for_emission(
            package_name,
            &build_omg,
            &capture,
            &mut project_core,
            &mut catalogue,
            &mut timings,
        )
        .map_err(|rows| diagnostics::join_messages(&rows))?;
        if assembled.has_package_imports {
            continue;
        }
        let stage = assembled
            .assembled
            .build_stage_source()
            .map_err(|rows| diagnostics::join_messages(&rows))?;
        let interval = stage
            .prepare_side_table(&Default::default(), &mut timings)
            .map_err(|rows| diagnostics::join_messages(&rows))?;
        if let Some(build_source) = assembled.assembled.build_source
            && interval.requires_provisional_subject_check(
                &assembled.assembled.build_scope_sources,
                Some(build_source.entry()),
            )
            && let Some(check_stage) = assembled
                .assembled
                .check_only_build_stage_source(&mut catalogue)
                .map_err(|rows| diagnostics::join_messages(&rows))?
        {
            let check_interval = check_stage
                .prepare_side_table(&Default::default(), &mut timings)
                .map_err(|rows| diagnostics::join_messages(&rows))?;
            check_interval
                .check_whole_subject_with_timings(&mut timings)
                .map_err(|rows| diagnostics::join_messages(&rows))?;
        }
        let session = source_compiler::ProofSession::new(compiler_id, None)
            .with_source_digest(assembled.source_digest);
        let judgment = interval
            .judge_and_publish_with_proof_session(
                source_compiler::BuildEntry::Selected,
                TerminalPublication::Invocation,
                &session,
                &mut timings,
            )
            .map_err(|rows| diagnostics::join_messages(&rows))?;
        let ledger = session
            .take_output()
            .ok_or_else(|| format!("Build ProofSession produced no ledger for `{package_name}`"))?;
        let bytes = source_compiler::stdlib_build::encode_stdlib_build_psi(
            source_compiler::stdlib_build::StdlibBuildEmissionInputs {
                judgment: &judgment,
                ledger,
                source_digest: assembled.source_digest,
                package_root: &assembled.package_root,
                core_root: &assembled.core_root,
                build_library_root: &assembled.build_library_root,
                checkpoint_file_count: assembled.checkpoint_file_count,
                build_scope_source_ids: &assembled.assembled.build_scope_sources,
                product_roots: &assembled.product_roots,
            },
        )?;
        let destination = stdlib_bundle::stdlib_build_psi_path(output_dir, package_name);
        write_atomic(&destination, &bytes)?;

        // Self-verify zero-copy `mmap` decode + BLAKE3 + compiler + source digest.
        let mapped = MappedPsiFile::open(&destination)
            .map_err(|error| format!("cannot mmap emitted {}: {error}", destination.display()))?;
        if CanonicalTerminalArtifact::decode_verified_stdlib_build(
            mapped.as_bytes(),
            compiler_id,
            assembled.source_digest,
        )
        .is_none()
        {
            return Err(format!(
                "self-verification failed for emitted Build stdlib artifact {}",
                destination.display()
            ));
        }
        build_artifacts.push((package_name.clone(), destination, bytes.len()));
    }

    // 2. Emit target-partitioned Product `.psi` proof ledgers for every
    //    bundled package and requested target. Each package is opened through a
    //    `Source::Bundled { name }` wrapper so its `PackageKeyIdentity` and
    //    `CapturedSourceTree` match every downstream consumer bit-for-bit.
    let scratch =
        platform_custody::temporary_directory::TemporaryDirectory::create("emit-stdlib-psi", false)
            .map_err(|error| format!("cannot create scratch directory: {error}"))?;
    let core_captured = package_compilation::toolchain_library::capture_member(
        &library_root,
        "core",
        Default::default(),
    )?;
    let core_tree = core_captured.tree();
    for &target in targets {
        let target_name = target.target_name();
        let products = std::iter::once(("core", None)).chain(
            catalog
                .iter()
                .map(|(name, directory)| (name.as_str(), Some(directory))),
        );
        for (owner, directory) in products {
            let package_tree = if let Some(directory) = directory {
                if !library_root.join(directory).join("build.omg").is_file() {
                    continue;
                }
                let captured = package_compilation::toolchain_library::capture_member(
                    &library_root,
                    directory,
                    Default::default(),
                )?;
                std::sync::Arc::clone(captured.tree())
            } else {
                std::sync::Arc::clone(core_tree)
            };
            for product in stdlib_bundle::bundled_products(owner) {
                package_manager::project::clear_in_process_bundled_records();
                let package_name = product.name();
                let planned = match product {
                    StdlibProduct::Package(name) => std::rc::Rc::new(
                        package_manager::project::open_bundled_package_whole_product(
                            name,
                            target,
                            scratch.path(),
                        )
                        .map_err(|rows| diagnostics::join_messages(&rows))?,
                    ),
                    StdlibProduct::Core => open_inventory(
                        scratch.path(),
                        target,
                        package_name,
                        "machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: \"stdlib_core\" }; }\n",
                        include_str!("stdlib_bundle/core.omg"),
                    )?,
                    StdlibProduct::Buffers => open_inventory(
                        scratch.path(),
                        target,
                        package_name,
                        include_str!("stdlib_bundle/buffers/build.omg"),
                        include_str!("stdlib_bundle/buffers/main.omg"),
                    )?,
                };
                let source_digest = stdlib_bundle::bundled_product_source_digest(
                    package_name,
                    target_name,
                    &package_tree,
                    core_tree,
                );
                let stage = planned
                    .product_stage(&[target])
                    .map_err(|rows| diagnostics::join_messages(&rows))?;
                let session = source_compiler::ProofSession::new(compiler_id, None)
                    .with_source_digest(source_digest);
                let mut source = stage.source();
                source.product.policy.include_core_runtime = directory.is_none();
                let targets_slice = [target_name];
                source.product.calling_targets = &targets_slice;
                source.product.realization_targets = &targets_slice;
                let mut timings = source_compiler::CompileTimings::default();
                let compiled = compile_product_via_side_tables_with_proof_session(
                    &source,
                    Some(&session),
                    None,
                    &mut timings,
                )
                .map_err(|rows| diagnostics::join_messages(&rows))?;
                let bytes = compiled.psi.to_bytes();
                let destination =
                    stdlib_bundle::stdlib_product_psi_path(output_dir, target_name, package_name);
                write_atomic(&destination, &bytes)?;

                // Self-verify zero-copy `mmap` ledger open + BLAKE3 + compiler + source digest.
                let mapped = MappedPsiFile::open(&destination).map_err(|error| {
                    format!("cannot mmap emitted {}: {error}", destination.display())
                })?;
                if CanonicalTerminalArtifact::open_verified_stdlib_ledger(
                    std::sync::Arc::new(mapped),
                    compiler_id,
                    source_digest,
                )
                .is_none()
                {
                    return Err(format!(
                        "self-verification failed for emitted Product stdlib artifact {}",
                        destination.display()
                    ));
                }
                product_artifacts.push((
                    target_name.to_owned(),
                    package_name.to_owned(),
                    destination,
                    bytes.len(),
                ));
            }
        }
    }
    Ok(EmittedStdlibBundle {
        build_artifacts,
        product_artifacts,
    })
}

// Ordinary consumer roots give generic machines concrete types. Only release
// emission opens these packages. They never enter a consumer's source graph.
fn open_inventory(
    scratch: &Path,
    target: TargetProfile,
    name: &str,
    build: &str,
    roots: &str,
) -> Result<std::rc::Rc<project_build::PlannedProduct>, String> {
    let package = scratch.join(format!("{name}-{}", target.target_name()));
    let build_file = package.join("build.omg");
    std::fs::create_dir(&package).map_err(|error| error.to_string())?;
    std::fs::write(&build_file, build).map_err(|error| error.to_string())?;
    std::fs::write(package.join("main.omg"), roots).map_err(|error| error.to_string())?;
    package_manager::project::open_product(
        &build_file,
        target,
        true,
        &scratch.join(format!("{name}-{}-session", target.target_name())),
        None,
    )
    .map_err(|rows| diagnostics::join_messages(&rows))
}
