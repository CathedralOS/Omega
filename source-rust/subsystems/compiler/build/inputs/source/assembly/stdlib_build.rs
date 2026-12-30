//! Reconstructs `AssembledSyntax`, `DeferredProductSources`, and
//! `AnonymousSourceCapture` from a verified shipped Format 332 stdlib Build
//! `.psi` artifact without lexing or parsing Build-scope source files.

use super::{
    AssembledSyntax, BuildSourceSelection, DeferredProductSources, ImmutableSourceParseCheckpoint,
    ProjectCore, RecordedPath, collect_sorted_source_ids,
};
use crate::source::source_imports::SourceStorage;
use crate::source::stdlib_bundle;
use build_consent::source_acquisition::capture::CapturedSourceTree;
use diagnostics::Diagnostic;
use source_admission::{SlabStr, SourceContents};
use source_compiler::stdlib_build::{
    DecodedStdlibBuild, StdlibBuildFileKind, StdlibBuildSourceEntry,
};
use source_compiler::{CompilationSources, SideTableBuildJudgment};
use source_provenance::DependencyScope;
use std::path::{Path, PathBuf};
use std::sync::Arc;

fn load_build_library_capture(
    project_core: &ProjectCore,
) -> Option<(PathBuf, Arc<CapturedSourceTree>)> {
    let build_root = crate::source::toolchain_library::root().ok()?.join("build");
    if !build_root.is_dir() {
        return None;
    }
    let canonical = build_root.canonicalize().ok()?;
    let shared = Arc::clone(&project_core.build_library_capture);
    let captured = shared.get_or_init(|| {
        let capture =
            build_consent::source_acquisition::local::operations::capture_local_source_input(
                &canonical,
                build_consent::source_acquisition::LocalSourceLimits::default(),
            )
            .map_err(|error| error.to_string())?;
        if capture.canonical_live_root() != canonical {
            return Err("designated package directory is redirected".to_owned());
        }
        Ok((canonical.clone(), capture.tree().clone()))
    });
    match captured {
        Ok((root, tree)) if *root == canonical => Some((root.clone(), Arc::clone(tree))),
        _ => None,
    }
}

fn read_relative_utf8(tree: &CapturedSourceTree, relative: &str) -> Option<SlabStr> {
    let path = Path::new(relative);
    tree.read_to_string(path).ok()
}

/// Attempts to open and cryptographically verify `<stdlib_dir>/build/<pkg>.psi`
/// via zero-copy `MappedPsiFile` for an eligible bundled package Build.
/// Returns `None` on any absent file, digest mismatch, or structural refusal so
/// the caller falls through cleanly to normal cold compilation from source.
pub fn try_load_verified_stdlib_build(
    entry_path: &Path,
    capture: &crate::CapturedLocalSource,
    project_core: &mut ProjectCore,
    catalogue: &mut CompilationSources,
    stdlib_reuse: stdlib_bundle::StdlibReusePolicy,
) -> Option<(AssembledSyntax, SideTableBuildJudgment)> {
    let stdlib_dir = stdlib_bundle::shipped_stdlib_dir(stdlib_reuse)?;
    let package_root = capture.canonical_live_root();
    let package_name = stdlib_bundle::bundled_package_name_for_root(package_root)?;
    let psi_path = stdlib_bundle::stdlib_build_psi_path(&stdlib_dir, &package_name);
    let mapped = terminal_codec::MappedPsiFile::open(&psi_path).ok()?;

    let core_root = crate::source::source_imports::bundled_core_root().ok()?;
    let core_capture = project_core.capture(&core_root).ok()?.clone();
    let build_lib = load_build_library_capture(project_core);
    let expected_source_digest = stdlib_bundle::bundled_build_source_digest(
        &package_name,
        capture.tree(),
        core_capture.tree(),
        build_lib.as_ref().map(|(_, tree)| tree.as_ref()),
    );
    let expected_compiler = compiler_identity::compiler_identity();

    let mut reconstructed_assembled: Option<AssembledSyntax> = None;
    let decoded: DecodedStdlibBuild = source_compiler::stdlib_build::decode_stdlib_build_psi(
        mapped.as_bytes(),
        expected_compiler,
        expected_source_digest,
        |entries, checkpoint_file_count, product_roots, entry_span| {
            let mut storage = SourceStorage::prepare(
                entry_path,
                None,
                Some(capture),
                project_core,
                &mut catalogue.admission,
            )
            .ok()?;

            let build_omg_path = package_root.join("build.omg");
            storage.register_package_root(package_root, None, [build_omg_path]);

            let checkpoint_count = checkpoint_file_count as usize;
            if checkpoint_count > entries.len() {
                return None;
            }
            let prelude_source = crate::build_declarations::shared_build_prelude();
            let prelude_path = PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT);
            let build_lib_root = build_lib.as_ref().map(|(root, _)| root.as_path());
            let build_lib_tree = build_lib.as_ref().map(|(_, tree)| tree.as_ref());

            let admit_entry = |storage: &mut SourceStorage,
                               catalogue: &mut CompilationSources,
                               expected_index: usize,
                               entry: &StdlibBuildSourceEntry|
             -> Option<()> {
                let (full_path, text, explicit_root) = match entry.kind {
                    StdlibBuildFileKind::Package => {
                        let rel = Path::new(&entry.relative_path);
                        let text = read_relative_utf8(capture.tree(), &entry.relative_path)?;
                        (
                            package_root.join(rel),
                            text,
                            Some(package_root.to_path_buf()),
                        )
                    }
                    StdlibBuildFileKind::Core => {
                        let rel = Path::new(&entry.relative_path);
                        let text = read_relative_utf8(core_capture.tree(), &entry.relative_path)?;
                        (core_root.join(rel), text, Some(core_root.clone()))
                    }
                    StdlibBuildFileKind::BuildLibrary => {
                        let root = build_lib_root?;
                        let tree = build_lib_tree?;
                        let rel = Path::new(&entry.relative_path);
                        let text = read_relative_utf8(tree, &entry.relative_path)?;
                        (root.join(rel), text, Some(root.to_path_buf()))
                    }
                    StdlibBuildFileKind::BuildPrelude => {
                        if entry.relative_path.is_empty() {
                            (
                                prelude_path.clone(),
                                prelude_source.declarations.clone(),
                                Some(prelude_path.clone()),
                            )
                        } else {
                            let namespace = entry.relative_path.strip_suffix("/mod.omg")?;
                            let (_, text) = prelude_source
                                .modules
                                .iter()
                                .find(|&&(name, _)| name == namespace)?;
                            (
                                prelude_path.join(namespace).join("mod.omg"),
                                text.clone(),
                                Some(prelude_path.clone()),
                            )
                        }
                    }
                };
                if text.len() as u64 != entry.expected_bytes {
                    return None;
                }
                let loaded = storage
                    .admit_source_with_metadata(
                        SourceContents {
                            path: full_path.into_boxed_path(),
                            source: text,
                            scope: DependencyScope::Build,
                        },
                        explicit_root?,
                        None,
                        entry.origin,
                        entry.stratum,
                        &mut catalogue.admission,
                    )
                    .ok()?;
                if loaded.source_id.0 != expected_index {
                    return None;
                }
                Some(())
            };

            // 1. Admit the CapturedPrefix files (before `<build-prelude>`), then
            //    fork the immutable checkpoint for `DeferredProductSources`.
            for (index, entry) in entries[..checkpoint_count].iter().enumerate() {
                admit_entry(&mut storage, catalogue, index, entry)?;
            }
            if !storage.sources.source_is_selected(entry_span.source_id) {
                return None;
            }
            storage
                .syntax_trees
                .set_primary_source(entry_span.source_id);
            let build_source = BuildSourceSelection::authored(entry_span);
            let checkpoint = ImmutableSourceParseCheckpoint {
                root_path: RecordedPath::from_path(entry_path),
                source_storage: Arc::new(storage.clone()),
                build_source: Some(build_source),
                package_imports: Arc::from([]),
                package_source_inputs: None,
                product_roots: Some(
                    product_roots
                        .iter()
                        .map(|rel| RecordedPath::from(package_root.join(rel)))
                        .collect(),
                ),
            };
            let product_sources = Some(DeferredProductSources { checkpoint });

            // 2. Admit the remaining post-checkpoint files (e.g. `<build-prelude>`
            //    and prelude-imported core files) so `SourceMap` matches the exact
            //    coordinates recorded in the checked Build artifact.
            for (offset, entry) in entries[checkpoint_count..].iter().enumerate() {
                admit_entry(&mut storage, catalogue, checkpoint_count + offset, entry)?;
            }

            let root_sources = storage.root_sources();
            let build_scope_sources = collect_sorted_source_ids(
                storage
                    .sources
                    .selected_files()
                    .filter(|file| file.dependency_scope == DependencyScope::Build)
                    .map(|file| file.source_id),
            );
            let anonymous_capture = storage.retain_anonymous_owner(&[]).ok()??;
            let sources = Arc::clone(anonymous_capture.sources());
            reconstructed_assembled = Some(AssembledSyntax {
                parsed: source_compiler::ParsedStageSources {
                    roots: root_sources,
                    syntax: storage.syntax_trees,
                    files: Arc::clone(&sources),
                    imports: Vec::new(),
                },
                build_source_acquisition: None,
                anonymous_owner: Some(anonymous_capture),
                product_sources,
                default_product_entry: None,
                build_source: Some(build_source),
                generated_source_custody: Vec::new(),
                build_scope_sources,
                handoff_sources: None,
                pending_build_imports: Vec::new(),
            });
            Some(sources)
        },
    )?;

    let mut assembled = reconstructed_assembled?;
    if assembled.build_scope_sources != decoded.build_scope_source_ids {
        assembled.build_scope_sources = decoded.build_scope_source_ids;
    }
    Some((assembled, decoded.judgment))
}

/// Metadata collected alongside a cold bundled Build assembly for explicit
/// shipped Format 332 Build `.psi` emission (`emit_stdlib_psi`).
pub struct AssembledStdlibBuildForEmission {
    pub assembled: AssembledSyntax,
    pub checkpoint_file_count: usize,
    pub product_roots: Vec<String>,
    pub has_package_imports: bool,
    pub source_digest: [u8; 32],
    pub package_root: PathBuf,
    pub core_root: PathBuf,
    pub build_library_root: PathBuf,
}

/// Assembles a bundled package's `build.omg` completely from source and returns
/// the exact metadata needed to emit a Format 332 Build `.psi` artifact.
pub fn assemble_stdlib_build_for_emission(
    package_name: &str,
    entry_path: &Path,
    capture: &crate::CapturedLocalSource,
    project_core: &mut ProjectCore,
    catalogue: &mut CompilationSources,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<AssembledStdlibBuildForEmission, Vec<Diagnostic>> {
    let checkpoint = ImmutableSourceParseCheckpoint::prepare_in_project(
        super::CapturedBuildEntry::Initial(entry_path),
        None,
        Some(capture),
        project_core,
        timings,
        catalogue,
    )?;
    let has_package_imports = !checkpoint.package_imports.is_empty();
    let checkpoint_file_count = checkpoint.source_storage.sources.selected_files().count();
    let package_root = capture.canonical_live_root().to_path_buf();
    let product_roots = checkpoint
        .product_roots
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .map(|path| {
            path.as_path()
                .strip_prefix(&package_root)
                .ok()
                .and_then(|rel| rel.to_str())
                .map(|text| text.replace('\\', "/"))
                .ok_or_else(|| {
                    vec![Diagnostic::error(format!(
                        "stdlib product root {} escapes package root",
                        path.as_path().display()
                    ))]
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let core_root = crate::source::source_imports::bundled_core_root()?;
    let core_capture = project_core.capture(&core_root)?.clone();
    let build_lib = load_build_library_capture(project_core);
    let build_library_root = build_lib
        .as_ref()
        .map(|(root, _)| root.clone())
        .unwrap_or_else(|| {
            crate::source::toolchain_library::root()
                .map(|root| root.join("build"))
                .unwrap_or_else(|_| core_root.join("../build"))
        });
    let source_digest = stdlib_bundle::bundled_build_source_digest(
        package_name,
        capture.tree(),
        core_capture.tree(),
        build_lib.as_ref().map(|(_, tree)| tree.as_ref()),
    );
    let (_, assembled) = checkpoint.assemble(None, &Default::default(), timings, catalogue)?;
    Ok(AssembledStdlibBuildForEmission {
        assembled,
        checkpoint_file_count,
        product_roots,
        has_package_imports,
        source_digest,
        package_root,
        core_root,
        build_library_root,
    })
}
