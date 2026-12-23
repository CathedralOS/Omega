// We resolve the authored `use` imports in each parsed source batch for both
// standalone captures (`discover_imports`) and reconciled package graphs
// (`discover_package_imports`).
//
// Standalone compilation resolves imports against the captured source root,
// installed entry-contract roots, and `{omega}` toolchain roots. Package
// compilation runs in two phases (`PackageImportPhase`): `CapturedPrefix`
// collects physical source paths and defers `PendingPackageImport` requests
// before target-dependent handoffs exist, while `FrozenView` binds each import
// directly against the receiving compilation's frozen source view.

// Scope boundary: a file checked in both `Build` and `Product` scopes maintains
// independent import sets. This module stops at mapping authored imports to
// canonical captured paths and binding records; parsing, symbol resolution, and
// semantic checks belong to downstream compiler stages.

// Provenance:
// - `files/`: authored filename resolution and Product-operand file lookup
// - `logical.rs`: package-wide operator-family discovery and parse reuse
// - `package_selection/`: reconciled package checks, entry-contract seeding, and target projection
// - `product_queries/`: source routing for paused Build product queries
// - `frontier.rs`, `generated.rs`, `import_queue.rs`, `bindings.rs`, `build_library/`: frontier storage, generated files, work queue, and toolchain roots

mod bindings;
#[path = "build_library/build_prelude.rs"]
mod build_prelude;
#[path = "package_selection/entry_contract_seed.rs"]
mod entry_contract_seed;
#[path = "files/files.rs"]
mod files;
pub(crate) use files::product_file_sources;
pub(crate) use files::{CoreFiles, SharedCoreFiles};
#[path = "package_selection/source_targets.rs"]
mod source_targets;
pub use source_targets::source_targets;
mod frontier;
mod generated;
mod import_queue;
mod logical;
#[path = "package_selection/package_selection.rs"]
mod package_selection;
#[path = "build_library/paths.rs"]
mod paths;
#[path = "product_queries/product_queries.rs"]
mod product_queries;
#[path = "build_library/supplied_library.rs"]
mod supplied_library;
pub use product_queries::{ProductQueryDependency, ProductQueryInputs};
pub use supplied_library::SuppliedBuildLibrary;

pub(crate) use bindings::{
    PendingPackageImport, ResolvedSourceImport, pending_build_imports, retain_import_bindings,
};
pub(crate) use build_prelude::prepare_build_prelude;
pub(crate) use entry_contract_seed::seed_entry_contracts;
pub(crate) use frontier::{InstalledSourceRoots, SourceStorage, validate_package_source_frontier};
pub(crate) use generated::GeneratedFiles;

pub(crate) use import_queue::ImportQueue;
pub(crate) use logical::LogicalSourceDiscovery;

pub(crate) use package_selection::{ReconciledPackageImportRequest, source_import_scope};
use paths::bundled_build_root;
pub(crate) use paths::bundled_omega_root;
pub use paths::{bundled_core_root, bundled_core_root_canonical};

use crate::PackageCompilationInputs;
use diagnostics::Diagnostic;
use files::{FileImport, FileSelection};
use source_compiler::ParsedSourceBatch;
use source_provenance::DependencyScope;
use std::path::PathBuf;

#[derive(Clone, Copy)]
pub(crate) enum PackageImportPhase {
    /// Discover the authored prefix before target-dependent handoffs are available.
    CapturedPrefix,
    /// Bind import occurrences in the receiving compilation's frozen view.
    FrozenView,
}

pub(crate) fn discover_imports(
    parsed: &ParsedSourceBatch,
    storage: &mut SourceStorage,
) -> Result<Vec<(PathBuf, DependencyScope)>, Vec<Diagnostic>> {
    storage.capture_imported_build_library(parsed)?;
    let core_files = storage.core_files.as_deref();
    let build_library_files = storage.build_library_files.as_deref();
    let default_root = storage.default_package_root.as_path();
    let contracts = &storage.installed_roots;
    let filesystem = &storage.filesystem;
    let retained = &mut storage.resolved_imports;
    let core = bundled_core_root()?;
    let mut imports = Vec::new();
    for unit in parsed.sources.span_or_empty(parsed.batch) {
        let source_root = if unit.path.starts_with(&core) {
            core.as_path()
        } else {
            default_root
        };
        for import in &unit.imports {
            let file = FileImport::from(unit, import)
                .with_core_files(core_files)
                .with_build_library_files(build_library_files);
            let root = contracts.root_for(&unit.path).unwrap_or(source_root);
            match file.standalone(Some(root), None, filesystem)? {
                FileSelection::Selected(resolved) => {
                    imports.push((resolved.path.clone(), unit.scope));
                    retained.push(resolved);
                }
                FileSelection::Unbound => {}
                FileSelection::Package(_) => {
                    unreachable!("a standalone input has no mounted graph")
                }
            }
        }
    }
    Ok(imports)
}

pub(crate) fn resolve_captured_relative_file(
    root: &std::path::Path,
    relative: &std::path::Path,
    filesystem: &build_consent::source_acquisition::capture::SourceFileSystem,
) -> Result<Option<PathBuf>, Vec<Diagnostic>> {
    files::captured_file(root, relative, filesystem)
}

pub(crate) fn discover_package_imports(
    parsed: &ParsedSourceBatch,
    packages: &PackageCompilationInputs,
    phase: PackageImportPhase,
    storage: &mut SourceStorage,
) -> Result<(Vec<(PathBuf, DependencyScope)>, Vec<PendingPackageImport>), Vec<Diagnostic>> {
    storage.capture_imported_build_library(parsed)?;
    let batch = parsed.sources.span_or_empty(parsed.batch);
    let core_files = storage.core_files.as_deref();
    let build_library_files = storage.build_library_files.as_deref();
    let contract_custody = &storage.installed_roots;
    let filesystem = &storage.filesystem;
    let sources = &storage.sources;
    let discover_one = |parsed_source: &source_compiler::ParsedSourceSummary| {
        let requester = packages.package_for_source(&parsed_source.path);
        let requested = match parsed_source.scope {
            DependencyScope::Product => crate::build_declarations::DependencyPurpose::Product,
            DependencyScope::Build => crate::build_declarations::DependencyPurpose::Build,
        };
        let purpose = requester.map_or(
            crate::build_declarations::DependencyPurpose::Product,
            |owner| packages.declaration_selection_purpose(owner, requested),
        );
        let contract_root = contract_custody.root_for(&parsed_source.path);
        let mut local_imports = Vec::with_capacity(parsed_source.imports.len());
        let mut local_retained = Vec::with_capacity(parsed_source.imports.len());
        let mut local_requests = Vec::new();
        for import in &parsed_source.imports {
            let file = FileImport::from(parsed_source, import)
                .with_core_files(core_files)
                .with_build_library_files(build_library_files);
            match file.reconciled(packages, requester, purpose, contract_root, filesystem)? {
                FileSelection::Selected(resolved) => {
                    local_imports.push((resolved.path.clone(), parsed_source.scope));
                    local_retained.push(resolved);
                }
                FileSelection::Package(pending) => collect_package_import(
                    pending,
                    phase,
                    packages,
                    sources,
                    &mut local_imports,
                    &mut local_retained,
                    &mut local_requests,
                )?,
                FileSelection::Unbound => {}
            }
        }
        Ok::<_, Vec<Diagnostic>>((local_imports, local_retained, local_requests))
    };

    if batch.len() >= 16 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        let per_source: Vec<_> = batch.par_iter().map(discover_one).collect();
        let mut imports = Vec::new();
        let mut requests = Vec::new();
        for outcome in per_source {
            let (mut local_imports, mut local_retained, mut local_requests) = outcome?;
            imports.append(&mut local_imports);
            storage.resolved_imports.append(&mut local_retained);
            requests.append(&mut local_requests);
        }
        return Ok((imports, requests));
    }

    let mut imports = Vec::new();
    let mut requests = Vec::new();
    for parsed_source in batch {
        let (mut local_imports, mut local_retained, mut local_requests) =
            discover_one(parsed_source)?;
        imports.append(&mut local_imports);
        storage.resolved_imports.append(&mut local_retained);
        requests.append(&mut local_requests);
    }
    Ok((imports, requests))
}

fn collect_package_import(
    pending: PendingPackageImport,
    phase: PackageImportPhase,
    packages: &PackageCompilationInputs,
    sources: &source_compiler::representations::source_inputs::SourceMap,
    imports: &mut Vec<(PathBuf, DependencyScope)>,
    retained: &mut Vec<ResolvedSourceImport>,
    requests: &mut Vec<PendingPackageImport>,
) -> Result<(), Vec<Diagnostic>> {
    let scope = pending.scope;
    match phase {
        PackageImportPhase::CapturedPrefix => {
            for physical in pending.physical_sources(packages)? {
                imports.push((physical, scope));
            }
            requests.push(pending);
        }
        PackageImportPhase::FrozenView => {
            for resolved in pending.resolve_for_exact_target(packages, sources)? {
                imports.push((resolved.path.clone(), scope));
                retained.push(resolved);
            }
        }
    }
    Ok(())
}
