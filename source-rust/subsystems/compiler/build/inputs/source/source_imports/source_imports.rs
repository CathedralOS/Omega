//! Resolve the imports written in each source file. A standalone program
//! uses its captured source root. A packaged program also has the dependency
//! grants of its checked Build or Product. A file checked in both contexts
//! has a separate set of imports in each.
//!
//! `files` selects exact filenames for authored Builds. `logical` inventories
//! Product declarations and operators, and resolves remaining Product and toolchain imports. `package_selection`
//! checks dependencies before and after a target is chosen. `bindings` records
//! which file each import selected for name resolution.

mod bindings;
#[path = "build_library/build_prelude.rs"]
mod build_prelude;
#[path = "package_selection/entry_contract_seed.rs"]
mod entry_contract_seed;
#[path = "files/files.rs"]
mod files;
pub(crate) use files::product_file_sources;
#[path = "package_selection/source_targets.rs"]
mod source_targets;
pub use source_targets::source_targets;
mod frontier;
mod generated;
mod import_queue;
mod logical;
pub(crate) mod parsed_unit_table;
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
pub(crate) use logical::{LogicalSourceDiscovery, take_retained_unit};

pub(crate) use package_selection::{ReconciledPackageImportRequest, source_import_scope};
use paths::bundled_build_root;
pub use paths::bundled_core_root;
pub(crate) use paths::bundled_omega_root;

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
            let file = FileImport::from(unit, import);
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

pub(crate) fn discover_package_imports(
    parsed: &ParsedSourceBatch,
    packages: &PackageCompilationInputs,
    phase: PackageImportPhase,
    storage: &mut SourceStorage,
) -> Result<(Vec<(PathBuf, DependencyScope)>, Vec<PendingPackageImport>), Vec<Diagnostic>> {
    storage.capture_imported_build_library(parsed)?;
    let retained = &mut storage.resolved_imports;
    let contract_custody = &storage.installed_roots;
    let filesystem = &storage.filesystem;
    let mut imports = Vec::new();
    let mut requests = Vec::new();
    for parsed_source in parsed.sources.span_or_empty(parsed.batch) {
        let requester = packages.package_for_source(&parsed_source.path);
        let purpose = source_import_scope(packages, parsed_source.scope, &parsed_source.path);
        let contract_root = contract_custody.root_for(&parsed_source.path);
        for import in &parsed_source.imports {
            let file = FileImport::from(parsed_source, import);
            match file.reconciled(packages, requester, purpose, contract_root, filesystem)? {
                FileSelection::Selected(resolved) => {
                    imports.push((resolved.path.clone(), parsed_source.scope));
                    retained.push(resolved);
                }
                FileSelection::Package(pending) => collect_package_import(
                    pending,
                    phase,
                    packages,
                    &storage.sources,
                    &mut imports,
                    retained,
                    &mut requests,
                )?,
                FileSelection::Unbound => {}
            }
        }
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
