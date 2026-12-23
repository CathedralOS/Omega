// Drives frontier-by-frontier source loading, import discovery under compilation or query routing, and cached parse reuse for assembly.

use crate::PackageCompilationInputs;
use crate::source::source_imports::{
    ImportQueue, PackageImportPhase, PendingPackageImport, ResolvedSourceImport, SourceStorage,
    discover_imports, discover_package_imports, validate_package_source_frontier,
};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use source_admission::SourceResolutionStratum;
use source_compiler::SourceInput;
use std::path::PathBuf;

pub(super) fn load_imports(
    source_storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    package_inputs: Option<&PackageCompilationInputs>,
    phase: PackageImportPhase,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<Vec<PendingPackageImport>, Vec<Diagnostic>> {
    load_imports_with_preparse(
        source_storage,
        imports,
        package_inputs,
        phase,
        timings,
        catalogue,
        true,
    )
}

pub(super) fn load_imports_with_preparse(
    source_storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    package_inputs: Option<&PackageCompilationInputs>,
    phase: PackageImportPhase,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
    allow_preparse: bool,
) -> Result<Vec<PendingPackageImport>, Vec<Diagnostic>> {
    load_source_frontiers_with_preparse(
        source_storage,
        imports,
        SourceRouting::Compilation {
            package_inputs,
            phase,
        },
        timings,
        catalogue,
        allow_preparse,
    )
}

#[derive(Clone, Copy)]
pub(super) enum SourceRouting<'inputs> {
    Compilation {
        package_inputs: Option<&'inputs PackageCompilationInputs>,
        phase: PackageImportPhase,
    },
    Query(&'inputs crate::source::source_imports::ProductQueryInputs),
}

/// Provider declarations can be in files outside the ordinary import closure.
/// Load each needed file from the same immutable mounts that supplied this Build.
pub(super) fn load_provider_sources(
    storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    routing: SourceRouting<'_>,
    providers: &crate::InterpretedProviderSelections,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<(), Vec<Diagnostic>> {
    if providers.is_empty() {
        return Ok(());
    }
    // Iterate to a fixed point because loading a provider file can expose new
    // `SourceMap` entries that require additional provider files.
    let mut queued: Vec<PathBuf> = Vec::new();
    loop {
        let mut added = false;
        for path in providers.required_source_paths(&storage.sources)? {
            if let Err(index) = search_sorted(&queued, &path) {
                queued.insert(index, path.clone());
                imports.seed(path, source_provenance::DependencyScope::Build);
                added = true;
            }
        }
        if !added {
            return Ok(());
        }
        let unresolved = load_source_frontiers(storage, imports, routing, timings, catalogue)?;
        if let Some(first) = unresolved.first() {
            return Err(vec![
                Diagnostic::error(format!(
                    "interpreter provider import has no source file: {first:?}"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
            ]);
        }
    }
}

fn search_sorted<T: Ord>(slice: &[T], target: &T) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match slice[1..last_index].binary_search(target) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

pub(super) fn pre_parse_product_closure(
    source_storage: &mut SourceStorage,
    imports: &ImportQueue,
    packages: &PackageCompilationInputs,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) {
    use crate::build_declarations::DependencyPurpose;
    use source_provenance::DependencyScope;
    use worker_budget::prelude::*;

    let initial = imports.pending_product_paths();
    if initial.is_empty() {
        return;
    }
    let core_files = source_storage.core_files.clone();
    let build_library_files = source_storage.build_library_files.clone();
    let entry_path = source_storage
        .entry
        .as_ref()
        .map(|entry| entry.path.clone());

    let mut scan_queue = ImportQueue::default();
    for path in initial {
        if core_files
            .as_deref()
            .is_some_and(|files| files.is_direct_file(&path))
            || build_library_files
                .as_deref()
                .is_some_and(|files| files.is_direct_file(&path))
        {
            continue;
        }
        scan_queue.seed(path, DependencyScope::Product);
    }

    let mut expanded_owners: Vec<PathBuf> = Vec::new();
    let mut discovered_units: Vec<source_admission::LoadedSource> = Vec::new();
    const MAX_PREPARSE_FILES: usize = 8_192;

    // Drain the token-scanned `use` closure first and batch operator-family
    // inventory discovery across all newly reached owners in one parallel pass
    // per outer iteration instead of one narrow batch per BFS wave.
    loop {
        let mut pending_opfam: Vec<(PathBuf, DependencyScope)> = Vec::new();
        while let Some(frontier) = scan_queue.take_frontier() {
            if discovered_units.len() >= MAX_PREPARSE_FILES {
                break;
            }
            let frontier_paths: Vec<PathBuf> = frontier.into_iter().map(|(path, _)| path).collect();
            let canonical_paths: Vec<PathBuf> = frontier_paths
                .into_iter()
                .filter_map(|path| {
                    if core_files
                        .as_deref()
                        .is_some_and(|files| files.is_direct_file(&path))
                        || build_library_files
                            .as_deref()
                            .is_some_and(|files| files.is_direct_file(&path))
                    {
                        return None;
                    }
                    let canonical = source_storage.filesystem.canonicalize(&path).ok()?;
                    if source_storage
                        .core_root()
                        .is_some_and(|core| canonical.starts_with(core))
                    {
                        return None;
                    }
                    if !source_storage.is_installed_source(&canonical) {
                        let owner = packages.package_for_source(&canonical)?;
                        if owner != packages.root()
                            && packages.dependency_build_file(owner, &canonical)
                        {
                            return None;
                        }
                    }
                    Some(canonical)
                })
                .collect();
            if canonical_paths.is_empty() {
                continue;
            }
            pending_opfam.extend(
                canonical_paths
                    .iter()
                    .map(|path| (path.clone(), DependencyScope::Product)),
            );

            let filesystem = &source_storage.filesystem;
            let package_filesystem = packages.source_filesystem();
            let installed_roots = &source_storage.installed_roots;
            let scan_one =
                |path: &PathBuf| -> Option<(Option<source_admission::LoadedSource>, Vec<PathBuf>)> {
                    let text = filesystem.read_to_string(path).ok()?;
                    thread_local! {
                        static SCAN_SCRATCH: std::cell::RefCell<source_syntax::tokens::TokenScratch> =
                            std::cell::RefCell::new(source_syntax::tokens::TokenScratch::default());
                    }
                    let mut next_paths = Vec::new();
                    let mut scanned = Vec::new();
                    let scan_ok = SCAN_SCRATCH.with(|cell| {
                        let mut scratch = cell.borrow_mut();
                        source_syntax::scan_use_imports_reusing(&text, &mut scratch, &mut scanned)
                    });
                    if scan_ok {
                        let requester = packages.package_for_source(path);
                        let purpose = requester.map_or(DependencyPurpose::Product, |owner| {
                            packages
                                .declaration_selection_purpose(owner, DependencyPurpose::Product)
                        });
                        let contract_root = installed_roots.root_for(path);
                        for import in &scanned {
                            if import.package.as_deref() == Some("omega") {
                                continue;
                            }
                            let (target_pkg, search_root, foreign) =
                                match (requester, import.package.as_deref()) {
                                    (Some(owner), None) => {
                                        let Some(root) = packages.package_root(owner) else {
                                            continue;
                                        };
                                        (Some(owner), root, false)
                                    }
                                    (Some(owner), Some(alias)) => {
                                        let Some(target) = packages
                                            .dependency_target_for_purpose(owner, purpose, alias)
                                        else {
                                            continue;
                                        };
                                        let Some(root) = packages.package_root(target) else {
                                            continue;
                                        };
                                        (Some(target), root, true)
                                    }
                                    (None, None) => {
                                        let Some(root) = contract_root else {
                                            continue;
                                        };
                                        (None, root, false)
                                    }
                                    (None, Some(_)) => continue,
                                };
                            let relative = std::path::Path::new(&import.path);
                            let lookup_fs = if target_pkg.is_some() {
                                package_filesystem
                            } else {
                                filesystem
                            };
                            let Ok(Some(resolved)) =
                                crate::source::source_imports::resolve_captured_relative_file(
                                    search_root,
                                    relative,
                                    lookup_fs,
                                )
                            else {
                                continue;
                            };
                            if let Some(owner) = target_pkg
                                && (packages.package_for_source(&resolved) != Some(owner)
                                    || (foreign
                                        && packages.dependency_build_file(owner, &resolved)))
                            {
                                continue;
                            }
                            next_paths.push(resolved);
                        }
                    }
                    let is_entry = entry_path
                        .as_deref()
                        .is_some_and(|entry| entry == path.as_path());
                    let loaded = if is_entry {
                        None
                    } else {
                        let (_, _, origin) = source_storage.resolve_admit_metadata(
                            path,
                            DependencyScope::Product,
                            None,
                        );
                        Some(source_admission::LoadedSource {
                            source_id: source_text::SourceId(0),
                            path: path.clone(),
                            source: text,
                            origin: Some(origin),
                            scope: DependencyScope::Product,
                        })
                    };
                    Some((loaded, next_paths))
                };

            let scanned_wave: Vec<_> = if canonical_paths.len() >= 4 {
                canonical_paths.par_iter().filter_map(scan_one).collect()
            } else {
                canonical_paths.iter().filter_map(scan_one).collect()
            };

            for (maybe_loaded, next_paths) in scanned_wave {
                if let Some(loaded) = maybe_loaded {
                    discovered_units.push(loaded);
                }
                for next_path in next_paths {
                    if !imports.contains(&next_path, DependencyScope::Product) {
                        scan_queue.seed(next_path, DependencyScope::Product);
                    }
                }
            }
        }
        if pending_opfam.is_empty() || discovered_units.len() >= MAX_PREPARSE_FILES {
            break;
        }
        let mut added_opfam = false;
        if let Ok(opfam_paths) = source_storage.operator_family_sources_for_frontier(
            &pending_opfam,
            &mut expanded_owners,
            catalogue,
        ) {
            for (op_path, scope) in opfam_paths {
                if !imports.contains(&op_path, scope) && !scan_queue.contains(&op_path, scope) {
                    scan_queue.seed(op_path, scope);
                    added_opfam = true;
                }
            }
        }
        if !added_opfam {
            break;
        }
    }

    if discovered_units.len() >= 4 && discovered_units.len() <= MAX_PREPARSE_FILES {
        // Schedule largest source files first (LPT) so one parallel parse batch
        // across all workers avoids per-wave straggler tails.
        discovered_units.sort_unstable_by(|left, right| {
            right
                .source
                .len()
                .cmp(&left.source.len())
                .then_with(|| left.path.cmp(&right.path))
        });
        if let Ok(parsed_units) = catalogue.parsed_units(&discovered_units, timings) {
            // Compute per-unit parse summaries in parallel across workers so
            // subsequent frontier admission never walks expressions serially.
            parsed_units.par_iter().for_each(|unit| {
                let _ = unit.declares_operator_family();
            });
        }
    }
}

pub(super) fn load_source_frontiers(
    source_storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    routing: SourceRouting<'_>,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<Vec<PendingPackageImport>, Vec<Diagnostic>> {
    load_source_frontiers_with_preparse(source_storage, imports, routing, timings, catalogue, true)
}

fn load_source_frontiers_with_preparse(
    source_storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    routing: SourceRouting<'_>,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
    allow_preparse: bool,
) -> Result<Vec<PendingPackageImport>, Vec<Diagnostic>> {
    if allow_preparse
        && worker_budget::current_workers() > 1
        && let SourceRouting::Compilation {
            package_inputs: Some(packages),
            phase: PackageImportPhase::FrozenView,
        } = routing
    {
        pre_parse_product_closure(source_storage, imports, packages, timings, catalogue);
    }
    let mut retained_requests = Vec::new();
    // All frontiers in this traversal share one Product view. Once a package's
    // operator homes enter this queue, later imports cannot enqueue them again.
    let mut expanded_owners = Vec::new();
    while let Some(frontier) = imports.take_frontier() {
        let frontier = match try_admit_core_closure_batch(
            frontier,
            source_storage,
            imports,
            routing,
            timings,
            catalogue,
        )? {
            Ok(()) => continue,
            Err(frontier) => frontier,
        };
        let frontier = match try_admit_build_library_batch(
            frontier,
            source_storage,
            routing,
            timings,
            catalogue,
        )? {
            Ok(()) => continue,
            Err(frontier) => frontier,
        };
        let frontier = match &routing {
            SourceRouting::Compilation {
                package_inputs: Some(package_inputs),
                ..
            } => validate_package_source_frontier(frontier, package_inputs, source_storage)?,
            SourceRouting::Query(inputs) => inputs.validate_frontier(frontier, source_storage)?,
            _ => frontier,
        };
        imports.enqueue(source_storage.operator_family_sources_for_frontier(
            &frontier,
            &mut expanded_owners,
            catalogue,
        )?)?;
        let loaded = crate::source::source_loading::load_source_files(
            frontier,
            &source_storage.filesystem,
            source_storage.core_files.as_deref(),
            source_storage.build_library_files.as_deref(),
            timings,
        )?;
        let prepared_metadata: Vec<_> = if loaded.len() >= 4 && worker_budget::current_workers() > 1
        {
            use worker_budget::prelude::*;
            let admission = &catalogue.admission;
            let storage_ref = &*source_storage;
            loaded
                .into_par_iter()
                .map(|contents| {
                    let (package_root, package_identity, origin) =
                        storage_ref.resolve_admit_metadata(&contents.path, contents.scope, None);
                    admission.prepare_file_fact(
                        &contents.path,
                        &contents.source,
                        &package_root,
                        package_identity,
                        origin,
                        SourceResolutionStratum::Base,
                    );
                    (contents, package_root, package_identity, origin)
                })
                .collect()
        } else {
            loaded
                .into_iter()
                .map(|contents| {
                    let (package_root, package_identity, origin) =
                        source_storage.resolve_admit_metadata(&contents.path, contents.scope, None);
                    (contents, package_root, package_identity, origin)
                })
                .collect()
        };
        let admitted = prepared_metadata
            .into_iter()
            .map(|(contents, package_root, package_identity, origin)| {
                source_storage.admit_source_with_metadata(
                    contents,
                    package_root,
                    package_identity,
                    origin,
                    SourceResolutionStratum::Base,
                    &mut catalogue.admission,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        if source_storage.source_roots.is_empty()
            && let Some(first) = admitted.first()
        {
            source_storage
                .syntax_trees
                .set_primary_source(first.source_id);
        }
        let parsed = parse_admitted(
            source_storage,
            admitted.into_iter().collect(),
            timings,
            catalogue,
        )?;
        let discovered = routing.discover(&parsed, source_storage, &mut retained_requests)?;
        imports.enqueue(discovered)?;
        source_storage.attach_parsed(parsed);
    }
    Ok(retained_requests)
}

impl SourceRouting<'_> {
    /// The sources the `use` items of one parsed batch select, under the
    /// import rules of this routing. Every source enters a compilation
    /// through here, the toolchain's Build prelude included.
    pub(super) fn discover(
        &self,
        parsed: &source_compiler::ParsedSourceBatch,
        source_storage: &mut SourceStorage,
        retained_requests: &mut Vec<PendingPackageImport>,
    ) -> Result<Vec<(PathBuf, source_provenance::DependencyScope)>, Vec<Diagnostic>> {
        let (result, packages) = match *self {
            SourceRouting::Compilation {
                package_inputs: Some(packages),
                phase,
            } => {
                let result = discover_package_imports(parsed, packages, phase, source_storage).map(
                    |(discovered, mut pending)| {
                        retained_requests.append(&mut pending);
                        discovered
                    },
                );
                (result, Some(packages))
            }
            SourceRouting::Compilation {
                package_inputs: None,
                ..
            } => (discover_imports(parsed, source_storage), None),
            SourceRouting::Query(inputs) => {
                (inputs.discover(parsed, source_storage), inputs.original())
            }
        };
        result.map_err(|mut diagnostics| {
            crate::attribute_diagnostics(&mut diagnostics, &source_storage.sources, packages);
            diagnostics
        })
    }
}

/// Parses admitted sources into the storage's forest. A file discovery
/// already parsed (`SourceStorage::take_retained_unit`) moves that parse in place when its
/// bytes are unchanged and uniquely owned, avoiding both re-parsing and
/// deep-cloning `SyntaxTrees`. Fresh non-toolchain files parse directly into
/// shared pages in `storage.syntax_trees`.
pub(super) fn core_routing_eligible(
    routing: SourceRouting<'_>,
    core_root: &std::path::Path,
) -> bool {
    match routing {
        SourceRouting::Compilation {
            package_inputs: Some(packages),
            ..
        } => packages.package_for_source(core_root).is_none(),
        SourceRouting::Compilation {
            package_inputs: None,
            ..
        } => true,
        SourceRouting::Query(inputs) => inputs.allows_direct_core_closure(core_root),
    }
}

fn try_admit_core_closure_batch(
    frontier: Vec<(PathBuf, source_provenance::DependencyScope)>,
    source_storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    routing: SourceRouting<'_>,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<Result<(), Vec<(PathBuf, source_provenance::DependencyScope)>>, Vec<Diagnostic>> {
    let Some(core) = source_storage
        .core_files
        .as_ref()
        .map(std::sync::Arc::clone)
    else {
        return Ok(Err(frontier));
    };
    if source_storage.core_root() != Some(core.root())
        || source_storage.default_package_root() == core.root()
        || source_storage.installed_roots.overlaps(core.root())
        || !core.owns_mount(&source_storage.filesystem)
        || !core_routing_eligible(routing, core.root())
    {
        return Ok(Err(frontier));
    }
    let declaration_query = matches!(routing, SourceRouting::Query(_));
    let scope_bit = |scope: source_provenance::DependencyScope| match scope {
        source_provenance::DependencyScope::Build => 1u8,
        source_provenance::DependencyScope::Product => 2u8,
    };

    // Read-only BFS over the verified direct core import closure. If any
    // reachable unit is unparsed, non-direct, or carries non-core imports,
    // return `frontier` untouched so ordinary frontier routing handles it.
    let mut seen = vec![0u8; core.len()];
    let mut closure: Vec<(usize, source_provenance::DependencyScope)> =
        Vec::with_capacity(frontier.len());
    for &(ref path, scope) in &frontier {
        let Some(index) = core.direct_index(path) else {
            return Ok(Err(frontier));
        };
        if core.resolved_unit(index).is_none() {
            return Ok(Err(frontier));
        }
        seen[index] |= scope_bit(scope);
        closure.push((index, scope));
    }
    let mut cursor = 0usize;
    while cursor < closure.len() {
        let (file_index, scope) = closure[cursor];
        cursor += 1;
        let Some((_, _, verified_imports)) = core.resolved_unit(file_index) else {
            return Ok(Err(frontier));
        };
        let target_bit = scope_bit(scope);
        for direct in verified_imports {
            if !direct.active_for(scope, declaration_query) {
                continue;
            }
            let target = direct.target;
            if (seen[target] & target_bit) != 0 {
                continue;
            }
            seen[target] |= target_bit;
            if imports.contains(core.file_path(target), scope) {
                continue;
            }
            if core.resolved_unit(target).is_none() {
                return Ok(Err(frontier));
            }
            closure.push((target, scope));
        }
    }

    let core_root = core.root().to_path_buf();
    let initial_len = frontier.len();
    for &(index, scope) in &closure[initial_len..] {
        imports.mark_loaded(core.file_path(index), scope);
    }
    let mut admitted = Vec::with_capacity(closure.len());
    let mut units = Vec::with_capacity(closure.len());
    for &(index, scope) in &closure {
        let (text, parsed, _) = core
            .resolved_unit(index)
            .expect("verified core closure unit remains retained");
        let path = core.file_path(index).to_path_buf();
        let origin = core.file_origin(index);
        let entry = catalogue
            .admission
            .admit_checked_instance(
                &mut source_storage.sources,
                path,
                std::sync::Arc::clone(text),
                core_root.clone(),
                None,
                origin,
                SourceResolutionStratum::Base,
                scope,
            )
            .map_err(|message| {
                vec![
                    Diagnostic::error(message)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        admitted.push(source_admission::LoadedSource {
            source_id: entry.source_id,
            path: entry.path.clone(),
            source: std::sync::Arc::clone(&entry.source),
            origin: Some(entry.origin),
            scope: entry.dependency_scope,
        });
        units.push(Some(std::sync::Arc::clone(parsed)));
    }
    if source_storage.source_roots.is_empty()
        && let Some(first) = admitted.first()
    {
        source_storage
            .syntax_trees
            .set_primary_source(first.source_id);
    }
    for (&(index, scope), loaded) in closure.iter().zip(&admitted) {
        let (_, _, verified_imports) = core
            .resolved_unit(index)
            .expect("verified core closure unit remains retained");
        for direct in verified_imports {
            if !direct.active_for(scope, declaration_query) {
                continue;
            }
            source_storage
                .resolved_imports
                .push(ResolvedSourceImport::core_file(
                    loaded.source_id,
                    direct.span,
                    direct.ordinal,
                    direct.authored_path.clone(),
                    direct.alias.clone(),
                    core.file_path(direct.target).to_path_buf(),
                ));
        }
    }
    let parsed = SourceInput(admitted.into_iter().collect()).append_reusing_arcs(
        &mut source_storage.syntax_trees,
        timings,
        units,
    )?;
    source_storage.attach_parsed(parsed);
    Ok(Ok(()))
}

fn try_admit_build_library_batch(
    frontier: Vec<(PathBuf, source_provenance::DependencyScope)>,
    source_storage: &mut SourceStorage,
    routing: SourceRouting<'_>,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<Result<(), Vec<(PathBuf, source_provenance::DependencyScope)>>, Vec<Diagnostic>> {
    let Some(build_lib) = source_storage
        .build_library_files
        .as_ref()
        .map(std::sync::Arc::clone)
    else {
        return Ok(Err(frontier));
    };
    if !source_storage
        .installed_roots
        .has_exclusive_build_library(build_lib.root())
        || !build_lib.owns_mount(&source_storage.filesystem)
        || !core_routing_eligible(routing, build_lib.root())
    {
        return Ok(Err(frontier));
    }
    let mut indices = Vec::with_capacity(frontier.len());
    for &(ref path, scope) in &frontier {
        let Some(index) = build_lib.direct_index(path) else {
            return Ok(Err(frontier));
        };
        let Some((_, _, verified_imports)) = build_lib.resolved_unit(index) else {
            return Ok(Err(frontier));
        };
        if !verified_imports.is_empty() {
            return Ok(Err(frontier));
        }
        indices.push((index, scope));
    }

    let library_root = build_lib.root().to_path_buf();
    let mut admitted = Vec::with_capacity(indices.len());
    let mut units = Vec::with_capacity(indices.len());
    for &(index, scope) in &indices {
        let (text, parsed, _) = build_lib
            .resolved_unit(index)
            .expect("verified build-library unit remains retained");
        let path = build_lib.file_path(index).to_path_buf();
        let origin = build_lib.file_origin(index);
        let entry = catalogue
            .admission
            .admit_checked_instance(
                &mut source_storage.sources,
                path,
                std::sync::Arc::clone(text),
                library_root.clone(),
                None,
                origin,
                SourceResolutionStratum::Base,
                scope,
            )
            .map_err(|message| {
                vec![
                    Diagnostic::error(message)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        admitted.push(source_admission::LoadedSource {
            source_id: entry.source_id,
            path: entry.path.clone(),
            source: std::sync::Arc::clone(&entry.source),
            origin: Some(entry.origin),
            scope: entry.dependency_scope,
        });
        units.push(Some(std::sync::Arc::clone(parsed)));
    }
    if source_storage.source_roots.is_empty()
        && let Some(first) = admitted.first()
    {
        source_storage
            .syntax_trees
            .set_primary_source(first.source_id);
    }
    let parsed = SourceInput(admitted.into_iter().collect()).append_reusing_arcs(
        &mut source_storage.syntax_trees,
        timings,
        units,
    )?;
    source_storage.attach_parsed(parsed);
    Ok(Ok(()))
}

fn collect_parsed_units(
    storage: &mut SourceStorage,
    files: &[source_admission::LoadedSource],
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<Vec<Option<std::sync::Arc<source_compiler::RetainedSourceParse>>>, Vec<Diagnostic>> {
    // Most installed frontiers repeat across siblings. Avoid locking the
    // shared parser table for every batch once this mount knows every unit.
    if (storage.core_files.is_some() || storage.build_library_files.is_some())
        && let Some(units) = files
            .iter()
            .map(|file| {
                storage
                    .core_files
                    .as_deref()
                    .and_then(|core| core.parsed(file))
                    .or_else(|| {
                        storage
                            .build_library_files
                            .as_deref()
                            .and_then(|build_lib| build_lib.parsed(file))
                    })
                    .map(Some)
            })
            .collect::<Option<Vec<_>>>()
    {
        return Ok(units);
    }
    let mut units = catalogue.toolchain_parsed_units(files, timings)?;
    if let Some(core) = storage.core_files.as_deref() {
        for (file, unit) in files.iter().zip(&units) {
            if let Some(unit) = unit {
                core.retain_parse(file, unit);
            }
        }
    }
    if let Some(build_lib) = storage.build_library_files.as_deref() {
        for (file, unit) in files.iter().zip(&units) {
            if let Some(unit) = unit {
                build_lib.retain_parse(file, unit);
            }
        }
    }
    let mut missing_positions = Vec::new();
    let mut missing_files = Vec::new();
    for (index, (file, slot)) in files.iter().zip(&mut units).enumerate() {
        if slot.is_some() {
            continue;
        }
        if let Some(unit) = storage.take_retained_unit(&file.path) {
            *slot = Some(unit);
        } else if let Some(entry) = &storage.entry
            && entry.path == file.path
        {
            *slot = Some(std::sync::Arc::clone(&entry.syntax));
        } else {
            missing_positions.push(index);
            missing_files.push(file.clone());
        }
    }
    if !missing_files.is_empty() {
        let parsed_missing = catalogue.parsed_units(&missing_files, timings)?;
        for (index, unit) in missing_positions.into_iter().zip(parsed_missing) {
            units[index] = Some(unit);
        }
    }
    Ok(units)
}

pub(super) fn parse_admitted(
    storage: &mut SourceStorage,
    admitted: source_admission::LoadedSources,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<source_compiler::ParsedSourceBatch, Vec<Diagnostic>> {
    let files = admitted.sources.span_or_empty(admitted.batch);
    let units = collect_parsed_units(storage, files, timings, catalogue)?;
    let parsed =
        SourceInput(admitted).append_reusing_arcs(&mut storage.syntax_trees, timings, units)?;
    for summary in parsed.sources.span_or_empty(parsed.batch) {
        if let Some(core) = storage.core_files.as_deref() {
            core.retain_verified_imports(summary);
        }
        if let Some(build_lib) = storage.build_library_files.as_deref() {
            build_lib.retain_verified_imports(summary);
        }
    }
    Ok(parsed)
}

pub(super) fn parse_admitted_with_retained(
    storage: &mut SourceStorage,
    admitted: source_admission::LoadedSources,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<
    (
        source_compiler::ParsedSourceBatch,
        Vec<Option<std::sync::Arc<source_compiler::RetainedSourceParse>>>,
    ),
    Vec<Diagnostic>,
> {
    let files = admitted.sources.span_or_empty(admitted.batch);
    let units = collect_parsed_units(storage, files, timings, catalogue)?;
    let retained = units.clone();
    let parsed =
        SourceInput(admitted).append_reusing_arcs(&mut storage.syntax_trees, timings, units)?;
    for summary in parsed.sources.span_or_empty(parsed.batch) {
        if let Some(core) = storage.core_files.as_deref() {
            core.retain_verified_imports(summary);
        }
        if let Some(build_lib) = storage.build_library_files.as_deref() {
            build_lib.retain_verified_imports(summary);
        }
    }
    Ok((parsed, retained))
}
