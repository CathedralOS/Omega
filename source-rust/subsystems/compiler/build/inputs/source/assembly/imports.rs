// Drives frontier-by-frontier source loading, import discovery under compilation or query routing, and cached parse reuse for assembly.

use crate::PackageCompilationInputs;
use crate::source::source_imports::{
    ImportQueue, PackageImportPhase, PendingPackageImport, ResolvedSourceImport, SourceStorage,
    discover_imports, discover_package_imports, validate_package_source_frontier,
};
use artifacts::compile_timings::CompileTimings;
use build_consent::sorted_slice::search_sorted;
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
    load_source_frontiers(
        source_storage,
        imports,
        SourceRouting::Compilation {
            package_inputs,
            phase,
        },
        timings,
        catalogue,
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

pub(super) fn load_source_frontiers(
    source_storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    routing: SourceRouting<'_>,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<Vec<PendingPackageImport>, Vec<Diagnostic>> {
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
        let frontier = match try_admit_compiler_library_batch(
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
            source_storage.compiler_library_files.as_deref(),
            timings,
        )?;
        let prepared_metadata: Vec<_> = loaded
            .into_iter()
            .map(|contents| {
                let (package_root, package_identity, origin) =
                    source_storage.resolve_admit_metadata(&contents.path, contents.scope, None);
                (contents, package_root, package_identity, origin)
            })
            .collect();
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

fn admit_verified_toolchain_units<Cache>(
    entries: &[(usize, source_provenance::DependencyScope)],
    root: &std::path::Path,
    source_storage: &mut SourceStorage,
    catalogue: &mut source_compiler::CompilationSources,
    cache: &Cache,
    resolve_entry: impl Fn(
        &Cache,
        usize,
    ) -> (
        &std::path::Path,
        source_admission::SourceOrigin,
        source_admission::SlabStr,
        std::sync::Arc<source_compiler::RetainedSourceParse>,
    ),
) -> Result<
    (
        Vec<source_admission::LoadedSource>,
        Vec<Option<std::sync::Arc<source_compiler::RetainedSourceParse>>>,
    ),
    Vec<Diagnostic>,
> {
    let root_path = root.to_path_buf();
    let mut admitted = Vec::with_capacity(entries.len());
    let mut units = Vec::with_capacity(entries.len());
    for &(index, scope) in entries {
        let (path, origin, text, parsed) = resolve_entry(cache, index);
        let entry = catalogue
            .admission
            .admit_checked_instance(
                &mut source_storage.sources,
                path.to_path_buf(),
                text,
                root_path.clone(),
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
            source: entry.source.clone(),
            origin: Some(entry.origin),
            scope: entry.dependency_scope,
        });
        units.push(Some(parsed));
    }
    if source_storage.source_roots.is_empty()
        && let Some(first) = admitted.first()
    {
        source_storage
            .syntax_trees
            .set_primary_source(first.source_id);
    }
    Ok((admitted, units))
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

    let initial_len = frontier.len();
    for &(index, scope) in &closure[initial_len..] {
        imports.mark_loaded(core.file_path(index), scope);
    }
    let (admitted, units) = admit_verified_toolchain_units(
        &closure,
        core.root(),
        source_storage,
        catalogue,
        core.as_ref(),
        |cache, index| {
            let (text, parsed, _) = cache
                .resolved_unit(index)
                .expect("verified core closure unit remains retained");
            (
                cache.file_path(index),
                cache.file_origin(index),
                text.clone(),
                std::sync::Arc::clone(parsed),
            )
        },
    )?;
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
                    core.file_path(direct.target),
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

    let (admitted, units) = admit_verified_toolchain_units(
        &indices,
        build_lib.root(),
        source_storage,
        catalogue,
        build_lib.as_ref(),
        |cache, index| {
            let (text, parsed, _) = cache
                .resolved_unit(index)
                .expect("verified build-library unit remains retained");
            (
                cache.file_path(index),
                cache.file_origin(index),
                text.clone(),
                std::sync::Arc::clone(parsed),
            )
        },
    )?;
    let parsed = SourceInput(admitted.into_iter().collect()).append_reusing_arcs(
        &mut source_storage.syntax_trees,
        timings,
        units,
    )?;
    source_storage.attach_parsed(parsed);
    Ok(Ok(()))
}

fn try_admit_compiler_library_batch(
    frontier: Vec<(PathBuf, source_provenance::DependencyScope)>,
    source_storage: &mut SourceStorage,
    routing: SourceRouting<'_>,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<Result<(), Vec<(PathBuf, source_provenance::DependencyScope)>>, Vec<Diagnostic>> {
    let Some(compiler_lib) = source_storage
        .compiler_library_files
        .as_ref()
        .map(std::sync::Arc::clone)
    else {
        return Ok(Err(frontier));
    };
    if !source_storage
        .installed_roots
        .has_exclusive_compiler_library(compiler_lib.root())
        || !compiler_lib.owns_mount(&source_storage.filesystem)
        || !core_routing_eligible(routing, compiler_lib.root())
    {
        return Ok(Err(frontier));
    }
    let mut indices = Vec::with_capacity(frontier.len());
    for &(ref path, scope) in &frontier {
        let Some(index) = compiler_lib.direct_index(path) else {
            return Ok(Err(frontier));
        };
        let Some((_, _, verified_imports)) = compiler_lib.resolved_unit(index) else {
            return Ok(Err(frontier));
        };
        if !verified_imports.is_empty() {
            return Ok(Err(frontier));
        }
        indices.push((index, scope));
    }

    let (admitted, units) = admit_verified_toolchain_units(
        &indices,
        compiler_lib.root(),
        source_storage,
        catalogue,
        compiler_lib.as_ref(),
        |cache, index| {
            let (text, parsed, _) = cache
                .resolved_unit(index)
                .expect("verified compiler-library unit remains retained");
            (
                cache.file_path(index),
                cache.file_origin(index),
                text.clone(),
                std::sync::Arc::clone(parsed),
            )
        },
    )?;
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
    if (storage.core_files.is_some()
        || storage.build_library_files.is_some()
        || storage.compiler_library_files.is_some())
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
                    .or_else(|| {
                        storage
                            .compiler_library_files
                            .as_deref()
                            .and_then(|compiler_lib| compiler_lib.parsed(file))
                    })
                    .map(Some)
            })
            .collect::<Option<Vec<_>>>()
    {
        return Ok(units);
    }
    let mut units = catalogue.toolchain_parsed_units(files, timings)?;
    for cache in [
        storage.core_files.as_deref(),
        storage.build_library_files.as_deref(),
        storage.compiler_library_files.as_deref(),
    ]
    .into_iter()
    .flatten()
    {
        for (file, unit) in files.iter().zip(&units) {
            if let Some(unit) = unit {
                cache.retain_parse(file, unit);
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
            && entry.path.as_ref() == file.path.as_ref()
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

fn append_parsed_units(
    storage: &mut SourceStorage,
    admitted: source_admission::LoadedSources,
    units: Vec<Option<std::sync::Arc<source_compiler::RetainedSourceParse>>>,
    timings: &mut CompileTimings,
) -> Result<source_compiler::ParsedSourceBatch, Vec<Diagnostic>> {
    let parsed =
        SourceInput(admitted).append_reusing_arcs(&mut storage.syntax_trees, timings, units)?;
    for summary in parsed.sources.span_or_empty(parsed.batch) {
        for cache in [
            storage.core_files.as_deref(),
            storage.build_library_files.as_deref(),
            storage.compiler_library_files.as_deref(),
        ]
        .into_iter()
        .flatten()
        {
            cache.retain_verified_imports(summary);
        }
    }
    Ok(parsed)
}

pub(super) fn parse_admitted(
    storage: &mut SourceStorage,
    admitted: source_admission::LoadedSources,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<source_compiler::ParsedSourceBatch, Vec<Diagnostic>> {
    let files = admitted.sources.span_or_empty(admitted.batch);
    let units = collect_parsed_units(storage, files, timings, catalogue)?;
    append_parsed_units(storage, admitted, units, timings)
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
    let parsed = append_parsed_units(storage, admitted, units, timings)?;
    Ok((parsed, retained))
}
