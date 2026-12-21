// Drives frontier-by-frontier source loading, import discovery under compilation or query routing, and cached parse reuse for assembly.

use crate::PackageCompilationInputs;
use crate::source::source_imports::{
    ImportQueue, PackageImportPhase, PendingPackageImport, SourceStorage, discover_imports,
    discover_package_imports, validate_package_source_frontier,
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
            timings,
        )?;
        let admitted = loaded
            .into_iter()
            .map(|contents| {
                source_storage.admit_source(
                    contents,
                    None,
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
/// already parsed (`take_retained_unit`) moves that parse in place when its
/// bytes are unchanged and uniquely owned, avoiding both re-parsing and
/// deep-cloning `SyntaxTrees`. Fresh non-toolchain files parse directly into
/// shared pages in `storage.syntax_trees`.
pub(super) fn parse_admitted(
    storage: &mut SourceStorage,
    admitted: source_admission::LoadedSources,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<source_compiler::ParsedSourceBatch, Vec<Diagnostic>> {
    crate::core_artifact_store::ensure_registered();
    let files = admitted.sources.span_or_empty(admitted.batch);
    // Most installed frontiers repeat across siblings. Avoid locking the
    // shared parser table for every batch once this mount knows every unit.
    if let Some(core) = storage.core_files.as_deref()
        && let Some(units) = files
            .iter()
            .map(|file| core.parsed(file).map(Some))
            .collect::<Option<Vec<_>>>()
    {
        return SourceInput(admitted).append_reusing_arcs(
            &mut storage.syntax_trees,
            timings,
            units,
        );
    }
    let mut units = catalogue.toolchain_parsed_units(files, timings)?;
    if let Some(core) = storage.core_files.as_deref() {
        for (file, unit) in files.iter().zip(&units) {
            if let Some(unit) = unit {
                core.retain_parse(file, unit);
            }
        }
    }
    let mut missing_positions = Vec::new();
    let mut missing_files = Vec::new();
    for (index, (file, slot)) in files.iter().zip(&mut units).enumerate() {
        if slot.is_some() {
            continue;
        }
        if let Some(unit) = crate::source::source_imports::take_retained_unit(
            &mut storage.package_roots,
            &file.path,
        ) {
            *slot = Some(unit);
        } else if let Some(entry) = &storage.entry
            && entry.path == file.path
        {
            *slot = Some(std::sync::Arc::clone(&entry.syntax));
        } else if let Some(unit) = catalogue.lookup_cached_parse(file) {
            *slot = Some(unit);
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
    SourceInput(admitted).append_reusing_arcs(&mut storage.syntax_trees, timings, units)
}
