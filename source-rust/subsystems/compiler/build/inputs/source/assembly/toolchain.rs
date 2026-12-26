// Seeds core's compiler-default Build, toolchain Build prelude, catalog vocabulary, and float operations from captured core source.

use super::BuildSourceSelection;
use super::imports::{
    SourceRouting, core_routing_eligible, load_source_frontiers, parse_admitted,
    parse_admitted_with_retained,
};
use crate::source::source_imports::{ImportQueue, ResolvedSourceImport, SourceStorage};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use source_admission::{SourceContents, SourceOrigin, SourceResolutionStratum};
use std::path::Path;
use std::sync::Arc;

pub(super) fn append_default_build(
    storage: &mut SourceStorage,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<BuildSourceSelection, Vec<Diagnostic>> {
    let core = storage.core_capture().ok_or_else(|| {
        vec![
            Diagnostic::error("default Build requires the captured core library")
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
        ]
    })?;
    let source = core
        .tree()
        .read_to_string(Path::new("defaults/build.omg"))
        .map_err(|error| {
            vec![
                Diagnostic::error(format!("cannot read core's default Build: {error}"))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
            ]
        })?;
    let admitted = storage.admit_source(
        SourceContents {
            path: Path::new(source_admission::source_identity::DEFAULT_BUILD_PATH).into(),
            source,
            scope: source_provenance::DependencyScope::Build,
        },
        Some(SourceOrigin::Toolchain),
        SourceResolutionStratum::Base,
        &mut catalogue.admission,
    )?;
    let source_id = admitted.source_id;
    // A package with no Build-scope source of its own has parsed nothing
    // yet, so the default Build is the first source of this cohort and its
    // primary coordinate, as the first loaded source is in `load_imports`.
    // Only the first package of a compilation gets coordinate zero by
    // accident; a dependency without `build.omg` is admitted later.
    if storage.source_roots.is_empty() {
        storage.syntax_trees.set_primary_source(admitted.source_id);
    }
    let parsed = parse_admitted(
        storage,
        [admitted].into_iter().collect(),
        timings,
        catalogue,
    )?;
    let [unit] = parsed.sources.span_or_empty(parsed.batch) else {
        return Err(vec![
            Diagnostic::error("parser lost the core default Build source")
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
        ]);
    };
    let [name] = unit.root_items.build_machines() else {
        return Err(vec![
            Diagnostic::error("core's default Build must declare one free build machine")
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
        ]);
    };
    let entry = source_text::SourceSpan::new(source_id, *name);
    storage.attach_parsed(parsed);
    Ok(BuildSourceSelection::compiler_default(entry))
}

/// Adds the toolchain's Build prelude to a program that has a Build script.
///
/// The prelude is ordinary source and names core declarations through `use`
/// items, as any Build-scope source may (`wiki/spec/build/scoped_execution.md`,
/// "Two checked contexts": "Core's exact toolchain vocabulary is directly
/// available"). Its imports are therefore discovered and loaded under
/// `routing`, the rules every other source of this compilation went through.
/// It is added after the program's own sources are loaded because whether it
/// is needed, and under which name, is read from them.
pub(super) fn append_build_prelude(
    storage: &mut SourceStorage,
    imports: &mut ImportQueue,
    routing: SourceRouting<'_>,
    build_source: Option<BuildSourceSelection>,
    timings: &mut CompileTimings,
    catalogue: &mut source_compiler::CompilationSources,
) -> Result<
    Vec<source_compiler::representations::source_symbols::SourceScopedTopLevelBinding>,
    Vec<Diagnostic>,
> {
    let Some(prelude) = crate::source::source_imports::prepare_build_prelude(
        storage,
        build_source.map(BuildSourceSelection::source_id),
    ) else {
        return Ok(Vec::new());
    };
    let admitted = storage.admit_source(
        SourceContents {
            path: Path::new(source_admission::source_identity::BUILD_PRELUDE_ROOT).into(),
            source: Arc::clone(&prelude.source.declarations),
            scope: source_provenance::DependencyScope::Build,
        },
        Some(SourceOrigin::Toolchain),
        SourceResolutionStratum::Base,
        &mut catalogue.admission,
    )?;
    let mut bindings: Vec<_> = prelude
        .alias_for
        .map(|build_source| {
            source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::new(
                build_source,
                admitted.source_id,
                crate::build_declarations::BUILD_TYPE_NAME,
            )
        })
        .into_iter()
        .collect();
    let mut units = vec![admitted];
    let modules = &prelude.source.modules;
    let mut namespaces = Vec::with_capacity(modules.len());
    for &(namespace, ref text) in modules {
        let admitted = storage.admit_source(
            SourceContents {
                path: Path::new(source_admission::source_identity::BUILD_PRELUDE_ROOT)
                    .join(namespace)
                    .join("mod.omg")
                    .into_boxed_path(),
                source: Arc::clone(text),
                scope: source_provenance::DependencyScope::Build,
            },
            Some(SourceOrigin::Toolchain),
            SourceResolutionStratum::Base,
            &mut catalogue.admission,
        )?;
        namespaces.push((namespace, admitted.source_id));
        units.push(admitted);
    }
    let mut package_requests = Vec::new();
    let fast_prelude = storage.core_files.as_ref().map(Arc::clone).filter(|core| {
        storage.core_root() == Some(core.root())
            && storage.default_package_root() != core.root()
            && !storage.installed_roots.overlaps(core.root())
            && core.owns_mount(&storage.filesystem)
            && core_routing_eligible(routing, core.root())
            && core.build_prelude(prelude.source).is_some()
    });
    if let Some(core) = fast_prelude {
        let retained = core
            .build_prelude(prelude.source)
            .expect("verified build prelude remains retained");
        let unit_source_ids: Vec<_> = units.iter().map(|unit| unit.source_id).collect();
        let retained_arcs: Vec<_> = retained.units.iter().cloned().map(Some).collect();
        let parsed = source_compiler::SourceInput(units.into_iter().collect())
            .append_reusing_arcs(&mut storage.syntax_trees, timings, retained_arcs)?;
        storage.attach_parsed(parsed);
        let mut discovered = Vec::new();
        for (unit_position, direct_imports) in retained.imports.iter() {
            let importer_source_id = unit_source_ids[*unit_position];
            for direct in direct_imports.iter() {
                let target_path = core.file_path(direct.target);
                storage
                    .resolved_imports
                    .push(ResolvedSourceImport::core_file(
                        importer_source_id,
                        direct.span,
                        direct.ordinal,
                        direct.authored_path.clone(),
                        direct.alias.clone(),
                        target_path,
                    ));
                if !imports.contains(target_path, source_provenance::DependencyScope::Build) {
                    discovered.push((
                        target_path.to_path_buf(),
                        source_provenance::DependencyScope::Build,
                    ));
                }
            }
        }
        if !discovered.is_empty() {
            imports.enqueue(discovered)?;
        }
    } else {
        let (parsed, retained_units) =
            parse_admitted_with_retained(storage, units.into_iter().collect(), timings, catalogue)?;
        let discovered = routing.discover(&parsed, storage, &mut package_requests)?;
        if package_requests.is_empty()
            && let Some(core) = storage.core_files.as_deref()
        {
            core.retain_build_prelude(
                prelude.source,
                parsed.sources.span_or_empty(parsed.batch),
                &retained_units,
            );
        }
        storage.attach_parsed(parsed);
        imports.enqueue(discovered)?;
    }
    package_requests.extend(load_source_frontiers(
        storage, imports, routing, timings, catalogue,
    )?);
    if !package_requests.is_empty() {
        return Err(vec![Diagnostic::error(
            "the toolchain Build prelude imports only core, and one of its imports selects a package",
        ).with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid)]);
    }
    // Build's directly available vocabulary includes real code namespaces.
    // Bind their admitted source identities directly to the Build stage.
    let build_file_count = storage
        .sources
        .selected_files()
        .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
        .count();
    bindings.reserve(build_file_count.saturating_mul(namespaces.len()));
    for file in storage
        .sources
        .selected_files()
        .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
    {
        for &(namespace, declaration_source) in &namespaces {
            bindings.push(
                source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::prelude_module(
                    file.source_id,
                    declaration_source,
                    namespace,
                ),
            );
        }
    }
    Ok(bindings)
}

// Both ordinary assembly and a paused Build's Product query use the same
// captured core declarations. Queueing a path grants no source authority:
// loading still goes through SourceStorage's immutable capture and scoped
// source selection before resolution authenticates any catalog declaration.
pub(super) fn seed_core_vocabulary(
    imports: &mut ImportQueue,
    core_root: &Path,
    scope: source_provenance::DependencyScope,
) {
    // Checked assembly reaches its catalog service even when source omits an
    // authored ceiling and contains no qualified reference to the service.
    for file in [
        "hardware/assembly.omg",
        "hardware/code_layout.omg",
        "collections/indexing.omg",
        "float/float_operations.omg",
        "memory/layout.omg",
    ] {
        imports.seed(core_root.join(file), scope);
    }
}
