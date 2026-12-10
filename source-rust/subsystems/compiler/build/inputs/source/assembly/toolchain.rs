//! Seed the selected core Build, prelude and language vocabulary from captured source.

use super::BuildSourceSelection;
use super::imports::{SourceRouting, load_source_frontiers};
use crate::source::source_imports::{ImportQueue, SourceStorage};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use source_admission::{SourceContents, SourceOrigin, SourceResolutionStratum};
use source_compiler::SourceInput;
use std::path::{Path, PathBuf};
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
            path: PathBuf::from(source_admission::source_identity::DEFAULT_BUILD_PATH),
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
    let parsed =
        SourceInput([admitted].into_iter().collect()).append(&mut storage.syntax_trees, timings)?;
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
            path: PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
            source: Arc::from(prelude.source.declarations),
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
    let modules = prelude.source.modules;
    let mut namespaces = Vec::with_capacity(modules.len());
    for (namespace, text) in modules {
        let admitted = storage.admit_source(
            SourceContents {
                path: Path::new(source_admission::source_identity::BUILD_PRELUDE_ROOT)
                    .join(namespace)
                    .join("mod.omg"),
                source: Arc::from(text),
                scope: source_provenance::DependencyScope::Build,
            },
            Some(SourceOrigin::Toolchain),
            SourceResolutionStratum::Base,
            &mut catalogue.admission,
        )?;
        namespaces.push((namespace, admitted.source_id));
        units.push(admitted);
    }
    let lookup_keys: Vec<(PathBuf, Arc<str>)> = units
        .iter()
        .map(|unit| (unit.path.clone(), Arc::clone(&unit.source)))
        .collect();
    let mut retained_units =
        crate::source::source_imports::parsed_unit_table::lookup_parsed_units(&lookup_keys);
    let missing: Vec<usize> = retained_units
        .iter()
        .enumerate()
        .filter_map(|(i, slot)| slot.is_none().then_some(i))
        .collect();
    if !missing.is_empty() {
        let to_parse: source_admission::LoadedSources = missing
            .iter()
            .enumerate()
            .map(|(offset, &i)| source_admission::LoadedSource {
                source_id: source_text::SourceId(usize::MAX - offset),
                path: units[i].path.clone(),
                source: Arc::clone(&units[i].source),
                origin: units[i].origin,
                scope: units[i].scope,
            })
            .collect();
        let freshly_parsed = SourceInput(to_parse).into_parsed_units(timings)?;
        let mut to_retain = Vec::with_capacity(missing.len());
        for (i, parsed_unit) in missing.into_iter().zip(freshly_parsed) {
            let parsed_unit = Arc::new(parsed_unit);
            to_retain.push((
                units[i].path.clone(),
                Arc::clone(&units[i].source),
                Arc::clone(&parsed_unit),
            ));
            retained_units[i] = Some(parsed_unit);
        }
        crate::source::source_imports::parsed_unit_table::retain_parsed_units(to_retain);
    }
    let parsed = SourceInput(units.into_iter().collect()).append_reusing_arcs(
        &mut storage.syntax_trees,
        timings,
        retained_units,
    )?;
    let mut package_requests = Vec::new();
    let discovered = routing.discover(&parsed, storage, &mut package_requests)?;
    storage.attach_parsed(parsed);
    imports.enqueue(discovered)?;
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
    for file in ["hardware/assembly.omg", "hardware/code_layout.omg", "collections/indexing.omg"] {
        imports.seed(core_root.join(file), scope);
    }
}

pub(super) fn sources_mention_floats(
    source_storage: &crate::source::source_imports::SourceStorage,
    scope: source_provenance::DependencyScope,
) -> bool {
    source_storage
        .sources
        .selected_files()
        .filter(|file| file.dependency_scope == scope)
        .any(|file| {
            let text = file.source.as_ref();
            text.contains("f32")
                || text.contains("f64")
                || text.contains("Float")
                || text.contains("F32")
                || text.contains("F64")
        })
        || source_storage
            .syntax_trees
            .float_literal_spans()
            .any(|span| {
                source_storage.sources.file_at(span).is_some_and(|file| {
                    source_storage.sources.source_is_selected(file.source_id)
                        && file.dependency_scope == scope
                })
            })
}
