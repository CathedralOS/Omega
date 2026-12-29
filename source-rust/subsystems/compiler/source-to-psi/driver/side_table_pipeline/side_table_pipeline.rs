// Mechanism (Notes Last Updated: 2026-12-17)
//
// We drive the additive zero-copy frontend pipeline (`Stages 02 -> 07`) over
// frozen `SyntaxTrees`:
//   - Stage 02 (`resolve_side_table`): resolves
//     symbols into `ResolvedSideTable` and optionally injects pre-verified
//     Section 6 upstream interface summaries without lexing upstream bodies.
//   - Stage 03 (`type_resolved_syntax_program`): populates `TypedSideTable`.
//   - Stage 04 (`prepare_syntax_side_table_with_options`): builds
//     `PreparedSideTable`, settles compile-time constants via
//     `settle_stage04_side_table_constants`, and evaluates any fixed-layout or
//     domain-access policies.
//   - Stage 05 (`lower_side_table_compilation`): lowers into canonical
//     Terminal Psi (`Elaboration`, `MathematicalSignature`, `GenericForms`),
//     then drops all frontend
//     AST/side-table allocations at `:TranslationCliff` before Stage 06 runs.
//   - Stage 06 (`judge_publication`): checks `SideTableLoweredCompilation`
//     (whose `Source = ()` enforces that no frontend state survives lowering).
//   - Stage 07 (`publish_checked_program`): seals the accepted program.
//     Modular containers derive their interface from the portable artifact.

// Scope Boundary
//
// This module owns target-neutral side-table lowering, checking, and
// portable Psi publication. Full Build-policy product orchestration
// lives in `compile_product/`, and native lowering lives in `psi-to-code/`.

// Provenance
//
// Manifest-driven multi-file loading lives in `side_table_pipeline/manifest.rs`
// and end-to-end integration tests live in `side_table_pipeline/tests.rs`.

use std::hash::BuildHasher;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use artifacts::compile_timings::CompileTimings;
use checked_program_to_psi::{ProducedTerminalProgram, publish_checked_program};
use diagnostics::Diagnostic;
use language_core::bundled_files::BundledFile;
use lowered_program_to_checked_program::{
    AcceptedAdvisories, CheckedPublication, ProofWorkPolicy, judge_publication,
};
use optimization::PsiOptimizationSelections;
use prepared_source::side_table::SpecId;
use prepared_typed_trees_to_lowered_program::{
    SideTableEntryScope, SideTableLoweringInput, SideTableLoweringRequest,
};
use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};
use terminal_check_tables::compilation::CompilationForPublication;
use terminal_check_tables::mathematics::MathematicalSignature;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};
use typed_trees_to_prepared_typed_trees::{
    SpecializationRequest, prepare_syntax_side_table_with_options,
};

use crate::driver::frontend_stats::FrontendStageStats;

#[cfg(test)]
mod tests;

/// Namespace the enclosing machine using its admitted package directory.
#[cold]
pub(crate) fn resolution_diagnostics(
    resolved_program: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    sources: Option<&crate::source_inputs::SourceMap>,
) -> Vec<Diagnostic> {
    let mut diagnostics = resolved_program.resolution_diagnostics();
    if let Some(sources) = sources {
        for (diagnostic, refusal) in diagnostics
            .iter_mut()
            .zip(resolved_program.side_table.refusals())
        {
            use symbol_resolved_trees::side_table::TypeLookup;
            if let Some(TypeLookup::ValueLookup(Some(owner)) | TypeLookup::Call(Some(owner))) =
                refusal.type_lookup
                && let syntax_trees::item::Item::Machine(machine) =
                    resolved_program.ast.root_item(owner)
                && let Some(file) = sources.get(machine.name.source_span().source_id)
                && let Ok(namespace) = file.directory_namespace()
                && !namespace.is_empty()
            {
                diagnostic.message.push_str(&format!(
                    " ({}::{})",
                    namespace.join("::"),
                    machine.name.as_str(&resolved_program.ast)
                ));
            }
        }
    }
    diagnostics
}

/// Stage 05 reports source violations in the language of the authored rule.
/// Keep the authored span and leave internal table coordinates out of the message.
#[cold]
#[inline(never)]
pub(crate) fn lowering_diagnostics(refusal: terminal_check_tables::Refusal) -> Vec<Diagnostic> {
    let mut diagnostic = match refusal.reason {
        terminal_check_tables::RefusalReason::Unestablished => {
            Diagnostic::error(format!("unestablished storage: {}", refusal.detail))
                .with_refusal_kind(diagnostics::CheckingRefusalKind::UnestablishedStorage)
        }
        terminal_check_tables::RefusalReason::Violation => Diagnostic::error(refusal.detail)
            .with_refusal_kind(diagnostics::CheckingRefusalKind::RuleViolation),
        terminal_check_tables::RefusalReason::ConflictingLoan(_) => {
            Diagnostic::error(refusal.detail)
                .with_refusal_kind(diagnostics::CheckingRefusalKind::ConflictingLoan)
        }
        terminal_check_tables::RefusalReason::Unsupported => {
            Diagnostic::error(format!("unsupported construct: {}", refusal.detail))
        }
        terminal_check_tables::RefusalReason::ForeignIdentity => Diagnostic::error(format!(
            "invalid reference during lowering: {}",
            refusal.detail
        )),
        terminal_check_tables::RefusalReason::Unproved(_)
        | terminal_check_tables::RefusalReason::NotConserved
        | terminal_check_tables::RefusalReason::Conflict
        | terminal_check_tables::RefusalReason::ExceededCeiling(_) => {
            Diagnostic::error(refusal.detail)
        }
    };
    diagnostic.source_span = refusal.source_span;
    diagnostics::DiagnosticStage::Lowering.attribute(vec![diagnostic])
}

/// Request for compiling frozen [`syntax_trees::SyntaxTrees`] through the additive
/// side-table frontend (`Stages 02 -> 06`).
pub struct SideTablePipelineRequest {
    pub resolution: ResolutionRequest,
    pub imported_interfaces: Vec<symbol_resolved_trees::side_table::ImportedInterfaceSummary>,
    pub specialization_requests: Vec<SpecializationRequest>,
    pub compile_time_requests:
        Vec<crate::compile_time_invocations::side_table::SideTableExecutionRequest>,
    pub entry_specialization: Option<SpecId>,
    pub entry_machine_name: Option<Box<str>>,
    pub entry_binding: Option<crate::declaration_selection::ProductEntryBinding>,
    pub optimization: PsiOptimizationSelections,
    pub proof_policy: ProofWorkPolicy,
}

/// Default bundled `omega::language::core` files preloaded by
/// [`SideTablePipelineRequest::with_bundled_core`] so ordinary programs using
/// array/slice indexing or `Nat::BoundedDistance` termination ranking compile
/// without manual toolchain wiring.
pub const DEFAULT_BUNDLED_CORE_FILES: &[BundledFile] =
    &[BundledFile::CoreIndexing, BundledFile::CoreNat];

/// Bundled `core/proof/algebra.omg` source required by `core/math/nat.omg`
/// (`CommutativeSemiring` conformances for `Nat`).
const BUNDLED_CORE_ALGEBRA_SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../source/library/core/proof/algebra.omg"
));

fn append_toolchain_core_unit(
    syntax: &mut syntax_trees::SyntaxTrees,
    sources: &mut crate::source_inputs::SourceMap,
    scratch: &mut tokens::TokenScratch,
    relative: &str,
    source_text: &str,
) -> Result<(), Vec<Diagnostic>> {
    let core_root = Path::new("core");
    let path = core_root.join(relative);
    if sources.files().any(|file| {
        file.origin == source_admission::SourceOrigin::Toolchain
            && file.path.as_ref() == path.as_path()
    }) {
        return Ok(());
    }
    let source_id = sources
        .add_with_metadata(
            path,
            source_text.to_owned(),
            core_root.to_path_buf(),
            None,
            source_admission::SourceOrigin::Toolchain,
        )
        .source_id;
    let lexed = source_lexer::lex_unit_reusing(source_text, scratch).map_err(|error| {
        vec![Diagnostic::error(format!(
            "bundled core file `{relative}` failed to lex: {error:?}"
        ))]
    })?;
    source_parser::parse_with_shared_source(
        syntax,
        source_id,
        source_files::SlabStr::from(source_text),
        &lexed,
    )
    .map_err(|error| {
        vec![Diagnostic::error(format!(
            "bundled core file `{relative}` failed to parse: {error:?}"
        ))]
    })?;
    Ok(())
}

/// Parses and appends bundled `omega::language::core` files as
/// `SourceOrigin::Toolchain` units under the `core` package root into `syntax`
/// and `sources`.
pub fn append_bundled_core_files(
    syntax: &mut syntax_trees::SyntaxTrees,
    sources: &mut crate::source_inputs::SourceMap,
    files: &[BundledFile],
) -> Result<(), Vec<Diagnostic>> {
    let mut scratch = tokens::TokenScratch::default();
    for &file in files {
        if file == BundledFile::CoreNat {
            let foundation_source =
                std::str::from_utf8(bundled_declarations::bytes(BundledFile::CoreFoundation))
                    .map_err(|_| {
                        vec![Diagnostic::error(
                            "bundled core file `proof/foundation.omg` is not valid UTF-8",
                        )]
                    })?;
            append_toolchain_core_unit(
                syntax,
                sources,
                &mut scratch,
                BundledFile::CoreFoundation.core_relative_path(),
                foundation_source,
            )?;
            append_toolchain_core_unit(
                syntax,
                sources,
                &mut scratch,
                "proof/algebra.omg",
                BUNDLED_CORE_ALGEBRA_SOURCE,
            )?;
        }
        let relative = file.core_relative_path();
        let source_text = std::str::from_utf8(bundled_declarations::bytes(file)).map_err(|_| {
            vec![Diagnostic::error(format!(
                "bundled core file `{relative}` is not valid UTF-8"
            ))]
        })?;
        append_toolchain_core_unit(syntax, sources, &mut scratch, relative, source_text)?;
    }
    Ok(())
}

/// Package and bundled-library roots used by
/// [`SideTablePipelineRequest::from_entry_file_with_imports`] to transitively load
/// sibling `.omg` files and `{omega}/language/...` / `{system}/...` imports into
/// a single [`SideTablePipelineRequest`].
#[derive(Debug, Clone)]
pub struct SideTableImportRoots {
    /// Path to the bundled `source/library/` root (serving `{omega}/language/<pkg>/...`
    /// and `{<pkg>}/...` such as `{system}/console/console.omg`).
    pub library_root: Box<Path>,
    /// Additional named local package roots (`(package_name, directory_path)`),
    /// such as sibling packages referenced via `Source::Path { location: "..." }`
    /// in a sample's `build.omg`.
    pub named_packages: Vec<(Box<str>, Box<Path>)>,
}

impl Default for SideTableImportRoots {
    fn default() -> Self {
        Self {
            library_root: Path::new("").into(),
            named_packages: Vec::new(),
        }
    }
}

mod manifest;

// Stop at a known file. Only a new path proceeds to source admission.
type ImportSource = std::ops::ControlFlow<
    source_text::SourceId,
    (PathBuf, PathBuf, source_admission::SourceOrigin),
>;

struct ImportIndex<'a> {
    sources: &'a crate::source_inputs::SourceMap,
    paths: &'a arena::InlineProbeTable<source_text::SourceId>,
}

impl ImportIndex<'_> {
    fn lookup(&self, path: &Path) -> Option<source_text::SourceId> {
        self.paths
            .get(arena::BuildIndexHasher.hash_one(path), |&id| {
                self.sources
                    .get(id)
                    .expect("indexed source was admitted")
                    .path
                    .as_ref()
                    == path
            })
            .copied()
    }
}

impl SideTableImportRoots {
    pub fn with_library_root(library_root: impl Into<PathBuf>) -> Self {
        Self {
            library_root: library_root.into().into_boxed_path(),
            named_packages: Vec::new(),
        }
    }

    fn resolve_import_path(
        &self,
        importer: &source_admission::SourceFile,
        target: &crate::SourceImportTarget,
        mut probe: impl FnMut(
            &Path,
            &Path,
            &Path,
            Option<source_admission::SourceOrigin>,
        ) -> Option<ImportSource>,
    ) -> Option<ImportSource> {
        use source_admission::SourceOrigin;
        let relative = Path::new(&*target.path);
        let rel = relative.components().as_path();
        match target.root.as_deref() {
            None => {
                let directory = importer.path.parent()?;
                let root = importer.package_root.as_ref();
                probe(root, rel, root, None).or_else(|| {
                    if directory == root {
                        return None;
                    }
                    probe(directory, rel, root, None)
                })
            }
            Some("omega") => {
                let mut components = rel.components();
                let first = components.next()?;
                let package = if first.as_os_str() == "language" {
                    components.next()?
                } else {
                    first
                };
                let root = self.library_root.join(package);
                probe(
                    &root,
                    components.as_path(),
                    &root,
                    Some(SourceOrigin::Toolchain),
                )
            }
            Some(package) => {
                let mut named = self
                    .named_packages
                    .iter()
                    .filter(|(name, _)| name.as_ref() == package);
                if let Some((_, directory)) = named.next() {
                    if named.next().is_some() {
                        return None;
                    }
                    if let Some(found) = probe(directory, rel, directory, Some(SourceOrigin::User))
                    {
                        return Some(found);
                    }
                    if let Some(parent) = directory.parent()
                        && let Some(found) = probe(parent, rel, directory, Some(SourceOrigin::User))
                    {
                        return Some(found);
                    }
                }
                let root = self.library_root.join(package);
                probe(&root, rel, &root, Some(SourceOrigin::Toolchain))
            }
        }
    }
}

impl SideTablePipelineRequest {
    /// Transitively loads `entry_path` together with all reachable sibling `.omg`
    /// files and `{omega}/language/...` / `{system}/...` / local-package imports
    /// into a single [`SideTablePipelineRequest`] with `top_level_bindings` wired
    /// for Stage 02 side-table resolution.
    pub fn from_entry_file_with_imports(
        entry_path: &Path,
        roots: &SideTableImportRoots,
        timings: &mut CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        let canonical_entry =
            std::fs::canonicalize(entry_path).unwrap_or_else(|_| entry_path.to_path_buf());
        let entry_dir = canonical_entry
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();

        let mut sources = crate::source_inputs::SourceMap::default();
        let canonical_library = std::cell::OnceCell::new();
        let mut candidate = PathBuf::new();
        let mut package_roots = arena::InlineProbeTable::<(Box<Path>, Box<Path>)>::new();
        let mut loaded_paths = arena::InlineProbeTable::<source_text::SourceId>::new();
        let entry_hash = arena::BuildIndexHasher.hash_one(&canonical_entry);
        let entry_text = std::fs::read_to_string(&canonical_entry).map_err(|error| {
            vec![Diagnostic::error(format!(
                "failed to read entry source `{}`: {error}",
                canonical_entry.display()
            ))]
        })?;
        let entry_source_id = sources
            .add_checked_instance(
                canonical_entry,
                entry_text,
                entry_dir,
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        loaded_paths.push_unchecked(entry_hash, entry_source_id);

        let mut syntax = crate::SourceSyntax::new(entry_source_id);
        let mut top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding> =
            Vec::new();

        let mut queue_cursor = 0usize;
        // The insertion-ordered path index is also the breadth-first worklist.
        while let Some(&source_id) = loaded_paths.get_by_index(queue_cursor) {
            queue_cursor += 1;
            let first_binding = top_level_bindings.len();
            let file = sources.get(source_id).expect("queued source was admitted");
            let loaded: source_files::LoadedSources = std::iter::once(source_files::LoadedSource {
                source_id,
                path: file.path.clone(),
                source: file.source.clone(),
                origin: Some(file.origin),
                scope: file.dependency_scope,
            })
            .collect();
            let batch =
                crate::SourceInput(loaded).append_with_toolchain_store(&mut syntax, timings)?;
            let summaries = batch.sources.span_or_empty(batch.batch);
            for summary in summaries {
                for import in &summary.imports {
                    let importer = sources.get(source_id).expect("queued source was admitted");
                    let index = ImportIndex {
                        sources: &sources,
                        paths: &loaded_paths,
                    };
                    let resolved = roots.resolve_import_path(
                        importer,
                        &import.target,
                        |base, relative, root, origin| {
                            candidate.clear();
                            candidate.push(base);
                            candidate.push(relative);
                            if let Some(id) = index.lookup(&candidate) {
                                return Some(ImportSource::Break(id));
                            }
                            if !candidate.is_file() {
                                return None;
                            }
                            let path = std::fs::canonicalize(&candidate)
                                .unwrap_or_else(|_| candidate.clone());
                            if let Some(id) = index.lookup(&path) {
                                return Some(ImportSource::Break(id));
                            }
                            let origin = origin.unwrap_or_else(|| {
                                if !roots.library_root.as_os_str().is_empty()
                                    && (path.starts_with(&roots.library_root)
                                        || canonical_library
                                            .get_or_init(|| {
                                                std::fs::canonicalize(&roots.library_root).ok()
                                            })
                                            .as_ref()
                                            .is_some_and(|library| path.starts_with(library)))
                                {
                                    source_admission::SourceOrigin::Toolchain
                                } else {
                                    source_admission::SourceOrigin::User
                                }
                            });
                            let package = if root == importer.package_root.as_ref() {
                                root.to_path_buf()
                            } else {
                                // Resolve a named package once per import traversal. Preserve
                                // exact path equality even when the hash collides.
                                let (slot, _) = package_roots.insert_or_get_index(
                                    arena::BuildIndexHasher.hash_one(root),
                                    |(known, _)| known.as_ref() == root,
                                    || {
                                        (
                                            root.into(),
                                            std::fs::canonicalize(root)
                                                .unwrap_or_else(|_| root.to_path_buf())
                                                .into_boxed_path(),
                                        )
                                    },
                                );
                                package_roots
                                    .get_by_index(slot)
                                    .expect("registered package root")
                                    .1
                                    .to_path_buf()
                            };
                            Some(ImportSource::Continue((path, package, origin)))
                        },
                    );
                    let Some(resolved) = resolved else {
                        continue;
                    };
                    let target_source_id = match resolved {
                        ImportSource::Break(id) => id,
                        ImportSource::Continue((path, package, origin)) => {
                            let text = std::fs::read_to_string(&path).map_err(|error| {
                                vec![Diagnostic::error(format!(
                                    "failed to read imported source `{}`: {error}",
                                    path.display()
                                ))]
                            })?;
                            let hash = arena::BuildIndexHasher.hash_one(&path);
                            let id = sources
                                .add_checked_instance(
                                    path,
                                    text,
                                    package,
                                    None,
                                    origin,
                                    source_admission::SourceResolutionStratum::Base,
                                    source_provenance::DependencyScope::Product,
                                )
                                .source_id;
                            loaded_paths.push_unchecked(hash, id);
                            id
                        }
                    };
                    let binding = crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                        source_id,
                        target_source_id,
                        import.target.alias.clone(),
                    );
                    if !top_level_bindings[first_binding..].contains(&binding) {
                        top_level_bindings.push(binding);
                    }
                }
            }
        }

        let mut source_items = syntax.take_selected_items(&sources)?;
        syntax.materialize_deferred(&sources, &mut source_items, timings)?;
        let mut syntax_trees = Arc::unwrap_or_clone(syntax.trees);
        syntax_trees.source_id = entry_source_id;

        let mut request = Self::from_syntax_trees(syntax_trees);
        request.resolution.sources = Some(Arc::new(sources));
        request.resolution.top_level_bindings = top_level_bindings;
        Ok(request)
    }

    /// Builds a [`SideTablePipelineRequest`] from an already-parsed
    /// [`crate::StageSource`], materializing any deferred toolchain parses into
    /// a local syntax copy.
    pub fn from_stage_source(
        source: &crate::StageSource<'_>,
        entry_machine_name: Option<&str>,
        timings: &mut CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        side_table_request_from_stage_source(
            &source.parsed,
            &source.product,
            entry_machine_name,
            &mut CompileTimings::default(),
            Some(timings),
        )
    }

    /// Builds a declaration-only [`SideTablePipelineRequest`] from an
    /// already syntax-checked [`crate::StageSource`], skipping `{ ... }`
    /// machine and trait-default bodies for package handoff indexing.
    pub(crate) fn from_stage_source_declarations_only(
        source: &crate::StageSource<'_>,
        timings: &mut CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut syntax_copy = source.parsed.syntax.clone();
        let files = &source.parsed.files;
        let mut source_items = syntax_copy.take_selected_items(files)?;
        syntax_copy.materialize_deferred_declarations_only(files, &mut source_items, timings)?;
        let syntax = Arc::unwrap_or_clone(syntax_copy.trees);
        let mut request = Self::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::clone(files));
        request.resolution.top_level_bindings = source.parsed.imports.clone();
        Ok(request)
    }

    /// Creates a default additive pipeline request from frozen [`syntax_trees::SyntaxTrees`].
    pub fn from_syntax_trees(syntax: syntax_trees::SyntaxTrees) -> Self {
        Self {
            resolution: ResolutionRequest {
                syntax,
                sources: None,
                top_level_bindings: Vec::new(),
            },
            imported_interfaces: Vec::new(),
            specialization_requests: Vec::new(),
            compile_time_requests: Vec::new(),
            entry_specialization: None,
            entry_machine_name: None,
            entry_binding: None,
            optimization: PsiOptimizationSelections::default(),
            proof_policy: ProofWorkPolicy::default(),
        }
    }

    /// Attaches pure compile-time execution requests settled through
    /// `compile_time_invocations::side_table::settle_side_table_demands`
    /// between Stage 04 preparation and Stage 05 lowering.
    pub fn with_compile_time_requests(
        mut self,
        requests: Vec<crate::compile_time_invocations::side_table::SideTableExecutionRequest>,
    ) -> Self {
        self.compile_time_requests = requests;
        self
    }

    /// Attaches verified upstream Section 6 `.psi` interface summaries for O(interface size)
    /// Stage 02 resolution without lexing or parsing upstream bodies.
    pub fn with_imported_interfaces(
        mut self,
        interfaces: Vec<symbol_resolved_trees::side_table::ImportedInterfaceSummary>,
    ) -> Self {
        self.imported_interfaces = interfaces;
        self
    }

    /// Selects a named top-level monomorphic machine as the Stage 05 entry
    /// when `entry_specialization` is not explicitly specified.
    pub fn with_entry_machine_name(mut self, name: impl Into<Box<str>>) -> Self {
        self.entry_machine_name = Some(name.into());
        self
    }

    /// Creates an additive pipeline request with [`DEFAULT_BUNDLED_CORE_FILES`]
    /// preloaded as `SourceOrigin::Toolchain` units into `syntax` and `sources`.
    pub fn with_bundled_core(
        syntax: syntax_trees::SyntaxTrees,
        sources: crate::source_inputs::SourceMap,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::with_bundled_core_files(syntax, sources, DEFAULT_BUNDLED_CORE_FILES)
    }

    /// Creates an additive pipeline request with the specified bundled
    /// `omega::language::core` files preloaded into `syntax` and `sources`.
    pub fn with_bundled_core_files(
        mut syntax: syntax_trees::SyntaxTrees,
        mut sources: crate::source_inputs::SourceMap,
        files: &[BundledFile],
    ) -> Result<Self, Vec<Diagnostic>> {
        append_bundled_core_files(&mut syntax, &mut sources, files)?;
        let mut request = Self::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        Ok(request)
    }
    /// Parses `user_sources` alongside the specified bundled `omega::language::core`
    /// `files` directly in memory without any process-wide snapshot cache.
    pub fn from_sources_with_bundled_core(
        files: &[BundledFile],
        user_sources: &[(&str, &str)],
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut sources = crate::source_inputs::SourceMap::default();
        append_bundled_core_files(&mut syntax, &mut sources, files)?;
        let mut scratch = tokens::TokenScratch::default();
        for &(path, source_text) in user_sources {
            let source_id = sources
                .add_with_metadata(
                    PathBuf::from(path),
                    source_text.to_owned(),
                    PathBuf::new(),
                    None,
                    source_admission::SourceOrigin::User,
                )
                .source_id;
            let lexed =
                source_lexer::lex_unit_reusing(source_text, &mut scratch).map_err(|error| {
                    vec![Diagnostic::error(format!(
                        "user source `{path}` failed to lex: {error:?}"
                    ))]
                })?;
            source_parser::parse_with_shared_source(
                &mut syntax,
                source_id,
                source_files::SlabStr::from(source_text),
                &lexed,
            )
            .map_err(|error| {
                vec![Diagnostic::error(format!(
                    "user source `{path}` failed to parse: {error:?}"
                ))]
            })?;
        }
        let mut request = Self::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        Ok(request)
    }
}

/// Source-free lowered Terminal Psi compilation wrapper for Stage 06 checking.
///
/// Carrying `Source = ()` enforces that frozen `SyntaxTrees` and all Stage 02–04
/// additive side-tables are dropped at the Stage 05 translation cliff before Stage 06.
pub struct SideTableLoweredCompilation {
    program: TerminalCompilation,
}

impl SideTableLoweredCompilation {
    pub(crate) fn from_elaboration(elaboration: Elaboration) -> Self {
        Self::with_mathematics_and_forms(elaboration, MathematicalSignature::default(), Vec::new())
    }

    pub(crate) fn with_mathematics_and_forms(
        elaboration: Elaboration,
        mathematics: MathematicalSignature,
        forms: Vec<terminal_check_tables::compilation::GenericForms>,
    ) -> Self {
        Self::with_mathematics_and_forms_and_purpose(
            elaboration,
            mathematics,
            forms,
            RootPurpose::Execution,
        )
    }

    pub(crate) fn with_mathematics_and_forms_and_purpose(
        elaboration: Elaboration,
        mathematics: MathematicalSignature,
        forms: Vec<terminal_check_tables::compilation::GenericForms>,
        root_purpose: RootPurpose,
    ) -> Self {
        Self::with_mathematics_forms_arrivals_and_purpose(
            elaboration,
            mathematics,
            forms,
            Vec::new(),
            root_purpose,
        )
    }

    pub(crate) fn with_mathematics_forms_arrivals_and_purpose(
        elaboration: Elaboration,
        mathematics: MathematicalSignature,
        forms: Vec<terminal_check_tables::compilation::GenericForms>,
        arrivals: Vec<
            terminal_check_tables::Checked<
                terminal_check_tables::compilation::CallableArrivalWitness,
            >,
        >,
        root_purpose: RootPurpose,
    ) -> Self {
        artifacts::compile_timings::counters::record_lowered_machines(
            elaboration.module.machines.len(),
        );
        let prepared = PreparedCompilation {
            root_purpose,
            synchronization_providers: Vec::new(),
            closure: Ok(elaboration),
            further: Vec::new(),
            arrivals,
            forms,
            witnesses: Vec::new(),
            specializations: arena::IdTable::default(),
            selection_witnesses: Vec::new(),
            mathematics,
        };
        Self {
            program: TerminalCompilation::Prepared(prepared),
        }
    }
}

impl CompilationForPublication for SideTableLoweredCompilation {
    type Source = ();

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self.program, ())
    }
}

/// Verified Stage 06 publication result produced by the additive side-table frontend.
pub struct SideTableCheckedProgram {
    pub checked: CheckedPublication<SideTableLoweredCompilation>,
    pub advisories: AcceptedAdvisories,
    pub stats: FrontendStageStats,
}

/// Explicit fixed-layout and domain-access policy bindings settled during Stage 04
/// of the additive side-table pipeline without constructing legacy `TypedTrees`.
#[derive(Default)]
pub struct SideTablePolicyBindings {
    pub providers: Vec<typed_trees_to_prepared_typed_trees::ExplicitProviderBinding>,
    pub layout_target: Option<layout_plans::LayoutTargetFacts>,
    pub fixed_layout_policies: Vec<(u32, SpecId)>,
    pub domain_access_policies: Vec<(u32, SpecId, build_model::values::BuildTimeValue)>,
}

// Keep the evidence and generic declaration forms attached to the
// elaboration across the source-free checking boundary.
fn lower_syntax(
    request: SideTablePipelineRequest,
    policies: &SideTablePolicyBindings,
    stats: &mut FrontendStageStats,
) -> Result<SideTableLoweredCompilation, Vec<Diagnostic>> {
    stats.record_syntax(&request.resolution.syntax);
    let files = request.resolution.sources.clone();
    let resolved_program = syntax_trees_to_symbol_resolved_trees::resolve_side_table(
        request.resolution,
        syntax_trees_to_symbol_resolved_trees::ResolutionOptions {
            imported_interfaces: &request.imported_interfaces,
            deferred_test_groups: None,
            deferred_stdlib_sources: None,
        },
    );
    stats.record_resolved_side_table(&resolved_program.side_table);
    if !resolved_program.is_ok() {
        return Err(resolution_diagnostics(&resolved_program, files.as_deref()));
    }

    let typed_program =
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program);
    stats.record_typed_side_table(&typed_program.typed);
    if !typed_program.is_ok() {
        return Err(typed_program.typing_diagnostics());
    }
    let mut prepared = prepare_syntax_side_table_with_options(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
        typed_trees_to_prepared_typed_trees::PreparationOptions {
            specialization_requests: &request.specialization_requests,
            explicit_provider_bindings: &policies.providers,
            ..Default::default()
        },
    );
    crate::driver::prepare_typed_source::settle_stage04_side_table_constants(
        &typed_program,
        &mut prepared,
        &request.compile_time_requests,
    )?;
    if !policies.fixed_layout_policies.is_empty() {
        let target = policies.layout_target.as_ref().ok_or_else(|| {
            vec![Diagnostic::error(
                "fixed-layout policy settlement requires explicit LayoutTargetFacts",
            )]
        })?;
        crate::compile_time_invocations::prepare_fixed_layouts_from_side_tables(
            &typed_program.ast,
            &typed_program.dense_index,
            &typed_program.resolved,
            &typed_program.typed,
            &mut prepared,
            target,
            &policies.fixed_layout_policies,
        )?;
    }
    if !policies.domain_access_policies.is_empty() {
        crate::compile_time_invocations::prepare_domain_access_plans_from_side_tables(
            &typed_program.ast,
            &typed_program.dense_index,
            &typed_program.resolved,
            &typed_program.typed,
            &mut prepared,
            &policies.domain_access_policies,
        )?;
    }

    stats.record_prepared_side_table(&prepared);

    let entry_specialization = match request.entry_specialization {
        Some(spec_id) => Some(spec_id),
        None if request.entry_binding.is_some() => {
            let files = files.as_deref().ok_or_else(|| {
                vec![Diagnostic::error("entry binding requires selected sources")]
            })?;
            let bindings = crate::compile_product::collect_root_bindings_from_side_tables(
                &typed_program.ast,
                &typed_program.dense_index,
                &typed_program.resolved,
                crate::compile_product::ProductNames {
                    sources: files,
                    resolved: &typed_program.resolved,
                },
                request.entry_binding.as_slice(),
            )?;
            let [binding] = bindings.as_slice() else {
                return Err(vec![Diagnostic::error(
                    "entry slot requires one implementation",
                )]);
            };
            Some(entry_specialization_for_symbol(
                &prepared,
                binding.implementation_symbol,
            )?)
        }
        None => match request.entry_machine_name.as_deref() {
            Some(entry_name) => {
                let matched = find_entry_specialization_by_name(
                    &typed_program.ast,
                    &typed_program.dense_index,
                    &prepared,
                    entry_name,
                );
                if matched.is_none() {
                    return Err(vec![Diagnostic::error(format!(
                        "side-table pipeline could not find entry machine `{entry_name}`"
                    ))]);
                }
                matched
            }
            None => None,
        },
    };

    // Stage 05a: lower bodies and pre-extract post-storage metadata, compute
    // declaration forms, then drop frozen syntax and Stages 02–04 side-tables
    // before Stage 05b storage elaboration runs.
    let (bodies, providers) = if let Some(files) = files.as_deref() {
        let mut providers = Vec::new();
        let mut symbols = Vec::new();
        super::compile_product::collect_user_providers(
            &typed_program,
            files,
            false,
            None,
            &mut symbols,
            &mut providers,
        )?;
        // Standalone providers must not turn an executable into a declaration product.
        let entry = entry_specialization.or_else(|| {
            ["main", "entry", "entry_start"]
                .into_iter()
                .find_map(|name| {
                    find_entry_specialization_by_name(
                        &typed_program.ast,
                        &typed_program.dense_index,
                        &prepared,
                        name,
                    )
                })
        });
        if !providers.is_empty() && entry.is_none() {
            return Err(vec![Diagnostic::error(
                "standalone providers require a program entry",
            )]);
        }
        let bodies =
            prepared_typed_trees_to_lowered_program::side_table_lowering::lower_side_table_bodies(
                SideTableLoweringInput {
                    syntax: &typed_program.ast,
                    dense_index: &typed_program.dense_index,
                    resolved: &typed_program.resolved,
                    typed: &typed_program.typed,
                    prepared: &prepared,
                    entry_specialization: if providers.is_empty() {
                        entry_specialization
                    } else {
                        entry
                    },
                },
                SideTableLoweringRequest {
                    sources: Some(files),
                    entry_scope: SideTableEntryScope::ProductOrPrimaryFile,
                    provider_conformance_symbols: &symbols,
                    prepared_provider_selections: &providers,
                    collect_mathematics: true,
                    ..Default::default()
                },
            )
            .map_err(lowering_diagnostics)?;
        (bodies, providers)
    } else {
        let bodies =
            prepared_typed_trees_to_lowered_program::side_table_lowering::lower_side_table_bodies(
                SideTableLoweringInput {
                    syntax: &typed_program.ast,
                    dense_index: &typed_program.dense_index,
                    resolved: &typed_program.resolved,
                    typed: &typed_program.typed,
                    prepared: &prepared,
                    entry_specialization,
                },
                SideTableLoweringRequest {
                    entry_scope: SideTableEntryScope::PrimaryFile,
                    collect_mathematics: true,
                    ..Default::default()
                },
            )
            .map_err(lowering_diagnostics)?;
        (bodies, Vec::new())
    };
    let declaration_forms =
        prepared_typed_trees_to_lowered_program::lower_side_table_declaration_forms(
            SideTableLoweringInput {
                syntax: &typed_program.ast,
                dense_index: &typed_program.dense_index,
                resolved: &typed_program.resolved,
                typed: &typed_program.typed,
                prepared: &prepared,
                entry_specialization,
            },
            prepared_typed_trees_to_lowered_program::SideTableTarget::default(),
        )
        .map_err(lowering_diagnostics);
    drop(prepared);
    drop(typed_program);

    let lowered = prepared_typed_trees_to_lowered_program::side_table_lowering::finish_lowered_side_table_compilation(
        bodies,
        prepared_typed_trees_to_lowered_program::side_table_lowering::SideTableFinishRequest {
            sources: files.as_deref(),
            prepared_provider_selections: &providers,
            prelude_reuse: Default::default(),
        },
    )
    .map_err(lowering_diagnostics)?;
    let mut elaboration = lowered.elaboration;
    if let Some(files) = files.as_deref() {
        // Resolve callable owners before dropping the standalone source map.
        prepared_typed_trees_to_lowered_program::side_table_lowering::populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((&lowered.extra_roots, files)),
        );
    }
    let mathematics = lowered.mathematics;
    let declaration_forms = declaration_forms?;

    stats.record_lowered_elaboration(&elaboration);
    Ok(SideTableLoweredCompilation::with_mathematics_and_forms(
        elaboration,
        mathematics,
        declaration_forms,
    ))
}

/// Runs the complete additive side-table pipeline (`Stages 02 -> 06`), dropping all frontend
/// tables at the Stage 05 translation cliff before Stage 06 checking (`judge_publication`).
pub fn check_syntax_via_side_tables(
    request: SideTablePipelineRequest,
) -> Result<SideTableCheckedProgram, Vec<Diagnostic>> {
    check_syntax_via_side_tables_with_policies(request, &SideTablePolicyBindings::default())
}

/// Runs the complete additive side-table pipeline (`Stages 02 -> 06`), settling any explicit
/// fixed-layout and domain-access policy bindings during Stage 04 and dropping all frontend
/// tables at the Stage 05 translation cliff before Stage 06 checking (`judge_publication`).
pub fn check_syntax_via_side_tables_with_policies(
    request: SideTablePipelineRequest,
    policies: &SideTablePolicyBindings,
) -> Result<SideTableCheckedProgram, Vec<Diagnostic>> {
    let started = Instant::now();
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let mut stats = FrontendStageStats::default();

    let compilation = lower_syntax(request, policies, &mut stats)?;
    let (checked, advisories) = judge_publication(
        compilation,
        lowered_program_to_checked_program::PublicationJudgmentRequest {
            selections: optimization,
            policy: proof_policy,
            ..Default::default()
        },
    )?;

    stats.record_baseline(started.elapsed());
    Ok(SideTableCheckedProgram {
        checked,
        advisories,
        stats,
    })
}

/// Runs the complete additive side-table pipeline (`Stages 02 -> 07`), dropping all frontend
/// tables at the Stage 05 translation cliff before Stage 06 checking and publishing directly
/// through Stage 07's source-free [`publish_checked_program`] into a portable [`ProducedTerminalProgram`].
pub fn publish_syntax_via_side_tables(
    request: SideTablePipelineRequest,
) -> Result<ProducedTerminalProgram, Vec<Diagnostic>> {
    let checked = check_syntax_via_side_tables(request)?;
    publish_checked_program(
        checked.checked.program(),
        terminal_codec::TerminalPublication::Portable,
        &mut CompileTimings::default(),
    )
}

pub(crate) fn entry_specialization_for_symbol(
    prepared: &prepared_source::side_table::PreparedSideTable,
    symbol: symbol_resolved_trees::side_table::SymbolId,
) -> Result<SpecId, Vec<Diagnostic>> {
    let mut entries = prepared.specs.iter().enumerate().filter(|(_, spec)| {
        !spec.is_nested && spec.declaration_symbol_id == symbol.raw() && spec.type_args.is_empty()
    });
    match (entries.next(), entries.next()) {
        (Some((index, _)), None) => Ok(SpecId::from_zero_based(index)),
        _ => Err(vec![Diagnostic::error(
            "bound entry has no unique monomorphic specialization",
        )]),
    }
}

fn find_entry_specialization_by_name(
    syntax: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    prepared: &prepared_source::side_table::PreparedSideTable,
    entry_name: &str,
) -> Option<SpecId> {
    let target_decl_index = syntax.roots.items.iter().copied().find_map(|handle| {
        let machine = syntax.root_item(handle).as_machine()?;
        if machine.name.as_str(syntax) == entry_name {
            dense_index.items.slot_index(handle)
        } else {
            None
        }
    })?;
    prepared.specs.iter().enumerate().find_map(|(index, spec)| {
        if spec.declaration_index == target_decl_index && spec.type_args.length == 0 {
            Some(SpecId::from_zero_based(index))
        } else {
            None
        }
    })
}

fn selected_root_binding<'product>(
    product: &'product crate::compile_product::ProductSourceInputs<'_>,
) -> Option<&'product crate::declaration_selection::ProductEntryBinding> {
    let bindings = product.root_binding_requests;
    let Some(preferred) = product.realization_targets.first() else {
        return match bindings {
            [binding] => Some(binding),
            _ => None,
        };
    };
    let profile = product
        .targets
        .iter()
        .find(|target| target.name == *preferred)?;
    bindings
        .iter()
        .find(|binding| profile.entry_slot_for_binding(&binding.slot).is_some())
}

/// Builds a [`SideTablePipelineRequest`] from already-parsed [`crate::ParsedStageSources`]
/// and [`crate::compile_product::ProductSourceInputs`], materializing any deferred
/// toolchain parses into a local syntax copy so the caller retains its original
/// `StageSource` intact if needed.
pub(crate) fn side_table_request_from_stage_source(
    parsed: &crate::ParsedStageSources,
    product: &crate::compile_product::ProductSourceInputs<'_>,
    entry_machine_name: Option<&str>,
    timings: &mut CompileTimings,
    // Dependency handoff records deferred parsing in its own scope, without
    // contributing any of the Product assembly rows.
    deferred_timings: Option<&mut CompileTimings>,
) -> Result<SideTablePipelineRequest, Vec<Diagnostic>> {
    use artifacts::compile_timings::StageMeta;
    let syntax_copy = timings.record_scope(
        StageMeta::new("Product/share syntax", "ParsedStageSources", "ParsedFiles"),
        |_| parsed.syntax.clone(),
    );
    side_table_request_from_owned_syntax(
        syntax_copy,
        &parsed.files,
        &parsed.imports,
        product,
        entry_machine_name,
        timings,
        deferred_timings,
    )
}

/// Consumes an owned [`crate::SourceSyntax`] directly into [`SideTablePipelineRequest`]
/// without retaining a second `Arc<SyntaxTrees>` clone across Stages 02–07.
pub(crate) fn side_table_request_from_owned_syntax(
    mut syntax_copy: crate::SourceSyntax,
    files: &std::sync::Arc<crate::source_inputs::SourceMap>,
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
    product: &crate::compile_product::ProductSourceInputs<'_>,
    entry_machine_name: Option<&str>,
    timings: &mut CompileTimings,
    deferred_timings: Option<&mut CompileTimings>,
) -> Result<SideTablePipelineRequest, Vec<Diagnostic>> {
    use artifacts::compile_timings::{BoundaryCounts, StageMeta};
    let mut source_items = timings.record_result_counted(
        StageMeta::new("Product/select files", "ParsedFiles", "SourceItems"),
        || syntax_copy.take_selected_items(files),
        |result| match result {
            Ok(items) => BoundaryCounts::output(items.len() as u64, "files"),
            Err(_) => BoundaryCounts::none(),
        },
    )?;
    timings.record_scope(
        StageMeta::new("Product/materialize", "SourceItems", "SyntaxTrees"),
        |timings| {
            syntax_copy.materialize_deferred(
                files,
                &mut source_items,
                deferred_timings.unwrap_or(timings),
            )
        },
    )?;
    let syntax = timings.record_scope(
        StageMeta::new("Product/own syntax", "SharedSyntaxTrees", "SyntaxTrees"),
        |_| Arc::unwrap_or_clone(syntax_copy.trees),
    );
    if let Some(name) = entry_machine_name {
        let mut matches = syntax.root_item_handles().iter().filter(|&&handle| {
            let Some(machine) = syntax.root_item(handle).as_machine() else {
                return false;
            };
            let source = machine.name.source_span().source_id;
            machine.name.as_str(&syntax) == name
                && files.source_is_selected(source)
                && files.get(source).is_some_and(|file| {
                    file.origin == source_admission::SourceOrigin::User
                        && file.dependency_scope == source_provenance::DependencyScope::Product
                        && file.package_identity == product.subject
                })
        });
        let reason = match (matches.next(), matches.next()) {
            (None, _) => Some("no declaration has that source name"),
            (Some(_), Some(_)) => Some("the source name is ambiguous"),
            (Some(_), None) => None,
        };
        if let Some(reason) = reason {
            return Err(vec![Diagnostic::error(format!(
                "cannot inspect machine `{name}`: {reason}"
            ))]);
        }
    }
    let top_level_bindings = timings.record_scope(
        StageMeta::new("Product/imports", "ParsedStageSources", "TopLevelBindings"),
        |_| imports.to_vec(),
    );
    let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
    request.resolution.sources = Some(Arc::clone(files));
    request.resolution.top_level_bindings = top_level_bindings;
    request.optimization = product.optimizations.clone();
    request.proof_policy =
        ProofWorkPolicy::with_index_expansion_terms(product.proof_index_expansion_terms)
            .with_automatic_discharge(product.automatic_discharge);
    request.entry_machine_name = entry_machine_name.map(Box::<str>::from);
    if entry_machine_name.is_none() {
        request.entry_binding = selected_root_binding(product).cloned();
    }
    Ok(request)
}

#[cfg(test)]
mod policy_settlement_tests {
    use super::{
        SideTablePipelineRequest, SideTablePolicyBindings, check_syntax_via_side_tables,
        check_syntax_via_side_tables_with_policies,
    };

    #[test]
    fn side_table_pipeline_settles_const_helper_calls_and_checks_exact_addition() {
        let positive_request = SideTablePipelineRequest::from_sources_with_bundled_core(
            &[],
            &[(
                "main.omg",
                "machine compute_limit() -> i64 { 21 +% 21 }\n\
                 const LIMIT: i64 = compute_limit();\n\
                 machine main() -> i64 { LIMIT }",
            )],
        )
        .expect("positive source parses");
        let checked = check_syntax_via_side_tables(positive_request)
            .expect("const helper call should settle automatically and pass Stage 06");
        assert!(
            checked.stats.prepared.constant_count >= 1,
            "auto-settled const helper call must populate PreparedSideTable constants"
        );

        let negative_request = SideTablePipelineRequest::from_sources_with_bundled_core(
            &[],
            &[(
                "main.omg",
                "machine compute(value: i64) -> i64 { value +% 1 }\n\
                 const UNSETTLED: i64 = compute(1) + compute(2);\n\
                 machine main() -> i64 { UNSETTLED }",
            )],
        )
        .expect("negative source parses");
        let diagnostics = match check_syntax_via_side_tables(negative_request) {
            Ok(_) => panic!("unsettled const must fail closed in side-table pipeline"),
            Err(diagnostics) => diagnostics,
        };
        assert!(
            diagnostics.iter().any(|diagnostic| matches!(
                diagnostic.refusal_kind,
                Some(diagnostics::RefusalKind::Checking(
                    diagnostics::CheckingRefusalKind::UnprovedOperationSafety
                ))
            )),
            "expected exact addition to require an overflow proof, got: {diagnostics:?}"
        );
    }

    #[test]
    fn side_table_pipeline_with_policies_fails_closed_on_missing_target_or_declarations() {
        let make_request = || {
            SideTablePipelineRequest::from_sources_with_bundled_core(
                &[],
                &[("main.omg", "machine main() -> u64 { 1 }")],
            )
            .expect("inline source parses")
        };

        // Positive: empty policy bindings pass cleanly through Stage 06.
        check_syntax_via_side_tables_with_policies(
            make_request(),
            &SideTablePolicyBindings::default(),
        )
        .expect("empty policy bindings should pass");

        // Negative twin 1: fixed-layout policy bindings without LayoutTargetFacts fail closed.
        let missing_target = SideTablePolicyBindings {
            providers: Vec::new(),
            layout_target: None,
            fixed_layout_policies: vec![(
                u32::MAX,
                prepared_source::side_table::SpecId::from_zero_based(0),
            )],
            domain_access_policies: Vec::new(),
        };
        let err_missing_target =
            match check_syntax_via_side_tables_with_policies(make_request(), &missing_target) {
                Ok(_) => panic!("fixed-layout policies without LayoutTargetFacts must fail closed"),
                Err(diagnostics) => diagnostics,
            };
        assert!(
            err_missing_target
                .iter()
                .any(|diagnostic| diagnostic.message.contains("LayoutTargetFacts")),
            "expected LayoutTargetFacts diagnostic, got: {err_missing_target:?}"
        );

        // Negative twin 2: fixed-layout policy binding for missing data declaration fails closed.
        let missing_data = SideTablePolicyBindings {
            providers: Vec::new(),
            layout_target: Some(layout_plans::LayoutTargetFacts {
                profile: "x86_64-unknown-linux".into(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
            }),
            fixed_layout_policies: vec![(
                u32::MAX,
                prepared_source::side_table::SpecId::from_zero_based(0),
            )],
            domain_access_policies: Vec::new(),
        };
        assert!(
            check_syntax_via_side_tables_with_policies(make_request(), &missing_data).is_err(),
            "missing data declaration must fail closed"
        );

        // Negative twin 3: domain-access policy binding for missing domain fails closed.
        let missing_domain = SideTablePolicyBindings {
            providers: Vec::new(),
            layout_target: None,
            fixed_layout_policies: Vec::new(),
            domain_access_policies: vec![(
                u32::MAX,
                prepared_source::side_table::SpecId::from_zero_based(0),
                build_model::values::BuildTimeValue::Unit,
            )],
        };
        assert!(
            check_syntax_via_side_tables_with_policies(make_request(), &missing_domain).is_err(),
            "missing domain declaration must fail closed"
        );
    }

    #[test]
    fn record_identity_and_supertrait_conformance_twins() {
        let make_source = |last_expr: &str| {
            format!(
                r#"
use {{omega}}/language/core/proof/foundation.omg as proof;
data Pair [copy] {{ first: u8; last: u8; }}
trait Base {{
    machine decode(bytes: @[u8]) -> Pair
    requires bytes.length >= 2u64
    ensures result.first == bytes[0u64] && result.last == bytes[1u64];
}}
trait Extended : Base {{
    machine round_trip(bytes: @[u8], expected: Pair) -> Pair
    requires bytes.length >= 2u64 && bytes[0u64] == expected.first && bytes[1u64] == expected.last
    ensures |proof|::Identity::<Pair>(result, expected);
}}
Reader satisfies Extended {{
    machine decode(bytes: @[u8]) -> Pair
    requires bytes.length >= 2u64
    ensures result.first == bytes[0u64] && result.last == bytes[1u64]
    {{
        Pair {{ first: bytes[0u64], last: {last_expr} }}
    }}
    machine round_trip(bytes: @[u8], expected: Pair) -> Pair
    requires bytes.length >= 2u64 && bytes[0u64] == expected.first && bytes[1u64] == expected.last
    ensures |proof|::Identity::<Pair>(result, expected)
    {{
        Reader::decode(bytes)
    }}
}}
machine run<const Selected: Base>(bytes: @[u8]) -> Pair
requires bytes.length >= 2u64
ensures result.first == bytes[0u64] && result.last == bytes[1u64]
{{
    Selected::decode(bytes)
}}
machine main() -> u8 {{
    let storage: [u8; 2] = [17u8, 42u8];
    let first_pair: Pair = run::<Reader>(@storage[..]);
    let second_pair: Pair = Reader::round_trip(@storage[..], first_pair);
    second_pair.last
}}
"#
            )
        };

        let positive_source = make_source("bytes[1u64]");
        let positive_request = SideTablePipelineRequest::from_sources_with_bundled_core(
            &[language_core::bundled_files::BundledFile::CoreFoundation],
            &[("main.omg", &positive_source)],
        )
        .expect("positive source parses");
        check_syntax_via_side_tables(positive_request)
            .expect("record Identity, supertrait conformance, and ViewExtent should pass Stage 06");

        let negative_source = make_source("bytes[0u64]");
        let negative_request = SideTablePipelineRequest::from_sources_with_bundled_core(
            &[language_core::bundled_files::BundledFile::CoreFoundation],
            &[("main.omg", &negative_source)],
        )
        .expect("negative source parses");
        let diagnostics = match check_syntax_via_side_tables(negative_request) {
            Ok(_) => panic!("broken Reader::decode ensures must fail Stage 06"),
            Err(diagnostics) => diagnostics,
        };
        assert!(
            diagnostics.iter().any(|diagnostic| {
                diagnostic.message.contains("Reader")
                    && diagnostic.message.contains("ensures")
                    && diagnostic.message.contains("last")
            }),
            "expected Reader ensures diagnostic mentioning `last`, got: {diagnostics:?}"
        );
    }
}
