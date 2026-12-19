// Mechanism (Notes Last Updated: 2026-12-17)
//
// We drive the additive zero-copy frontend pipeline (`Stages 02 -> 07`) over
// frozen `SyntaxTrees`:
//   - Stage 02 (`resolve_to_side_table_with_imported_interfaces`): resolves
//     symbols into `ResolvedSideTable` and optionally injects pre-verified
//     Section 6 upstream interface summaries without lexing upstream bodies.
//   - Stage 03 (`type_resolved_syntax_program`): populates `TypedSideTable`.
//   - Stage 04 (`prepare_syntax_side_table_with_options`): builds
//     `PreparedSideTable`, settles compile-time constants via
//     `settle_stage04_side_table_constants`, and evaluates any fixed-layout or
//     domain-access policies.
//   - Stage 05 (`lower_with_mathematics_and_sources`): lowers into canonical
//     Terminal Psi (`Elaboration`, `MathematicalSignature`, `GenericForms`),
//     records optional `DeclarationUsageAdvisories`, and drops all frontend
//     AST/side-table allocations at `:TranslationCliff` before Stage 06 runs.
//   - Stage 06 (`judge_publication`): checks `SideTableLoweredCompilation`
//     (whose `Source = ()` enforces that no frontend state survives lowering).
//   - Stage 07 (`publish_checked_program` / `emit_modular_psi_from_checked_program`):
//     seals portable `PSITERM\0` or modular `PSIMOD\0\0` + 64-byte-aligned
//     `PSIALN\0\0` Section 6 summaries.

// Scope Boundary
//
// This module owns target-neutral side-table lowering, checking, and
// standalone/modular Psi publication. Full Build-policy product orchestration
// lives in `compile_product/`, bundled-core snapshot caching lives in
// `side_table_core_store.rs`, and native lowering lives in `psi-to-code/`.

// Provenance
//
// Manifest-driven multi-file loading lives in `side_table_pipeline/manifest.rs`
// and end-to-end integration tests live in `side_table_pipeline/tests.rs`.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use artifacts::compile_timings::CompileTimings;
use checked_program_to_psi::{
    ProducedTerminalProgram, emit_modular_psi_from_checked_program, publish_checked_program,
};
use diagnostics::Diagnostic;
use language_core::bundled_files::BundledFile;
use lowered_program_to_checked_program::{
    AcceptedAdvisories, CheckedPublication, ProofWorkPolicy, judge_publication,
};
use optimization::PsiOptimizationSelections;
use prepared_source::side_table::SpecId;
use prepared_typed_trees_to_lowered_program::{
    SideTableLoweringInput, side_table_lowering::lower_with_mathematics_and_sources,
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
use crate::driver::side_table_core_store::{bundled_core_snapshot, default_bundled_core_snapshot};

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
/// Only compiler failures need the lowering reason and internal site.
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
        _ => Diagnostic::error(format!(
            "side-table lowering refused ({:?} at {:?}: {})",
            refusal.reason, refusal.site, refusal.detail
        )),
    };
    diagnostic.source_span = refusal.source_span;
    vec![diagnostic]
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
    pub entry_machine_name: Option<String>,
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
    if sources
        .files()
        .any(|file| file.origin == source_admission::SourceOrigin::Toolchain && file.path == path)
    {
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
    source_parser::parse_with_origin(
        syntax,
        source_id,
        Arc::from(source_text),
        Some(true),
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
#[derive(Debug, Clone, Default)]
pub struct SideTableImportRoots {
    /// Path to the bundled `source/library/` root (serving `{omega}/language/<pkg>/...`
    /// and `{<pkg>}/...` such as `{system}/console/console.omg`).
    pub library_root: PathBuf,
    /// Additional named local package roots (`(package_name, directory_path)`),
    /// such as sibling packages referenced via `Source::Path { location: "..." }`
    /// in a sample's `build.omg`.
    pub named_packages: Vec<(String, PathBuf)>,
}

mod manifest;

impl SideTableImportRoots {
    pub fn with_library_root(library_root: impl Into<PathBuf>) -> Self {
        Self {
            library_root: library_root.into(),
            named_packages: Vec::new(),
        }
    }

    fn resolve_import_path(
        &self,
        importer_path: &Path,
        importer_pkg_root: &Path,
        target: &crate::SourceImportTarget,
    ) -> Option<(PathBuf, source_admission::SourceOrigin, PathBuf)> {
        let relative = Path::new(&target.path);
        let rel = relative.components().as_path();
        match target.root.as_deref() {
            None => {
                let importer_dir = importer_path.parent()?;
                let candidates = [importer_pkg_root.join(rel), importer_dir.join(rel)];
                let found = candidates
                    .into_iter()
                    .find(|candidate| candidate.is_file())?;
                let canonical = std::fs::canonicalize(&found).unwrap_or(found);
                let origin = if self.is_under_library(&canonical) {
                    source_admission::SourceOrigin::Toolchain
                } else {
                    source_admission::SourceOrigin::User
                };
                Some((canonical, origin, importer_pkg_root.to_path_buf()))
            }
            Some("omega") => {
                let mut components = rel.components();
                let first = components.next()?;
                let package = if first.as_os_str() == "language" {
                    components.next()?
                } else {
                    first
                };
                let pkg_root = self.library_root.join(package);
                let candidate = pkg_root.join(components.as_path());
                if candidate.is_file() {
                    let canonical = std::fs::canonicalize(&candidate).unwrap_or(candidate);
                    Some((
                        canonical,
                        source_admission::SourceOrigin::Toolchain,
                        pkg_root,
                    ))
                } else {
                    None
                }
            }
            Some(pkg_name) => {
                let mut named = self
                    .named_packages
                    .iter()
                    .filter(|(name, _)| name == pkg_name);
                if let Some((_, pkg_dir)) = named.next() {
                    if named.next().is_some() {
                        return None;
                    }
                    for candidate in [
                        pkg_dir.join(rel),
                        pkg_dir.parent().map(|p| p.join(rel)).unwrap_or_default(),
                    ] {
                        if candidate.is_file() {
                            let canonical = std::fs::canonicalize(&candidate).unwrap_or(candidate);
                            return Some((
                                canonical,
                                source_admission::SourceOrigin::User,
                                pkg_dir.clone(),
                            ));
                        }
                    }
                }
                let lib_pkg_dir = self.library_root.join(pkg_name);
                let candidate = lib_pkg_dir.join(rel);
                if candidate.is_file() {
                    let canonical = std::fs::canonicalize(&candidate).unwrap_or(candidate);
                    return Some((
                        canonical,
                        source_admission::SourceOrigin::Toolchain,
                        lib_pkg_dir,
                    ));
                }
                None
            }
        }
    }

    fn is_under_library(&self, path: &Path) -> bool {
        if self.library_root.as_os_str().is_empty() {
            return false;
        }
        let canonical_lib =
            std::fs::canonicalize(&self.library_root).unwrap_or_else(|_| self.library_root.clone());
        path.starts_with(&canonical_lib) || path.starts_with(&self.library_root)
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
        let mut loaded_paths: Vec<(PathBuf, source_text::SourceId)> = Vec::new();
        let mut queue: Vec<(
            PathBuf,
            PathBuf,
            source_text::SourceId,
            source_admission::SourceOrigin,
        )> = Vec::new();

        let entry_text = std::fs::read_to_string(&canonical_entry).map_err(|error| {
            vec![Diagnostic::error(format!(
                "failed to read entry source `{}`: {error}",
                canonical_entry.display()
            ))]
        })?;
        let entry_source_id = sources
            .add_checked_instance(
                canonical_entry.clone(),
                entry_text.as_str(),
                entry_dir.clone(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        loaded_paths.push((canonical_entry.clone(), entry_source_id));
        queue.push((
            canonical_entry,
            entry_dir,
            entry_source_id,
            source_admission::SourceOrigin::User,
        ));

        let mut syntax = crate::SourceSyntax::new(entry_source_id);
        let mut top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding> =
            Vec::new();

        let mut queue_cursor = 0usize;
        while queue_cursor < queue.len() {
            let (file_path, file_pkg_root, source_id, origin) = queue[queue_cursor].clone();
            queue_cursor += 1;
            let source_text = Arc::clone(
                &sources
                    .get(source_id)
                    .expect("queued SourceId exists in SourceMap")
                    .source,
            );
            let loaded: source_files::LoadedSources = std::iter::once(source_files::LoadedSource {
                source_id,
                path: file_path.clone(),
                source: source_text,
                origin: Some(origin),
                scope: source_provenance::DependencyScope::Product,
            })
            .collect();
            let batch =
                crate::SourceInput(loaded).append_with_toolchain_store(&mut syntax, timings)?;
            let summaries = batch.sources.span_or_empty(batch.batch);
            for summary in summaries {
                for import in &summary.imports {
                    let Some((resolved_path, target_origin, pkg_root)) =
                        roots.resolve_import_path(&file_path, &file_pkg_root, &import.target)
                    else {
                        continue;
                    };
                    let target_source_id = if let Some((_, existing_id)) =
                        loaded_paths.iter().find(|(path, _)| *path == resolved_path)
                    {
                        *existing_id
                    } else {
                        let target_text =
                            std::fs::read_to_string(&resolved_path).map_err(|error| {
                                vec![Diagnostic::error(format!(
                                    "failed to read imported source `{}`: {error}",
                                    resolved_path.display()
                                ))]
                            })?;
                        let pkg_root = std::fs::canonicalize(&pkg_root).unwrap_or(pkg_root);
                        let new_id = sources
                            .add_checked_instance(
                                resolved_path.clone(),
                                target_text.as_str(),
                                pkg_root.clone(),
                                None,
                                target_origin,
                                source_admission::SourceResolutionStratum::Base,
                                source_provenance::DependencyScope::Product,
                            )
                            .source_id;
                        loaded_paths.push((resolved_path.clone(), new_id));
                        queue.push((resolved_path, pkg_root, new_id, target_origin));
                        new_id
                    };
                    let binding = crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                        source_id,
                        target_source_id,
                        import.target.alias.clone(),
                    );
                    if !top_level_bindings.contains(&binding) {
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

    /// Returns `true` when `source` is a standalone, policy-free compilation
    /// eligible to execute end-to-end through the zero-`TypedTrees` additive
    /// side-table pipeline.
    pub fn is_stage_source_eligible(source: &crate::StageSource<'_>) -> bool {
        is_standalone_side_table_eligible(&source.product)
    }

    /// Returns `true` when `source` (including multi-file and bundled-library
    /// `omega::*` / `system::*` compilations with target/root-binding metadata)
    /// is eligible to execute through `compile_stage_product` without legacy
    /// `TypedTrees`, falling back only when Build-executed policy/native/reach
    /// features require it.
    pub fn is_product_stage_source_eligible(source: &crate::StageSource<'_>) -> bool {
        is_product_side_table_eligible(&source.product)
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
            timings,
        )
    }

    /// Checks an eligible standalone [`crate::StageSource`] through Stages
    /// `02 -> 06` via the additive side-table pipeline (zero `SymbolResolvedTrees`,
    /// zero `TypedTrees`, zero `PreparedTypedTrees`), skipping Stage 07 encoding.
    pub fn check_stage_source(
        source: &crate::StageSource<'_>,
        entry_machine_name: Option<&str>,
        declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
        timings: &mut CompileTimings,
    ) -> Result<SideTableCheckedProgram, Vec<Diagnostic>> {
        check_standalone_stage_via_side_tables(
            &source.parsed,
            &source.product,
            entry_machine_name,
            declaration_usage,
            timings,
        )
    }

    /// Compiles and publishes an eligible standalone [`crate::StageSource`]
    /// through Stages `02 -> 07` into a modular `PSIMOD\0\0` container plus a
    /// 64-byte-aligned `PSIALN\0\0` Section 6 summary buffer.
    pub fn publish_stage_modular_psi(
        source: &crate::StageSource<'_>,
        entry_machine_name: Option<&str>,
        declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
        timings: &mut CompileTimings,
    ) -> Result<SideTableModularPsiPublication, Vec<Diagnostic>> {
        publish_standalone_modular_psi_via_side_tables(
            &source.parsed,
            &source.product,
            entry_machine_name,
            declaration_usage,
            timings,
        )
    }

    /// Compiles a settled [`crate::StageSource`] end-to-end through
    /// `prepare_product_from_side_tables` -> Stage 03/04 side-tables ->
    /// Stage 05/06/07 (`AcceptedTerminalSummary` + sealed portable `PublishedPsi`)
    /// without constructing legacy `TypedTrees`.
    pub fn compile_stage_product(
        source: &crate::StageSource<'_>,
        activation: Option<symbol_resolved_trees::side_table::SymbolId>,
        declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
        timings: &mut CompileTimings,
    ) -> Result<crate::compile_product::SideTableCompiledProduct, Vec<Diagnostic>> {
        let resolved_activation = activation.or_else(|| {
            source
                .product
                .policy
                .activation
                .is_some()
                .then_some(symbol_resolved_trees::side_table::SymbolId::ROOT)
        });
        crate::compile_product::compile_product_via_side_tables(
            source,
            resolved_activation,
            declaration_usage,
            timings,
        )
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

    /// Lexes and parses only `downstream_sources`, attaching pre-verified cached upstream
    /// Section 6 interfaces (`PSISUM\0\0` + `PSIALN\0\0`) so upstream bodies are never
    /// lexed, parsed, or re-checked.
    pub fn from_downstream_with_retained_upstream_interfaces(
        downstream_sources: &[(&str, &str)],
        upstream_interfaces: &[std::sync::Arc<crate::RetainedUpstreamInterface>],
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut scratch = tokens::TokenScratch::default();
        for &(path, source_text) in downstream_sources {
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
                        "downstream source `{path}` failed to lex: {error:?}"
                    ))]
                })?;
            source_parser::parse_with_origin(
                &mut syntax,
                source_id,
                Arc::from(source_text),
                None,
                &lexed,
            )
            .map_err(|error| {
                vec![Diagnostic::error(format!(
                    "downstream source `{path}` failed to parse: {error:?}"
                ))]
            })?;
        }
        let mut request = Self::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        request.imported_interfaces = upstream_interfaces
            .iter()
            .map(|cached| cached.stage02_imported_interface().clone())
            .collect();
        Ok(request)
    }

    /// Selects a named top-level monomorphic machine as the Stage 05 entry
    /// when `entry_specialization` is not explicitly specified.
    pub fn with_entry_machine_name(mut self, name: impl Into<String>) -> Self {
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
    /// Creates an additive pipeline request by overlaying `user_sources` onto the
    /// process-cached [`crate::driver::side_table_core_store::SideTableCoreSnapshot`]
    /// (`OnceLock` / `Arc`-shared bundled core) without re-lexing or re-parsing core.
    pub fn from_cached_bundled_core(
        user_sources: &[(&str, &str)],
    ) -> Result<Self, Vec<Diagnostic>> {
        default_bundled_core_snapshot()?.overlay_user_request(user_sources)
    }

    /// Creates an additive pipeline request by overlaying `user_sources` onto the
    /// process-cached [`crate::driver::side_table_core_store::SideTableCoreSnapshot`]
    /// for the specified bundled `files` without re-lexing or re-parsing core.
    pub fn from_cached_bundled_core_files(
        files: &[BundledFile],
        user_sources: &[(&str, &str)],
    ) -> Result<Self, Vec<Diagnostic>> {
        bundled_core_snapshot(files)?.overlay_user_request(user_sources)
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

/// Runs Stages `02 -> 03 -> 04 -> 05` over frozen [`syntax_trees::SyntaxTrees`] and additive
/// side-tables, explicitly dropping `SyntaxTrees` and all side-tables at the Stage 05
/// translation cliff before returning canonical Terminal Psi ([`Elaboration`]).
pub fn lower_syntax_to_psi_via_side_tables(
    request: SideTablePipelineRequest,
    stats: Option<&mut FrontendStageStats>,
) -> Result<Elaboration, Vec<Diagnostic>> {
    lower_syntax_to_psi_via_side_tables_with_policies(
        request,
        &SideTablePolicyBindings::default(),
        stats,
    )
}

/// Lower a bare Psi module with fixed-layout and domain-access policy bindings.
/// Checking and publication keep the compilation's mathematical signature.
pub fn lower_syntax_to_psi_via_side_tables_with_policies(
    request: SideTablePipelineRequest,
    policies: &SideTablePolicyBindings,
    stats: Option<&mut FrontendStageStats>,
) -> Result<Elaboration, Vec<Diagnostic>> {
    let (elaboration, mathematics, _) =
        lower_syntax_to_psi_via_side_tables_inner(request, stats, None, Some(policies), None)?;
    if !mathematics.is_empty() {
        return Err(vec![Diagnostic::error(
            "indexed evidence needs the compilation's mathematical signature".to_owned(),
        )]);
    }
    Ok(elaboration)
}

fn lower_syntax_to_psi_via_side_tables_inner(
    request: SideTablePipelineRequest,
    mut stats: Option<&mut FrontendStageStats>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    policies: Option<&SideTablePolicyBindings>,
    mut timings: Option<&mut CompileTimings>,
) -> Result<
    (
        Elaboration,
        MathematicalSignature,
        Vec<terminal_check_tables::compilation::GenericForms>,
    ),
    Vec<Diagnostic>,
> {
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_syntax(&request.resolution.syntax);
    }

    let sources_for_usage = request.resolution.sources.clone();
    let entry_name_for_usage = request.entry_machine_name.clone();

    let syntax_nodes = crate::driver::frontend_stats::SyntaxStageCounts::from_syntax_trees(
        &request.resolution.syntax,
    )
    .total_node_count;
    // Stage 02: SyntaxTrees -> ResolvedSyntaxProgram (zero-copy move).
    let resolved_program = if let Some(timings) = timings.as_deref_mut() {
        timings.record_scope_counted(
            artifacts::compile_timings::source::RESOLVE,
            |_| {
                syntax_trees_to_symbol_resolved_trees::resolve_to_side_table_with_imported_interfaces(
                    request.resolution,
                    &request.imported_interfaces,
                )
            },
            |resolved| {
                artifacts::compile_timings::BoundaryCounts::new(
                    syntax_nodes,
                    "syntax_nodes",
                    crate::driver::frontend_stats::ResolvedStageCounts::from_side_table(
                        &resolved.side_table,
                    )
                    .symbol_count,
                    "symbols",
                )
            },
        )
    } else {
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table_with_imported_interfaces(
            request.resolution,
            &request.imported_interfaces,
        )
    };
    let resolved_symbols = crate::driver::frontend_stats::ResolvedStageCounts::from_side_table(
        &resolved_program.side_table,
    )
    .symbol_count;
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_resolved_side_table(&resolved_program.side_table);
    }
    if !resolved_program.is_ok() {
        return Err(resolution_diagnostics(
            &resolved_program,
            sources_for_usage.as_deref(),
        ));
    }

    // Stage 03: ResolvedSyntaxProgram -> TypedSyntaxProgram (zero-copy move).
    let typed_program = if let Some(timings) = timings.as_deref_mut() {
        timings.record_scope_counted(
            artifacts::compile_timings::source::TYPE,
            |_| {
                symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program)
            },
            |typed| {
                artifacts::compile_timings::BoundaryCounts::new(
                    resolved_symbols,
                    "symbols",
                    crate::driver::frontend_stats::TypedStageCounts::from_side_table(&typed.typed)
                        .total_node_count,
                    "typed_nodes",
                )
            },
        )
    } else {
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program)
    };
    let typed_nodes =
        crate::driver::frontend_stats::TypedStageCounts::from_side_table(&typed_program.typed)
            .total_node_count;
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_typed_side_table(&typed_program.typed);
    }
    if !typed_program.is_ok() {
        return Err(typed_program.typing_diagnostics());
    }

    // Stage 04: (&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable) -> PreparedSideTable.
    let mut prepared = if let Some(timings) = timings.as_deref_mut() {
        timings.record_scope_counted(
            artifacts::compile_timings::source::PREPARE,
            |_| {
                prepare_syntax_side_table_with_options(
                    &typed_program.ast,
                    &typed_program.dense_index,
                    &typed_program.resolved,
                    &typed_program.typed,
                    typed_trees_to_prepared_typed_trees::PreparationOptions {
                        specialization_requests: &request.specialization_requests,
                        explicit_provider_bindings: policies
                            .map_or(&[], |bindings| &bindings.providers),
                    },
                )
            },
            |prepared| {
                artifacts::compile_timings::BoundaryCounts::new(
                    typed_nodes,
                    "typed_nodes",
                    crate::driver::frontend_stats::PreparedStageCounts::from_side_table(prepared)
                        .machine_count,
                    "prepared_bodies",
                )
            },
        )
    } else {
        prepare_syntax_side_table_with_options(
            &typed_program.ast,
            &typed_program.dense_index,
            &typed_program.resolved,
            &typed_program.typed,
            typed_trees_to_prepared_typed_trees::PreparationOptions {
                specialization_requests: &request.specialization_requests,
                explicit_provider_bindings: policies.map_or(&[], |bindings| &bindings.providers),
            },
        )
    };
    if let Err(diagnostics) =
        crate::driver::prepare_typed_source::settle_stage04_side_table_constants(
            &typed_program,
            &mut prepared,
            &request.compile_time_requests,
        )
    {
        if let Some(stage_stats) = stats.as_deref_mut() {
            stage_stats.record_prepared_side_table(&prepared);
        }
        return Err(diagnostics);
    }
    if let Some(policies) = policies {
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
    }
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_prepared_side_table(&prepared);
    }

    let entry_specialization = match request.entry_specialization {
        Some(spec_id) => Some(spec_id),
        None if request.entry_binding.is_some() => {
            let files = sources_for_usage.as_deref().ok_or_else(|| {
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

    // Stage 05: translation cliff -> canonical Terminal Psi (`Elaboration`).
    let input = SideTableLoweringInput {
        syntax: &typed_program.ast,
        dense_index: &typed_program.dense_index,
        resolved: &typed_program.resolved,
        typed: &typed_program.typed,
        prepared: &prepared,
        entry_specialization,
    };
    let (elaboration, mathematics) = if let Some(files) = sources_for_usage.as_deref() {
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
        let input = SideTableLoweringInput {
            entry_specialization: if providers.is_empty() {
                entry_specialization
            } else {
                entry
            },
            ..input
        };
        let prepared_bodies =
            crate::driver::frontend_stats::PreparedStageCounts::from_side_table(&prepared)
                .machine_count;
        if let Some(timings) = timings.as_deref_mut() {
            timings.record_result_counted(
                artifacts::compile_timings::source::LOWER,
                || {
                    let (elaboration, mathematics, ..) =
                        prepared_typed_trees_to_lowered_program::lower_from_side_tables_with_extra_roots_and_conformances(
                            input, files, &[], &symbols, &[], &providers, Default::default(),
                        ).map_err(lowering_diagnostics)?;
                    Ok((elaboration, mathematics))
                },
                |result: &Result<(Elaboration, MathematicalSignature), Vec<Diagnostic>>| match result {
                    Ok((elaboration, _)) => artifacts::compile_timings::BoundaryCounts::new(
                        prepared_bodies,
                        "prepared_bodies",
                        elaboration.lowered_instruction_count(),
                        "lowered_instructions",
                    ),
                    Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                        prepared_bodies,
                        "prepared_bodies",
                    ),
                },
            )?
        } else {
            let (elaboration, mathematics, ..) =
                prepared_typed_trees_to_lowered_program::lower_from_side_tables_with_extra_roots_and_conformances(
                    input, files, &[], &symbols, &[], &providers, Default::default(),
                ).map_err(lowering_diagnostics)?;
            (elaboration, mathematics)
        }
    } else {
        let prepared_bodies =
            crate::driver::frontend_stats::PreparedStageCounts::from_side_table(&prepared)
                .machine_count;
        if let Some(timings) = timings {
            timings.record_result_counted(
                artifacts::compile_timings::source::LOWER,
                || lower_with_mathematics_and_sources(input, None).map_err(lowering_diagnostics),
                |result: &Result<(Elaboration, MathematicalSignature), Vec<Diagnostic>>| {
                    match result {
                        Ok((elaboration, _)) => artifacts::compile_timings::BoundaryCounts::new(
                            prepared_bodies,
                            "prepared_bodies",
                            elaboration.lowered_instruction_count(),
                            "lowered_instructions",
                        ),
                        Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                            prepared_bodies,
                            "prepared_bodies",
                        ),
                    }
                },
            )?
        } else {
            lower_with_mathematics_and_sources(input, None).map_err(lowering_diagnostics)?
        }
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
        .map_err(lowering_diagnostics)?;

    if let Some(stage_stats) = stats {
        stage_stats.record_lowered_elaboration(&elaboration);
    }

    if let (Some(usage), Some(sources)) = (declaration_usage, sources_for_usage.as_deref()) {
        usage.observe_side_tables(
            &typed_program.ast,
            &typed_program.dense_index,
            &typed_program.resolved,
            &prepared,
            sources,
            crate::driver::declaration_usage::AdvisoryRoots::Product {
                entry: entry_name_for_usage.as_deref(),
                bindings: &[],
                subject: None,
            },
        );
    }

    // :TranslationCliff
    drop(prepared);
    drop(typed_program);

    Ok((elaboration, mathematics, declaration_forms))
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

    let (elaboration, mathematics, declaration_forms) = lower_syntax_to_psi_via_side_tables_inner(
        request,
        Some(&mut stats),
        None,
        Some(policies),
        None,
    )?;
    let compilation = SideTableLoweredCompilation::with_mathematics_and_forms(
        elaboration,
        mathematics,
        declaration_forms,
    );
    let (checked, advisories) = judge_publication(compilation, optimization, proof_policy)?;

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
    publish_syntax_via_side_tables_with_timings(
        request,
        terminal_codec::TerminalPublication::Portable,
        &mut CompileTimings::default(),
    )
}

/// Runs the complete additive side-table pipeline (`Stages 02 -> 07`) with an explicit
/// [`terminal_codec::TerminalPublication`] mode and [`CompileTimings`] collector.
pub fn publish_syntax_via_side_tables_with_timings(
    request: SideTablePipelineRequest,
    kind: terminal_codec::TerminalPublication,
    timings: &mut CompileTimings,
) -> Result<ProducedTerminalProgram, Vec<Diagnostic>> {
    let checked = check_syntax_via_side_tables(request)?;
    publish_checked_program(checked.checked.program(), kind, timings)
}

/// Modular `.psi` (`PSIMOD\0\0`) + naturally 64-byte-aligned Section 6 summary (`PSIALN\0\0`)
/// published end-to-end by [`publish_modular_psi_via_side_tables`].
pub struct SideTableModularPsiPublication {
    pub modular_bytes: Vec<u8>,
    pub summary: terminal_codec::InterfaceSummarySection,
    pub aligned_summaries: terminal_codec::AlignedMachineSummaryBuffer,
    pub stats: FrontendStageStats,
}

impl SideTableModularPsiPublication {
    /// Opens a zero-copy, zero-allocation 64-byte-aligned read-only view over the emitted
    /// `PSIALN\0\0` machine summary table under the caller's explicit trust policy.
    pub fn open_aligned_view(
        &self,
        policy: &terminal_codec::InterfaceSummaryTrustPolicy,
    ) -> Result<terminal_codec::AlignedMachineSummaryView<'_>, terminal_codec::InterfaceSummaryError>
    {
        terminal_codec::AlignedMachineSummaryView::open(self.aligned_summaries.as_bytes(), policy)
    }
}

/// Runs the complete Mark 3 + additive side-table pipeline (`Stages 02 -> 07`):
/// - Stages 02–05 resolve, type, prepare, and lower over frozen `SyntaxTrees` + additive
///   side-tables (optionally overlaid onto a cached `SideTableCoreSnapshot`), explicitly
///   dropping all frontend AST and side-table memory at the Stage 05 translation cliff.
/// - Stage 06 verifies the lowered Terminal Psi via `judge_publication`.
/// - Stage 07 emits a modular `PSIMOD\0\0` container (Section 6 interface summary +
///   canonical `PSITERM\0` semantic module) directly from the `CheckedProgram` (source-free)
///   and encodes a naturally 64-byte-aligned `PSIALN\0\0` summary buffer for zero-copy reads.
pub fn publish_modular_psi_via_side_tables(
    request: SideTablePipelineRequest,
) -> Result<SideTableModularPsiPublication, Vec<Diagnostic>> {
    let checked = check_syntax_via_side_tables(request)?;
    let (modular_bytes, summary) = emit_modular_psi_from_checked_program(checked.checked.program())
        .map_err(|error| {
            vec![Diagnostic::error(format!(
                "modular Psi Section 6 emission failed: {error:?}"
            ))]
        })?;
    let aligned_summaries =
        terminal_codec::encode_aligned_machine_summaries(&summary).map_err(|error| {
            vec![Diagnostic::error(format!(
                "aligned Section 6 machine summary encoding failed: {error:?}"
            ))]
        })?;
    Ok(SideTableModularPsiPublication {
        modular_bytes,
        summary,
        aligned_summaries,
        stats: checked.stats,
    })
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

/// Returns `true` when `product` is a standalone, policy-free compilation that
/// can execute end-to-end through the additive side-table pipeline without
/// constructing legacy `SymbolResolvedTrees`, `TypedTrees`, or `PreparedTypedTrees`.
pub(crate) fn is_standalone_side_table_eligible(
    product: &crate::compile_product::ProductSourceInputs<'_>,
) -> bool {
    product.policy.activation.is_none()
        && product.policy.declared.is_empty()
        && product.policy.executed.is_empty()
        && product.policy.native_bindings.is_empty()
        && product.policy.native_exports.is_empty()
        && product.policy.exclusions.is_empty()
        && product.default_provider_selections.is_empty()
        && product.native_bindings.evaluation.is_none()
        && product.native_bindings.packages.is_empty()
        && product.root_binding_requests.is_empty()
        && product.reach_policy.edges.is_empty()
        && product.targets.is_empty()
        && product.calling_targets.is_empty()
        && product.realization_targets.is_empty()
        && product.declaration_scope.is_none()
        && product.build_accounting.is_none()
}

/// Returns `true` when `product` (including multi-file, bundled-library
/// `omega::*` / `system::*`, and `Build`-opened `StageSource` compilations with
/// policy, native bindings, reach ceilings, and Build accounting) is eligible
/// to execute through `compile_product_via_side_tables` without legacy
/// `TypedTrees`, failing closed to legacy only if any unsupported feature
/// declines during side-table preparation or checking.
// @Cleanup: returns `true` unconditionally after the legacy product-driver cutover.
pub(crate) fn is_product_side_table_eligible(
    _product: &crate::compile_product::ProductSourceInputs<'_>,
) -> bool {
    true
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
) -> Result<SideTablePipelineRequest, Vec<Diagnostic>> {
    let mut syntax_copy = parsed.syntax.clone();
    let mut source_items = syntax_copy.take_selected_items(&parsed.files)?;
    syntax_copy.materialize_deferred(&parsed.files, &mut source_items, timings)?;
    let syntax = Arc::unwrap_or_clone(syntax_copy.trees);
    if let Some(name) = entry_machine_name {
        let mut matches = syntax.root_item_handles().iter().filter(|&&handle| {
            let Some(machine) = syntax.root_item(handle).as_machine() else {
                return false;
            };
            let source = machine.name.source_span().source_id;
            machine.name.as_str(&syntax) == name
                && parsed.files.source_is_selected(source)
                && parsed.files.get(source).is_some_and(|file| {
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
    let top_level_bindings = parsed.imports.clone();
    let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
    request.resolution.sources = Some(Arc::clone(&parsed.files));
    request.resolution.top_level_bindings = top_level_bindings;
    request.optimization = product.optimizations.clone();
    request.proof_policy =
        ProofWorkPolicy::with_index_expansion_terms(product.proof_index_expansion_terms)
            .with_automatic_discharge(product.automatic_discharge);
    request.entry_machine_name = entry_machine_name.map(str::to_owned);
    if entry_machine_name.is_none() {
        request.entry_binding = selected_root_binding(product).cloned();
    }
    Ok(request)
}

/// Checks an eligible standalone [`crate::StageSource`] directly through Stages
/// `02 -> 06` via the additive side-table pipeline (zero `SymbolResolvedTrees`,
/// zero `TypedTrees`, zero `PreparedTypedTrees`), skipping Stage 07 Psi encoding.
pub(crate) fn check_standalone_stage_via_side_tables(
    parsed: &crate::ParsedStageSources,
    product: &crate::compile_product::ProductSourceInputs<'_>,
    entry_machine_name: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<SideTableCheckedProgram, Vec<Diagnostic>> {
    use artifacts::compile_timings::source as stages;

    let started = Instant::now();
    let request =
        side_table_request_from_stage_source(parsed, product, entry_machine_name, timings)?;
    if let Some(retained) = product.policy.activation {
        let expected_owner = product.policy.activation_owner.or(product.subject);
        let rejoined = parsed
            .files
            .rejoined_source_id(retained.source())
            .or_else(|| {
                let mut captures = parsed.files.selected_files().filter(|file| {
                    (file.package_identity == expected_owner
                        && file.continues_capture_of(retained.source()))
                        || (expected_owner.is_none()
                            && file.origin == source_admission::SourceOrigin::User
                            && (file.continues_capture_of(retained.source())
                                || retained.source().continues_capture_of(file)))
                });
                let candidate = captures.next()?;
                captures.next().is_none().then_some(candidate.source_id)
            });
        let Some(source_id) = rejoined else {
            return Err(vec![Diagnostic::error(
                "retained declaration is absent or changed in the admitted source context",
            )]);
        };
        let target_span = retained.span();
        let found = request.resolution.syntax.root_items().any(|item| {
            let syntax_trees::item::Item::Machine(machine) = item else {
                return false;
            };
            let span = machine.name.source_span();
            span.source_id == source_id
                && span.span.start == target_span.start
                && span.span.end == target_span.end
        });
        if !found {
            return Err(vec![Diagnostic::error(
                "retained declaration is absent or changed in the admitted source context",
            )]);
        }
    }
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let mut stats = FrontendStageStats::default();

    let (elaboration, mathematics, declaration_forms) =
        timings.record_scope(stages::RESOLVE_SOURCE, |timings| {
            lower_syntax_to_psi_via_side_tables_inner(
                request,
                Some(&mut stats),
                declaration_usage,
                None,
                Some(timings),
            )
        })?;
    let lowered_instructions = elaboration.lowered_instruction_count();
    let compilation = SideTableLoweredCompilation::with_mathematics_and_forms(
        elaboration,
        mathematics,
        declaration_forms,
    );
    let (checked, advisories) = timings.record_scope(stages::JUDGE_SOURCE, |timings| {
        timings.record_result_counted(
            stages::CHECK,
            || judge_publication(compilation, optimization, proof_policy),
            |result| match result {
                Ok(_) => artifacts::compile_timings::BoundaryCounts::new(
                    lowered_instructions,
                    "lowered_instructions",
                    lowered_instructions,
                    "checked_instructions",
                ),
                Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                    lowered_instructions,
                    "lowered_instructions",
                ),
            },
        )
    })?;
    let summary = checked_program_to_psi::AcceptedTerminalSummary::from_checked_program(
        std::sync::Arc::clone(checked.program()),
        terminal_codec::TerminalPublication::Portable,
    );
    timings.record_result(stages::CHECK_SELECTIONS, || {
        crate::compile_product::admit_side_table_services(&summary, product)
    })?;

    stats.record_baseline(started.elapsed());
    Ok(SideTableCheckedProgram {
        checked,
        advisories,
        stats,
    })
}

/// Compiles and seals an eligible standalone [`crate::StageSource`] directly
/// through Stages `02 -> 07` via the additive side-table pipeline (zero
/// `SymbolResolvedTrees`, zero `TypedTrees`, zero `PreparedTypedTrees`).
pub(crate) fn publish_standalone_stage_via_side_tables(
    parsed: &crate::ParsedStageSources,
    product: &crate::compile_product::ProductSourceInputs<'_>,
    entry_machine_name: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<(crate::PublishedPsi, SideTableCheckedProgram), Vec<Diagnostic>> {
    use artifacts::compile_timings::source as stages;

    let started = Instant::now();
    let mut checked_program = check_standalone_stage_via_side_tables(
        parsed,
        product,
        entry_machine_name,
        declaration_usage,
        timings,
    )?;
    let artifact = timings.record_scope(stages::EMIT_PSI, |timings| {
        let produced = publish_checked_program(
            checked_program.checked.program(),
            terminal_codec::TerminalPublication::Portable,
            timings,
        )?;
        let sealed = produced.into_portable_publication().map_err(|error| {
            vec![Diagnostic::error(format!(
                "side-table portable publication seal failed: {error:?}"
            ))]
        })?;
        Ok::<_, Vec<Diagnostic>>(Arc::new(sealed))
    })?;

    checked_program.stats.record_baseline(started.elapsed());
    Ok((artifact, checked_program))
}

/// Compiles and publishes an eligible standalone [`crate::StageSource`] directly
/// through Stages `02 -> 07` into a modular `PSIMOD\0\0` container plus a
/// 64-byte-aligned `PSIALN\0\0` Section 6 summary buffer.
pub(crate) fn publish_standalone_modular_psi_via_side_tables(
    parsed: &crate::ParsedStageSources,
    product: &crate::compile_product::ProductSourceInputs<'_>,
    entry_machine_name: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut CompileTimings,
) -> Result<SideTableModularPsiPublication, Vec<Diagnostic>> {
    use artifacts::compile_timings::source as stages;

    let started = Instant::now();
    let mut checked_program = check_standalone_stage_via_side_tables(
        parsed,
        product,
        entry_machine_name,
        declaration_usage,
        timings,
    )?;
    let (modular_bytes, summary, aligned_summaries) =
        timings.record_scope(stages::EMIT_PSI, |_| {
            let (modular_bytes, summary) = emit_modular_psi_from_checked_program(
                checked_program.checked.program(),
            )
            .map_err(|error| {
                vec![Diagnostic::error(format!(
                    "modular Psi Section 6 emission failed: {error:?}"
                ))]
            })?;
            let aligned_summaries = terminal_codec::encode_aligned_machine_summaries(&summary)
                .map_err(|error| {
                    vec![Diagnostic::error(format!(
                        "aligned Section 6 machine summary encoding failed: {error:?}"
                    ))]
                })?;
            Ok::<_, Vec<Diagnostic>>((modular_bytes, summary, aligned_summaries))
        })?;

    checked_program.stats.record_baseline(started.elapsed());
    Ok(SideTableModularPsiPublication {
        modular_bytes,
        summary,
        aligned_summaries,
        stats: checked_program.stats,
    })
}

#[cfg(test)]
mod policy_settlement_tests {
    use super::{
        SideTablePipelineRequest, SideTablePolicyBindings, check_syntax_via_side_tables,
        check_syntax_via_side_tables_with_policies,
    };

    #[test]
    fn side_table_pipeline_settles_const_helper_calls_and_checks_exact_addition() {
        let positive_request = SideTablePipelineRequest::from_cached_bundled_core_files(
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

        let negative_request = SideTablePipelineRequest::from_cached_bundled_core_files(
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
            SideTablePipelineRequest::from_cached_bundled_core_files(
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
        let positive_request = SideTablePipelineRequest::from_cached_bundled_core_files(
            &[language_core::bundled_files::BundledFile::CoreFoundation],
            &[("main.omg", &positive_source)],
        )
        .expect("positive source parses");
        check_syntax_via_side_tables(positive_request)
            .expect("record Identity, supertrait conformance, and ViewExtent should pass Stage 06");

        let negative_source = make_source("bytes[0u64]");
        let negative_request = SideTablePipelineRequest::from_cached_bundled_core_files(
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
