//! End-to-end additive zero-copy frontend pipeline (`Stages 02 -> 03 -> 04 -> 05 -> 06`).
//!
//! Moves frozen [`syntax_trees::SyntaxTrees`] forward through additive side-tables
//! (`ResolvedSideTable`, `TypedSideTable`, `PreparedSideTable`), lowers directly to
//! canonical Terminal Psi (`Elaboration`), and drops all frontend tables at the Stage 05
//! translation cliff before Stage 06 checking (`judge_publication`) runs.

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

/// Request for compiling frozen [`syntax_trees::SyntaxTrees`] through the additive
/// side-table frontend (`Stages 02 -> 06`).
pub struct SideTablePipelineRequest {
    pub resolution: ResolutionRequest,
    pub specialization_requests: Vec<SpecializationRequest>,
    pub compile_time_requests:
        Vec<crate::compile_time_invocations::side_table::SideTableExecutionRequest>,
    pub entry_specialization: Option<SpecId>,
    pub entry_machine_name: Option<String>,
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
    /// and `{<pkg>}/...` such as `{system}/console.omg`).
    pub library_root: PathBuf,
    /// Additional named local package roots (`(package_name, directory_path)`),
    /// such as sibling packages referenced via `Source::Path { location: "..." }`
    /// in a sample's `build.omg`.
    pub named_packages: Vec<(String, PathBuf)>,
}

fn read_package_product_name(pkg_dir: &Path) -> Option<String> {
    let manifest_text = std::fs::read_to_string(pkg_dir.join("build.omg")).ok()?;
    let after_pkg = manifest_text.split_once("BuildProduct::Package")?.1;
    let after_name = after_pkg.split_once("name:")?.1.trim_start();
    let after_quote = after_name.strip_prefix('"')?;
    let end_quote = after_quote.find('"')?;
    let name = &after_quote[..end_quote];
    (!name.is_empty()).then(|| name.to_owned())
}

impl SideTableImportRoots {
    pub fn with_library_root(library_root: impl Into<PathBuf>) -> Self {
        Self {
            library_root: library_root.into(),
            named_packages: Vec::new(),
        }
    }

    /// Scans an optional sibling `build.omg` in `entry_dir` for local
    /// `Source::Path { location: "..." }` package roots and registers each
    /// resolved directory by its directory stem and declared `BuildProduct::Package` name.
    pub fn register_build_manifest_paths(&mut self, entry_dir: &Path) {
        let manifest_path = entry_dir.join("build.omg");
        let Ok(manifest_text) = std::fs::read_to_string(&manifest_path) else {
            return;
        };
        let mut var_paths: Vec<(String, PathBuf)> = Vec::new();
        let mut cursor = manifest_text.as_str();
        while let Some(pos) = cursor.find("location:") {
            let prefix = &cursor[..pos];
            let line_prefix = prefix.rsplit('\n').next().unwrap_or(prefix).trim_start();
            let bound_var = line_prefix
                .strip_prefix("mutable ")
                .or_else(|| line_prefix.strip_prefix("let "))
                .and_then(|rest| rest.split([':', '=', ' ']).next())
                .map(str::trim)
                .filter(|name| !name.is_empty())
                .map(str::to_owned);
            cursor = &cursor[pos + "location:".len()..];
            let trimmed = cursor.trim_start();
            let Some(after_quote) = trimmed.strip_prefix('"') else {
                continue;
            };
            let Some(end_quote) = after_quote.find('"') else {
                break;
            };
            let rel_location = &after_quote[..end_quote];
            cursor = &after_quote[end_quote + 1..];
            let candidate = entry_dir.join(rel_location);
            let resolved = std::fs::canonicalize(&candidate).unwrap_or(candidate);
            if let Some(var_name) = bound_var {
                var_paths.push((var_name, resolved.clone()));
            }
            if let Some(pkg_name) = resolved.file_name().and_then(|name| name.to_str())
                && !self
                    .named_packages
                    .iter()
                    .any(|(existing, _)| existing == pkg_name)
            {
                self.named_packages
                    .push((pkg_name.to_owned(), resolved.clone()));
            }
            if let Some(declared_name) = read_package_product_name(&resolved)
                && !self
                    .named_packages
                    .iter()
                    .any(|(existing, _)| existing == &declared_name)
            {
                self.named_packages.push((declared_name, resolved.clone()));
            }
        }
        let mut alias_cursor = manifest_text.as_str();
        while let Some(pos) = alias_cursor.find("with_alias(") {
            alias_cursor = &alias_cursor[pos + "with_alias(".len()..];
            let Some(close_paren) = alias_cursor.find(')') else {
                break;
            };
            let args_text = &alias_cursor[..close_paren];
            alias_cursor = &alias_cursor[close_paren + 1..];
            let Some((target_arg, alias_arg)) = args_text.split_once(',') else {
                continue;
            };
            let target_var = target_arg
                .trim()
                .trim_start_matches("@mutable")
                .trim_start_matches('@')
                .trim();
            let alias_trimmed = alias_arg.trim();
            let Some(alias_name) = alias_trimmed
                .strip_prefix('"')
                .and_then(|rest| rest.strip_suffix('"'))
            else {
                continue;
            };
            if let Some((_, resolved)) = var_paths.iter().find(|(var, _)| var == target_var)
                && !self
                    .named_packages
                    .iter()
                    .any(|(existing, _)| existing == alias_name)
            {
                self.named_packages
                    .push((alias_name.to_owned(), resolved.clone()));
            }
        }
    }

    fn resolve_import_path(
        &self,
        importer_path: &Path,
        importer_pkg_root: &Path,
        target: &crate::SourceImportTarget,
    ) -> Option<(PathBuf, source_admission::SourceOrigin, PathBuf)> {
        let rel = target.path.trim_start_matches("./");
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
                let stripped = rel
                    .strip_prefix("language/")
                    .or_else(|| rel.strip_prefix("build/"))
                    .unwrap_or(rel);
                let candidate = if rel.starts_with("build/") {
                    self.library_root.join("build").join(stripped)
                } else {
                    self.library_root.join(stripped)
                };
                if candidate.is_file() {
                    let canonical = std::fs::canonicalize(&candidate).unwrap_or(candidate);
                    let pkg_root = stripped
                        .split('/')
                        .next()
                        .map(|pkg| self.library_root.join(pkg))
                        .unwrap_or_else(|| self.library_root.clone());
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
                if let Some((_, pkg_dir)) = self
                    .named_packages
                    .iter()
                    .find(|(name, _)| name == pkg_name)
                {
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
                retained_base: None,
            },
            specialization_requests: Vec::new(),
            compile_time_requests: Vec::new(),
            entry_specialization: None,
            entry_machine_name: None,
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

    pub(crate) fn from_elaboration_with_forms(
        elaboration: Elaboration,
        forms: Vec<terminal_check_tables::compilation::GenericForms>,
    ) -> Self {
        Self::with_mathematics_and_forms(elaboration, MathematicalSignature::default(), forms)
    }

    fn with_mathematics_and_forms(
        elaboration: Elaboration,
        mathematics: MathematicalSignature,
        forms: Vec<terminal_check_tables::compilation::GenericForms>,
    ) -> Self {
        let prepared = PreparedCompilation {
            root_purpose: RootPurpose::Execution,
            synchronization_providers: Vec::new(),
            closure: Ok(elaboration),
            further: Vec::new(),
            arrivals: Vec::new(),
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
        lower_syntax_to_psi_via_side_tables_inner(request, stats, None, Some(policies))?;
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

    // Stage 02: SyntaxTrees -> ResolvedSyntaxProgram (zero-copy move).
    let resolved_program = resolve_to_side_table(request.resolution);
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_resolved_side_table(&resolved_program.side_table);
    }
    if !resolved_program.is_ok() {
        return Err(resolved_program
            .side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table resolution refused ({:?})",
                    refusal.kind
                ))
                .with_source_span(refusal.span)
            })
            .collect());
    }

    // Stage 03: ResolvedSyntaxProgram -> TypedSyntaxProgram (zero-copy move).
    let typed_program =
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program);
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_typed_side_table(&typed_program.typed);
    }
    if !typed_program.is_ok() {
        return Err(typed_program
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!("side-table typing refused ({:?})", refusal.kind))
                    .with_source_span(refusal.span)
            })
            .collect());
    }

    // Stage 04: (&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable) -> PreparedSideTable.
    let mut prepared = prepare_syntax_side_table_with_options(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
        typed_trees_to_prepared_typed_trees::PreparationOptions {
            specialization_requests: &request.specialization_requests,
            explicit_provider_bindings: policies.map_or(&[], |bindings| &bindings.providers),
        },
    );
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
    let (mut elaboration, mathematics) =
        lower_with_mathematics_and_sources(input, sources_for_usage.as_deref()).map_err(
            |refusal| {
                if matches!(
                    refusal.reason,
                    terminal_check_tables::RefusalReason::Violation
                ) {
                    let mut diagnostic = Diagnostic::error(refusal.detail)
                        .with_refusal_kind(diagnostics::CheckingRefusalKind::RuleViolation);
                    diagnostic.source_span = refusal.source_span;
                    return vec![diagnostic];
                }
                vec![Diagnostic::error(format!(
                    "side-table lowering refused ({:?}) at {:?}: {}",
                    refusal.reason, refusal.site, refusal.detail
                ))]
            },
        )?;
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
            semantic_vocabulary::IntegerType::supported_address_representation(),
        )
        .map_err(|refusal| {
            vec![Diagnostic::error(format!(
                "side-table declaration-form lowering refused ({:?}) at {:?}: {}",
                refusal.reason, refusal.site, refusal.detail
            ))]
        })?;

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
            crate::driver::declaration_usage::AdvisoryRoots::Product(
                entry_name_for_usage.as_deref(),
            ),
        );
    }

    // Explicitly drop all frontend AST and side-table memory at the translation cliff.
    if let Some(sources) = sources_for_usage.as_deref() {
        qualify_machine_identities_with_logical_paths(
            &mut elaboration,
            &typed_program.ast,
            sources,
        );
    }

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

    let (elaboration, mathematics, declaration_forms) =
        lower_syntax_to_psi_via_side_tables_inner(request, Some(&mut stats), None, Some(policies))?;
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
pub(crate) fn is_product_side_table_eligible(
    _product: &crate::compile_product::ProductSourceInputs<'_>,
) -> bool {
    true
}

fn infer_stage_source_top_level_bindings(
    syntax: &syntax_trees::SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
    existing: &[crate::source_symbols::SourceScopedTopLevelBinding],
) -> Vec<crate::source_symbols::SourceScopedTopLevelBinding> {
    let mut bindings = existing.to_vec();
    for item in syntax.root_items() {
        let syntax_trees::item::Item::Use(use_item) = item else {
            continue;
        };
        let importer_id = use_item.span.source_id;
        let alias = use_item.alias.as_str(syntax);
        let components: Vec<&str> = syntax
            .tables
            .items
            .identifier_path_members(use_item.components)
            .iter()
            .map(|ident| ident.as_str(syntax))
            .collect();
        let root_name = use_item.root.as_ref().map(|ident| ident.as_str(syntax));
        let target_id = files.files().find_map(|file| {
            if file.source_id == importer_id {
                return None;
            }
            let stem = file.path.file_stem().and_then(|s| s.to_str())?;
            let path_str = file.path.to_string_lossy().replace('\\', "/");
            if let Some(last) = components.last().copied() {
                if stem == last || path_str.ends_with(&format!("/{last}/mod.omg")) {
                    if let Some(root) = root_name {
                        let root_matches = path_str.contains(&format!("/{root}/"))
                            || path_str.starts_with(&format!("{root}/"))
                            || root == "omega";
                        if !root_matches {
                            return None;
                        }
                    }
                    return Some(file.source_id);
                }
            } else if stem == alias {
                return Some(file.source_id);
            }
            None
        });
        if let Some(target_source_id) = target_id {
            let binding = crate::source_symbols::SourceScopedTopLevelBinding::new(
                importer_id,
                target_source_id,
                alias.to_owned(),
            );
            if !bindings.contains(&binding) {
                bindings.push(binding);
            }
        }
    }
    bindings
}

fn entry_machine_name_from_root_bindings(
    product: &crate::compile_product::ProductSourceInputs<'_>,
) -> Option<String> {
    let preferred_target = product.realization_targets.first().copied();
    let selected = preferred_target
        .and_then(|target_name| {
            product
                .root_binding_requests
                .iter()
                .find(|binding| binding.slot.starts_with(&format!("{target_name}::")))
        })
        .or_else(|| {
            (product.root_binding_requests.len() == 1).then(|| &product.root_binding_requests[0])
        })?;
    let name = match &selected.implementation {
        crate::declaration_selection::RootBindingSelection::AuthoredPath(path) => {
            path.rsplit("::").next().unwrap_or(path.as_str())
        }
        crate::declaration_selection::RootBindingSelection::Described(described) => {
            described.machine_name.as_str()
        }
    };
    Some(name.to_owned())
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
    let top_level_bindings =
        infer_stage_source_top_level_bindings(&syntax, &parsed.files, &parsed.imports);
    let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
    request.resolution.sources = Some(Arc::clone(&parsed.files));
    request.resolution.top_level_bindings = top_level_bindings;
    request.optimization = product.optimizations.clone();
    request.proof_policy =
        ProofWorkPolicy::with_index_expansion_terms(product.proof_index_expansion_terms)
            .with_automatic_discharge(product.automatic_discharge);
    request.entry_machine_name = entry_machine_name
        .map(str::to_owned)
        .or_else(|| entry_machine_name_from_root_bindings(product));
    Ok(request)
}

/// Checks an eligible standalone [`crate::StageSource`] directly through Stages
/// `02 -> 06` via the additive side-table pipeline (zero `SymbolResolvedTrees`,
/// zero `TypedTrees`, zero `PreparedTypedTrees`), skipping Stage 07 Psi encoding.
pub(crate) fn qualify_machine_identities_with_logical_paths(
    elaboration: &mut Elaboration,
    syntax: &syntax_trees::SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
) {
    let mut machine_paths: Vec<(&str, String, bool)> = Vec::new();
    for item in syntax.root_items() {
        let syntax_trees::item::Item::Machine(machine) = item else {
            continue;
        };
        let name = machine.name.as_str(syntax);
        let source_id = machine.name.source_span().source_id;
        let Some(file) = files.get(source_id) else {
            continue;
        };
        let is_user = file.origin == source_admission::SourceOrigin::User;
        let relative = file
            .path
            .strip_prefix(&file.package_root)
            .unwrap_or(&file.path)
            .to_string_lossy()
            .replace('\\', "/");
        if !relative.is_empty() {
            if let Some(entry) = machine_paths
                .iter_mut()
                .find(|(existing, _, _)| *existing == name)
            {
                if is_user && !entry.2 {
                    entry.1 = relative;
                    entry.2 = true;
                }
            } else {
                machine_paths.push((name, relative, is_user));
            }
        }
    }
    if machine_paths.is_empty() {
        return;
    }
    let identities = std::mem::take(&mut elaboration.module.identities);
    let mut builder = identities.into_builder();
    for machine in &mut elaboration.module.machines {
        let Some(declaration) = machine.declaration.as_mut() else {
            continue;
        };
        let Some(current_name) = builder
            .text(declaration.machine.identity())
            .map(str::to_owned)
        else {
            continue;
        };
        if let Some((_, logical_path, _)) = machine_paths
            .iter()
            .find(|(name, _, _)| *name == current_name)
        {
            let qualified = builder.intern(&format!("{logical_path}::{current_name}"));
            declaration.machine = terminal_psi::NominalDeclarationIdentity::new(qualified);
            for input in &mut elaboration.module.access.access_view_inputs {
                if input.machine == machine.id {
                    input.source_machine_identity = qualified;
                }
            }
        }
    }
    elaboration.module.identities = builder.build();
}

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
        let Some(source_id) = parsed.files.rejoined_source_id(retained.source()) else {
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
        timings.record_scope(stages::RESOLVE_SOURCE, |_| {
            lower_syntax_to_psi_via_side_tables_inner(
                request,
                Some(&mut stats),
                declaration_usage,
                None,
            )
        })?;
    let compilation = SideTableLoweredCompilation::with_mathematics_and_forms(
        elaboration,
        mathematics,
        declaration_forms,
    );
    let (checked, advisories) = timings.record_scope(stages::JUDGE_SOURCE, |_| {
        judge_publication(compilation, optimization, proof_policy)
    })?;
    let summary = checked_program_to_psi::AcceptedTerminalSummary::from_checked_program(
        std::sync::Arc::clone(checked.program()),
        terminal_codec::TerminalPublication::Portable,
    );
    crate::compile_product::admit_side_table_services(&summary, product)?;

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
    fn side_table_pipeline_auto_settles_const_helper_calls_and_refuses_unsettled_const() {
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
            diagnostics.iter().any(|diagnostic| diagnostic
                .message
                .contains("has no evaluated side-table value")),
            "expected unevaluated constant diagnostic, got: {diagnostics:?}"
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
}
