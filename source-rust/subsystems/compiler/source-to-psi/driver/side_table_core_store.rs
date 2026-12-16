//! Immutable in-process cache of pre-parsed, pre-resolved, pre-typed, and
//! pre-prepared bundled `omega::language::core` side-tables
//! (`SideTableCoreSnapshot`).
//!
//! Compilations using the additive side-table pipeline borrow the cached
//! `Arc<SideTableCoreSnapshot>` (lock-free `OnceLock` for the default core set)
//! and overlay only user source files onto cloned core `SyntaxTrees` +
//! `SourceMap`, avoiding repeated lexing, parsing, resolution, typing, and
//! preparation of bundled core units.

#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Instant;

use diagnostics::Diagnostic;
use language_core::bundled_files::BundledFile;
use prepared_source::side_table::PreparedSideTable;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};
use typed_trees::side_table::TypedSideTable;
use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_requests;

use crate::driver::side_table_pipeline::{
    DEFAULT_BUNDLED_CORE_FILES, SideTablePipelineRequest, append_bundled_core_files,
};
use crate::source_inputs::SourceMap;

/// Frozen bundled-core frontend snapshot shared across compilations via `Arc`.
pub struct SideTableCoreSnapshot {
    pub files: Box<[BundledFile]>,
    pub sources: Arc<SourceMap>,
    pub syntax: SyntaxTrees,
    pub dense_index: DenseSyntaxIndex,
    pub resolved: ResolvedSideTable,
    pub typed: TypedSideTable,
    pub prepared: PreparedSideTable,
    pub build_elapsed_micros: u64,
}

impl SideTableCoreSnapshot {
    #[inline]
    pub fn core_root_item_count(&self) -> usize {
        self.syntax.root_item_count()
    }

    #[inline]
    pub fn symbol_count(&self) -> usize {
        self.resolved.item_syms.len()
    }

    #[inline]
    pub fn typed_node_count(&self) -> usize {
        self.typed.expr_types.len()
    }

    /// True when bundled core resolved, typed, and prepared with zero refusals.
    #[inline]
    pub fn is_fully_checked(&self) -> bool {
        self.resolved.is_ok() && self.typed.is_ok() && self.prepared.is_ok()
    }

    /// Clones only the pre-parsed bundled-core `SyntaxTrees` and `SourceMap`
    /// so user files can be appended without re-lexing or re-parsing core.
    pub fn clone_syntax_and_sources(&self) -> (SyntaxTrees, SourceMap) {
        (self.syntax.clone(), (*self.sources).clone())
    }

    /// Clones the pre-parsed bundled-core `SyntaxTrees` and `SourceMap`, then
    /// lexes and parses only `user_sources` (`(relative_path, source_text)`)
    /// into them using one reused `TokenScratch`.
    pub fn overlay_user_sources(
        &self,
        user_sources: &[(&str, &str)],
    ) -> Result<(SyntaxTrees, SourceMap), Vec<Diagnostic>> {
        let (mut syntax, mut sources) = self.clone_syntax_and_sources();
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
            source_parser::parse_with_origin(
                &mut syntax,
                source_id,
                Arc::from(source_text),
                None,
                &lexed,
            )
            .map_err(|error| {
                vec![Diagnostic::error(format!(
                    "user source `{path}` failed to parse: {error:?}"
                ))]
            })?;
        }
        Ok((syntax, sources))
    }

    /// Produces a ready-to-run [`SideTablePipelineRequest`] with bundled core
    /// pre-parsed from this snapshot and `user_sources` overlaid on top.
    pub fn overlay_user_request(
        &self,
        user_sources: &[(&str, &str)],
    ) -> Result<SideTablePipelineRequest, Vec<Diagnostic>> {
        let (syntax, sources) = self.overlay_user_sources(user_sources)?;
        let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        Ok(request)
    }
}

static DEFAULT_CORE_SNAPSHOT: OnceLock<Result<Arc<SideTableCoreSnapshot>, Vec<Diagnostic>>> =
    OnceLock::new();

static CUSTOM_CORE_SNAPSHOTS: OnceLock<
    Mutex<Vec<(Box<[BundledFile]>, Arc<SideTableCoreSnapshot>)>>,
> = OnceLock::new();

/// Returns the lock-free `OnceLock`-cached [`SideTableCoreSnapshot`] for
/// [`DEFAULT_BUNDLED_CORE_FILES`].
pub fn default_bundled_core_snapshot() -> Result<Arc<SideTableCoreSnapshot>, Vec<Diagnostic>> {
    DEFAULT_CORE_SNAPSHOT
        .get_or_init(|| build_bundled_core_snapshot(DEFAULT_BUNDLED_CORE_FILES).map(Arc::new))
        .clone()
}

/// Returns a cached [`SideTableCoreSnapshot`] for the exact `files` slice.
/// Uses the lock-free fast path when `files == DEFAULT_BUNDLED_CORE_FILES`.
pub fn bundled_core_snapshot(
    files: &[BundledFile],
) -> Result<Arc<SideTableCoreSnapshot>, Vec<Diagnostic>> {
    if files == DEFAULT_BUNDLED_CORE_FILES {
        return default_bundled_core_snapshot();
    }
    let cache = CUSTOM_CORE_SNAPSHOTS.get_or_init(|| Mutex::new(Vec::new()));
    if let Ok(guard) = cache.lock()
        && let Some((_, existing)) = guard.iter().find(|(key, _)| key.as_ref() == files)
    {
        return Ok(Arc::clone(existing));
    }
    let built = Arc::new(build_bundled_core_snapshot(files)?);
    if let Ok(mut guard) = cache.lock() {
        if let Some((_, existing)) = guard.iter().find(|(key, _)| key.as_ref() == files) {
            return Ok(Arc::clone(existing));
        }
        guard.push((files.to_vec().into_boxed_slice(), Arc::clone(&built)));
    }
    Ok(built)
}

/// Clears custom (non-default) cached snapshots from the in-process store.
pub fn clear_custom_side_table_core_snapshots() {
    if let Some(cache) = CUSTOM_CORE_SNAPSHOTS.get()
        && let Ok(mut guard) = cache.lock()
    {
        guard.clear();
    }
}

/// Builds a fresh [`SideTableCoreSnapshot`] by running Stages `00 -> 01 -> 02 -> 03 -> 04`
/// over `files` without consulting the in-process cache.
pub fn build_bundled_core_snapshot(
    files: &[BundledFile],
) -> Result<SideTableCoreSnapshot, Vec<Diagnostic>> {
    let start = Instant::now();
    let mut syntax = SyntaxTrees::default();
    let mut sources = SourceMap::default();
    append_bundled_core_files(&mut syntax, &mut sources, files)?;
    let sources = Arc::new(sources);

    let resolved_program = resolve_to_side_table(ResolutionRequest {
        syntax,
        sources: Some(Arc::clone(&sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    });
    let typed_program =
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program);
    let prepared = prepare_syntax_side_table_with_requests(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
        &[],
    );

    Ok(SideTableCoreSnapshot {
        files: files.to_vec().into_boxed_slice(),
        sources,
        syntax: typed_program.ast,
        dense_index: typed_program.dense_index,
        resolved: typed_program.resolved,
        typed: typed_program.typed,
        prepared,
        build_elapsed_micros: u64::try_from(start.elapsed().as_micros()).unwrap_or(u64::MAX),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::driver::side_table_pipeline::check_syntax_via_side_tables;

    #[test]
    fn default_snapshot_caches_in_arc_and_populates_all_side_tables() {
        let first = default_bundled_core_snapshot().expect("default core snapshot builds");
        let second = bundled_core_snapshot(DEFAULT_BUNDLED_CORE_FILES)
            .expect("bundled_core_snapshot hits default fast path");
        assert!(Arc::ptr_eq(&first, &second));
        assert!(first.core_root_item_count() > 0);
        assert!(first.symbol_count() > 0);
        assert!(first.typed_node_count() > 0);
        assert!(first.sources.files().any(|file| {
            file.origin == source_admission::SourceOrigin::Toolchain
                && file.path.ends_with("collections/indexing.omg")
        }));
    }

    #[test]
    fn overlay_user_sources_compiles_without_reparsing_core() {
        let snapshot = default_bundled_core_snapshot().expect("default core snapshot builds");
        let user_code = "machine main() -> u64 {\n    42u64\n}\n";
        let request = snapshot
            .overlay_user_request(&[("main.omg", user_code)])
            .expect("overlay user source");
        assert_eq!(
            request.resolution.syntax.root_item_count(),
            snapshot.core_root_item_count() + 1
        );
        let overlay_sources = request
            .resolution
            .sources
            .as_ref()
            .expect("overlaid request carries SourceMap");
        assert!(overlay_sources.files().any(|file| {
            file.origin == source_admission::SourceOrigin::Toolchain
                && file.path.ends_with("collections/indexing.omg")
        }));
        assert!(overlay_sources.files().any(|file| {
            file.origin == source_admission::SourceOrigin::User && file.path.ends_with("main.omg")
        }));

        // Empty-core snapshot overlay checks a standalone user machine end-to-end through Stage 06.
        let empty_core = bundled_core_snapshot(&[]).expect("empty snapshot builds");
        assert!(empty_core.is_fully_checked());
        let user_request = empty_core
            .overlay_user_request(&[("main.omg", user_code)])
            .expect("overlay onto empty core");
        let checked = check_syntax_via_side_tables(user_request)
            .expect("overlaid user machine passes Stage 06");
        assert_eq!(checked.stats.lowered_psi.machine_count, 1);
    }

    #[test]
    #[ignore]
    fn side_table_core_store_benchmark() {
        let _ = default_bundled_core_snapshot().expect("prime warm cache");
        let user_code = "public machine add_one(value: u64) -> u64 { value + 1u64 }\n";

        let mut cold_snapshot_samples = Vec::with_capacity(5);
        let mut warm_snapshot_samples = Vec::with_capacity(5);
        let mut cold_overlay_samples = Vec::with_capacity(5);
        let mut warm_overlay_samples = Vec::with_capacity(5);
        let mut checksum = 0usize;

        for _ in 0..5 {
            // 1. Cold full core build (Stages 00..04) vs warm OnceLock Arc fetch (200 iterations).
            let start = Instant::now();
            for _ in 0..200 {
                let snap = build_bundled_core_snapshot(DEFAULT_BUNDLED_CORE_FILES).unwrap();
                checksum ^= snap.symbol_count();
            }
            cold_snapshot_samples.push(start.elapsed().as_micros());

            let start = Instant::now();
            for _ in 0..200 {
                let snap = default_bundled_core_snapshot().unwrap();
                checksum ^= snap.symbol_count();
            }
            warm_snapshot_samples.push(start.elapsed().as_micros());

            // 2. Cold user+core lex/parse vs warm cached-core overlay (500 iterations).
            let start = Instant::now();
            for _ in 0..500 {
                let mut syntax = SyntaxTrees::default();
                let mut sources = SourceMap::default();
                append_bundled_core_files(&mut syntax, &mut sources, DEFAULT_BUNDLED_CORE_FILES)
                    .unwrap();
                let mut scratch = tokens::TokenScratch::default();
                let source_id = sources
                    .add_with_metadata(
                        PathBuf::from("main.omg"),
                        user_code.to_owned(),
                        PathBuf::new(),
                        None,
                        source_admission::SourceOrigin::User,
                    )
                    .source_id;
                let lexed = source_lexer::lex_unit_reusing(user_code, &mut scratch).unwrap();
                source_parser::parse_with_origin(
                    &mut syntax,
                    source_id,
                    Arc::from(user_code),
                    Some(false),
                    &lexed,
                )
                .unwrap();
                checksum ^= syntax.root_item_count();
            }
            cold_overlay_samples.push(start.elapsed().as_micros());

            let start = Instant::now();
            let snap = default_bundled_core_snapshot().unwrap();
            for _ in 0..500 {
                let (syntax, _) = snap
                    .overlay_user_sources(&[("main.omg", user_code)])
                    .unwrap();
                checksum ^= syntax.root_item_count();
            }
            warm_overlay_samples.push(start.elapsed().as_micros());
        }

        cold_snapshot_samples.sort_unstable();
        warm_snapshot_samples.sort_unstable();
        cold_overlay_samples.sort_unstable();
        warm_overlay_samples.sort_unstable();
        eprintln!(
            "side_table_core_store_benchmark: snapshot_200x cold={}us warm={}us ({:.1}x) | overlay_500x cold={}us warm={}us ({:.2}x) checksum={checksum}",
            cold_snapshot_samples[2],
            warm_snapshot_samples[2],
            cold_snapshot_samples[2] as f64 / warm_snapshot_samples[2].max(1) as f64,
            cold_overlay_samples[2],
            warm_overlay_samples[2],
            cold_overlay_samples[2] as f64 / warm_overlay_samples[2].max(1) as f64,
        );
    }
}
