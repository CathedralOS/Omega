// Mechanism (Notes Last Updated: 2026-12-17)
//
// We drive stages 00 (lex) and 01 (parse) for batches of captured files,
// merging fresh parses and retained cached parses into one ordered
// `SourceSyntax` forest:
//   - `CompilationSources` holds the invocation's admitted `SourceCatalogue`
//     and a thread-safe `ParsedUnitTable` so forked dependency openings share
//     parsed units while keeping independent source-ID prefixes.
//   - `SourceInput::append_with_toolchain_store` checks the persistent
//     `toolchain_store` for `SourceOrigin::Toolchain` files before parsing
//     misses into independent `RetainedSourceParse` units.
//   - `SourceInput::append_reusing_arcs` defers relocating retained units
//     whose bytes match; their `SyntaxTrees` are only materialized into the
//     assembled forest when a downstream cache (`core_store` / `base_store`)
//     misses and actually needs the full AST.
//   - `batch::parse` assigns monotonically increasing page generations
//     (`first_page..`) and runs lex/parse in parallel within `worker_budget`
//     while preserving deterministic lexical-before-parse error priority.

// Scope Boundary
//
// This module owns source lexing, parsing, page-coordinate relocation,
// canonical file/root ordering, and file-import advisory tracking. It does
// not resolve names, check types, or interpret Build scripts.

mod batch;
mod import_advisories;
mod parsed_files;
mod parsed_unit_table;
mod toolchain_store;
pub use import_advisories::FileImportAdvisories;
pub use parsed_files::{
    ParsedSourceBatch, ParsedSourceSummary, RetainedSourceParse, SourceImport, SourceImportTarget,
    SourceItems, SourceSyntax,
};
pub(crate) use toolchain_store::clear_in_process_parses;

use artifacts::compile_timings::CompileTimings;
use batch::{Layout, ReusableUnit};
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_files::{LoadedSource, LoadedSources};
use syntax_trees::{ParsedSources, ParsedUnit, SyntaxTrees};

/// Admitted file identities and their immutable parser output for one compilation.
#[derive(Default)]
pub struct CompilationSources {
    pub admission: crate::source_inputs::SourceCatalogue, // Forked per dependency opening so each branch gets an isolated source-ID prefix.
    parsed: std::sync::Arc<std::sync::RwLock<parsed_unit_table::ParsedUnitTable>>, // Shared across forks to avoid re-parsing identical files.
}

impl CompilationSources {
    /// Fork the admitted source coordinate prefix while continuing to share the
    /// thread-safe parsed-unit table across independent dependency openings.
    pub fn fork(&self) -> Self {
        Self {
            admission: self.admission.fork(),
            parsed: std::sync::Arc::clone(&self.parsed),
        }
    }

    /// Release all retained parsed units and admitted source catalogue entries
    /// once project opening has finished assembling syntax for every target.
    pub fn clear(&mut self) {
        let admission = std::mem::take(&mut self.admission);
        let parsed = std::sync::Arc::clone(&self.parsed);
        if worker_budget::current_workers() > 1 {
            worker_budget::join(
                || drop(admission),
                || {
                    parsed
                        .write()
                        .unwrap_or_else(|error| error.into_inner())
                        .clear();
                },
            );
        } else {
            drop(admission);
            parsed
                .write()
                .unwrap_or_else(|error| error.into_inner())
                .clear();
        }
    }

    /// Drop admitted source coordinates and uniquely-owned parsed units in parallel.
    pub fn parallel_drop(self) {
        let Self { admission, parsed } = self;
        if worker_budget::current_workers() <= 1 {
            drop(admission);
            drop(parsed);
            return;
        }
        worker_budget::join(
            || drop(admission),
            || {
                if let Ok(lock) = std::sync::Arc::try_unwrap(parsed) {
                    let mut table = lock.into_inner().unwrap_or_else(|error| error.into_inner());
                    table.clear();
                }
            },
        );
    }

    pub fn lookup_cached_parse(
        &self,
        file: &LoadedSource,
    ) -> Option<std::sync::Arc<RetainedSourceParse>> {
        self.parsed
            .read()
            .unwrap_or_else(|error| error.into_inner())
            .cached_parse(file)
    }

    /// Parse toolchain files through this invocation's table, leaving other
    /// slots available for direct parsing or reuse from package discovery.
    pub fn toolchain_parsed_units(
        &mut self,
        files: &[LoadedSource],
        timings: &mut CompileTimings,
    ) -> Result<Vec<Option<std::sync::Arc<RetainedSourceParse>>>, Vec<Diagnostic>> {
        let (positions, toolchain): (Vec<_>, Vec<_>) = files
            .iter()
            .enumerate()
            .filter(|(_, file)| {
                file.origin
                    .is_some_and(source_files::SourceOrigin::is_toolchain)
            })
            .unzip();
        let mut units = vec![None; files.len()];
        for (index, unit) in
            positions
                .into_iter()
                .zip(parsed_unit_table::ParsedUnitTable::parse_shared(
                    &self.parsed,
                    &toolchain,
                    timings,
                )?)
        {
            units[index] = Some(unit);
        }
        Ok(units)
    }

    /// Retain independent syntax for later use by another stage or package.
    pub fn parsed_units(
        &mut self,
        files: &[LoadedSource],
        timings: &mut CompileTimings,
    ) -> Result<Vec<std::sync::Arc<RetainedSourceParse>>, Vec<Diagnostic>> {
        parsed_unit_table::ParsedUnitTable::parse_shared(
            &self.parsed,
            &files.iter().collect::<Vec<_>>(),
            timings,
        )
    }
}

#[inline]
fn same_source(left: &std::sync::Arc<str>, right: &std::sync::Arc<str>) -> bool {
    std::sync::Arc::ptr_eq(left, right) || left == right
}

pub struct SourceInput(pub LoadedSources);

impl SourceInput {
    pub fn append(
        self,
        syntax: &mut SourceSyntax,
        timings: &mut CompileTimings,
    ) -> Result<ParsedSourceBatch, Vec<Diagnostic>> {
        let parsed = self.append_pages(
            std::sync::Arc::make_mut(&mut syntax.trees),
            Layout::Shared,
            timings,
        )?;
        Ok(syntax.retain_batch(parsed))
    }

    /// Parse while reusing any stored `SourceOrigin::Toolchain` parses across
    /// invocations and populating the store with newly parsed toolchain files.
    pub fn append_with_toolchain_store(
        self,
        syntax: &mut SourceSyntax,
        timings: &mut CompileTimings,
    ) -> Result<ParsedSourceBatch, Vec<Diagnostic>> {
        let files = self.0.sources.span_or_empty(self.0.batch);
        let mut requests: Vec<_> = files
            .iter()
            .enumerate()
            .filter(|(_, file)| {
                file.origin
                    .is_some_and(source_files::SourceOrigin::is_toolchain)
            })
            .map(|(slot, file)| toolchain_store::ParseRequest::new(slot, &file.source))
            .collect();
        if requests.is_empty() {
            return self.append(syntax, timings);
        }
        let mut units = vec![None; files.len()];
        toolchain_store::load_retained_parses(&mut requests, &mut units);
        requests.retain(|request| units[request.slot].is_none());
        if !requests.is_empty() {
            let inputs: LoadedSources = requests
                .iter()
                .enumerate()
                .map(|(offset, request)| LoadedSource {
                    source_id: source_text::SourceId(usize::MAX - offset),
                    ..files[request.slot].clone()
                })
                .collect();
            let parsed = SourceInput(inputs).into_parsed_units(timings)?;
            for (request, unit) in requests.iter().zip(parsed) {
                units[request.slot] = Some(std::sync::Arc::new(unit));
            }
            toolchain_store::store_retained_parses(&requests, &units);
        }
        self.append_reusing_arcs(syntax, timings, units)
    }

    pub fn append_reusing<'unit>(
        self,
        syntax: &mut SourceSyntax,
        timings: &mut CompileTimings,
        mut retained: impl FnMut(&LoadedSource) -> Option<&'unit RetainedSourceParse>,
    ) -> Result<ParsedSourceBatch, Vec<Diagnostic>> {
        let files = self.0.sources.span_or_empty(self.0.batch);
        let mut units: Vec<Option<ReusableUnit<'unit>>> = files
            .iter()
            .map(|file| {
                retained(file)
                    .and_then(|record| record.parsed_unit().ok())
                    .filter(|unit| same_source(&unit.source, &file.source))
                    .map(ReusableUnit::Borrowed)
            })
            .collect();
        let layout = if units.iter().any(Option::is_some) {
            Layout::Reuse(&mut units)
        } else {
            Layout::Shared
        };
        let parsed =
            self.append_pages(std::sync::Arc::make_mut(&mut syntax.trees), layout, timings)?;
        Ok(syntax.retain_batch(parsed))
    }

    /// Append a batch while deferring retained parses whose bytes match so
    /// their `SyntaxTrees` are only relocated when `core_store` / `base_store` miss.
    /// Non-retained `None` entries parse directly into shared pages.
    pub fn append_reusing_arcs(
        self,
        syntax: &mut SourceSyntax,
        timings: &mut CompileTimings,
        units: Vec<Option<std::sync::Arc<RetainedSourceParse>>>,
    ) -> Result<ParsedSourceBatch, Vec<Diagnostic>> {
        let files = self.0.sources.span_or_empty(self.0.batch);
        let is_deferrable =
            |file: &LoadedSource, unit: &Option<std::sync::Arc<RetainedSourceParse>>| {
                unit.as_ref().is_some_and(|arc| {
                    same_source(arc.source(), &file.source)
                        && (arc.summary().is_some() || arc.parsed_unit().is_ok())
                })
            };
        let has_deferrable = files
            .iter()
            .zip(&units)
            .any(|(file, unit)| is_deferrable(file, unit));
        if !has_deferrable {
            let parsed = self.append_reusing_arcs_eager(
                std::sync::Arc::make_mut(&mut syntax.trees),
                timings,
                units,
            )?;
            return Ok(syntax.retain_batch(parsed));
        }

        let mut ordered_summaries: Vec<Option<ParsedSourceSummary>> = vec![None; files.len()];
        let mut eager_indices: Vec<usize> = Vec::new();
        let mut eager_files: Vec<LoadedSource> = Vec::new();
        let mut eager_units: Vec<Option<std::sync::Arc<RetainedSourceParse>>> = Vec::new();
        for (index, (file, unit)) in files.iter().zip(units).enumerate() {
            if is_deferrable(file, &unit) {
                let arc = unit.expect("checked is_some_and above");
                ordered_summaries[index] = Some(syntax.retain_deferred(file, arc));
            } else {
                eager_indices.push(index);
                eager_files.push(file.clone());
                eager_units.push(unit);
            }
        }
        if !eager_files.is_empty() {
            let parsed = SourceInput(eager_files.into_iter().collect()).append_reusing_arcs_eager(
                std::sync::Arc::make_mut(&mut syntax.trees),
                timings,
                eager_units,
            )?;
            let batch = syntax.retain_batch(parsed);
            for (index, summary) in eager_indices
                .into_iter()
                .zip(batch.sources.span_or_empty(batch.batch).iter().cloned())
            {
                ordered_summaries[index] = Some(summary);
            }
        }
        Ok(ParsedSourceBatch::from_summaries(
            ordered_summaries
                .into_iter()
                .map(|summary| summary.expect("every source in the batch produced a summary"))
                .collect(),
        ))
    }

    pub(super) fn append_reusing_arcs_eager(
        self,
        trees: &mut SyntaxTrees,
        timings: &mut CompileTimings,
        units: Vec<Option<std::sync::Arc<RetainedSourceParse>>>,
    ) -> Result<ParsedSources, Vec<Diagnostic>> {
        enum EagerSlot {
            Owned(Box<ParsedUnit>),
            SharedIndex(usize),
            Fresh,
        }
        let files = self.0.sources.span_or_empty(self.0.batch);
        if files.len() > 1 && worker_budget::current_workers() > 1 {
            let to_decode: Vec<&RetainedSourceParse> = files
                .iter()
                .zip(&units)
                .filter_map(|(file, unit)| {
                    let arc = unit.as_ref()?;
                    (same_source(arc.source(), &file.source) && !arc.is_decoded())
                        .then_some(arc.as_ref())
                })
                .collect();
            if to_decode.len() > 1 {
                use worker_budget::prelude::*;
                worker_budget::within_budget(|| {
                    to_decode.par_iter().for_each(|unit| {
                        let _ = unit.parsed_unit();
                    });
                });
            }
        }
        let mut shared_keepalive: Vec<std::sync::Arc<RetainedSourceParse>> = Vec::new();
        let mut slots: Vec<EagerSlot> = Vec::with_capacity(files.len());
        for (file, unit) in files.iter().zip(units) {
            let slot = match unit {
                Some(arc) if same_source(arc.source(), &file.source) => {
                    match std::sync::Arc::try_unwrap(arc) {
                        Ok(owned) => match owned.into_parsed_unit() {
                            Ok(unit) => EagerSlot::Owned(Box::new(unit)),
                            Err(_) => EagerSlot::Fresh,
                        },
                        Err(shared) => {
                            if shared.parsed_unit().is_ok() {
                                let shared_index = shared_keepalive.len();
                                shared_keepalive.push(shared);
                                EagerSlot::SharedIndex(shared_index)
                            } else {
                                EagerSlot::Fresh
                            }
                        }
                    }
                }
                _ => EagerSlot::Fresh,
            };
            slots.push(slot);
        }
        let mut has_reusable = false;
        let mut reusable: Vec<Option<ReusableUnit<'_>>> = slots
            .into_iter()
            .map(|slot| match slot {
                EagerSlot::Owned(unit) => {
                    has_reusable = true;
                    Some(ReusableUnit::Owned(unit))
                }
                EagerSlot::SharedIndex(shared_index) => {
                    has_reusable = true;
                    Some(ReusableUnit::Borrowed(
                        shared_keepalive[shared_index]
                            .parsed_unit()
                            .expect("verified decoded above"),
                    ))
                }
                EagerSlot::Fresh => None,
            })
            .collect();
        let layout = if has_reusable {
            Layout::Reuse(&mut reusable)
        } else {
            Layout::Shared
        };
        self.append_pages(trees, layout, timings)
    }

    fn append_pages(
        self,
        syntax: &mut SyntaxTrees,
        layout: Layout<'_, '_>,
        timings: &mut CompileTimings,
    ) -> Result<ParsedSources, Vec<Diagnostic>> {
        let first_page = u32::try_from(syntax.page_count())
            .ok()
            .and_then(|count| count.checked_add(1))
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("syntax page identity overflow")
                        .with_refusal_kind(DriverRefusalKind::SourcePageOverflow),
                ]
            })?;
        let (pages, parsed) = self.parse_batch(first_page, layout, timings)?;
        for page in pages {
            syntax.adopt_page(page);
        }
        Ok(parsed)
    }

    /// Capture each file with the roots it owns, ready for later admission.
    pub fn into_parsed_units(
        self,
        timings: &mut CompileTimings,
    ) -> Result<Vec<RetainedSourceParse>, Vec<Diagnostic>> {
        let (pages, mut sources) = self.parse_batch(1, Layout::Independent, timings)?;
        let records = sources.sources.span_mut_or_empty(sources.batch);
        if records.len() != pages.len() {
            return Err(vec![
                Diagnostic::error("independent parse lost the page of a source")
                    .with_refusal_kind(DriverRefusalKind::ParsedSourceMismatch),
            ]);
        }
        Ok(pages
            .into_iter()
            .zip(records)
            .map(|(syntax, source)| {
                RetainedSourceParse::from_unit(ParsedUnit {
                    syntax,
                    source: source.source.clone(),
                    root_items: std::mem::take(&mut source.root_items),
                    import_root_range: source.import_root_range.clone(),
                })
            })
            .collect())
    }

    fn parse_batch(
        self,
        first_page: u32,
        layout: Layout<'_, '_>,
        timings: &mut CompileTimings,
    ) -> Result<(Vec<SyntaxTrees>, ParsedSources), Vec<Diagnostic>> {
        batch::parse(self.0, first_page, layout, timings)
    }
}

#[cfg(test)]
mod reused_sources;
#[cfg(test)]
mod tests;
