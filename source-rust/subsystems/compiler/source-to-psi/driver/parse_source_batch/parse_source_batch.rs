// Discovery keeps the source slab and parser-issued headers. Each invocation
// shares those headers across dependency openings without sharing source IDs.
// Once a stage requests bodies, parse the selected slabs under that stage's
// coordinates. The parser and diagnostic precedence are common to both uses.
//
// This module owns lexing, parsing, canonical source order and import usage.
// Resolution, typing and Build execution belong to their downstream stages.

mod batch;
mod import_advisories;
mod parsed_files;
mod parsed_unit_table;
mod toolchain_store;
pub use import_advisories::FileImportAdvisories;
pub(crate) use parsed_files::syntax_uses_floats;
pub use parsed_files::{
    DeclarationHeader, DeclarationKind, ParsedSourceBatch, ParsedSourceSummary,
    RetainedSourceParse, SourceImport, SourceImportTarget, SourceItems, SourceSyntax,
};
pub(crate) use toolchain_store::clear_in_process_parses;

use artifacts::compile_timings::CompileTimings;
use batch::Layout;
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_files::{LoadedSource, LoadedSources};
use syntax_trees::{ParsedSources, SyntaxTrees};

/// Admitted file identities and their immutable parser output for one compilation.
#[derive(Default)]
pub struct CompilationSources {
    pub admission: crate::source_inputs::SourceCatalogue, // Forked per dependency opening so each branch gets an isolated source-ID prefix.
    parsed: std::sync::Arc<std::sync::RwLock<parsed_unit_table::ParsedUnitTable>>, // Shares discovery facts across forks.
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
        self.admission = Default::default();
        self.parsed
            .write()
            .unwrap_or_else(|error| error.into_inner())
            .clear();
    }

    /// Drop admitted source coordinates and uniquely-owned parsed units in parallel.
    pub fn parallel_drop(self) {
        drop(self);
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

    /// Retain file headers for later use by another stage or package.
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
fn same_source(left: &source_files::SlabStr, right: &source_files::SlabStr) -> bool {
    source_files::SlabStr::ptr_eq(left, right) || left == right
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

    /// Parse while reusing any retained `SourceOrigin::Toolchain` parses in
    /// this process and recording newly parsed toolchain files in memory.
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
        // A batch of user files has the same discovery lifetime as a mixed
        // batch. Only matching toolchain files consult the shared store.
        let mut units = vec![None; files.len()];
        if !requests.is_empty() {
            toolchain_store::load_retained_parses(&mut requests, &mut units);
        }
        if !requests.is_empty() {
            let inputs: LoadedSources = requests
                .iter()
                .map(|request| files[request.slot].clone())
                .collect();
            let parsed = SourceInput(inputs).into_parsed_units(timings)?;
            for (request, unit) in requests.iter().zip(parsed) {
                units[request.slot] = Some(std::sync::Arc::new(unit));
            }
            toolchain_store::store_retained_parses(&requests, &units);
        }
        self.append_reusing_arcs(syntax, timings, units)
    }

    /// Defer exact discovery hits and discover missing files in capture order.
    /// Publish no summaries until every file has parsed successfully.
    pub fn append_reusing_arcs(
        self,
        syntax: &mut SourceSyntax,
        timings: &mut CompileTimings,
        mut units: Vec<Option<std::sync::Arc<RetainedSourceParse>>>,
    ) -> Result<ParsedSourceBatch, Vec<Diagnostic>> {
        let files = self.0.sources.span_or_empty(self.0.batch);
        if files.len() != units.len() {
            return Err(vec![
                Diagnostic::error("source discovery lost a file")
                    .with_refusal_kind(DriverRefusalKind::ParsedSourceMismatch),
            ]);
        }
        let mut missing = Vec::new();
        for (position, (file, unit)) in files.iter().zip(&units).enumerate() {
            if !unit
                .as_ref()
                .is_some_and(|record| same_source(record.source(), &file.source))
            {
                missing.push(position);
            }
        }
        if !missing.is_empty() {
            let fresh = SourceInput(
                missing
                    .iter()
                    .map(|&position| files[position].clone())
                    .collect(),
            )
            .into_parsed_units(timings)?;
            for (position, unit) in missing.into_iter().zip(fresh) {
                units[position] = Some(std::sync::Arc::new(unit));
            }
        }
        let summaries = files
            .iter()
            .zip(units)
            .map(|(file, unit)| {
                syntax.retain_deferred(file, unit.expect("all discovery slots filled"))
            })
            .collect();
        Ok(ParsedSourceBatch::from_summaries(summaries))
    }

    fn append_pages(
        self,
        syntax: &mut SyntaxTrees,
        layout: Layout,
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
        // Stage the new pages together so a refusal cannot partially append
        // the batch. Only the page descriptors and root handles move on success.
        let mut staged: Option<SyntaxTrees> = None;
        let mut records = Vec::with_capacity(self.0.sources.span_or_empty(self.0.batch).len());
        match layout {
            Layout::Independent => {
                let pages =
                    batch::map_independent_pages(self.0, first_page, timings, |page, file| {
                        page.shrink_to_fit_exact();
                        (std::mem::take(page), file)
                    })?;
                for (incoming, file) in pages {
                    if let Some(forest) = &mut staged {
                        forest.adopt_page(incoming);
                    } else {
                        staged = Some(incoming);
                    }
                    records.push(file);
                }
            }
            Layout::ParallelLanes => {
                let pages = batch::parse_parallel_lanes(self.0, first_page, timings)?;
                for (incoming, files) in pages {
                    if let Some(forest) = &mut staged {
                        forest.adopt_page(incoming);
                    } else {
                        staged = Some(incoming);
                    }
                    records.extend(files);
                }
            }
            Layout::ParallelLanesDeclarationsOnly => {
                let pages =
                    batch::parse_parallel_lanes_declarations_only(self.0, first_page, timings)?;
                for (incoming, files) in pages {
                    if let Some(forest) = &mut staged {
                        forest.adopt_page(incoming);
                    } else {
                        staged = Some(incoming);
                    }
                    records.extend(files);
                }
            }
            Layout::Shared => {
                batch::for_each_page(self.0, first_page, layout, timings, |page, files| {
                    page.shrink_to_fit_exact();
                    let incoming = std::mem::take(page);
                    if let Some(forest) = &mut staged {
                        forest.adopt_page(incoming);
                    } else {
                        staged = Some(incoming);
                    }
                    records.extend(files);
                })?;
            }
        }
        if let Some(forest) = staged {
            syntax.adopt_page(forest);
        }
        let mut sources = arena::Arena::with_capacity(records.len());
        let batch = sources.insert_many(records);
        Ok(ParsedSources { sources, batch })
    }

    /// Each discovery page has private coordinates. Retain only file-local
    /// spans and exact names so its scratch can be reset for the next source.
    pub fn into_parsed_units(
        mut self,
        timings: &mut CompileTimings,
    ) -> Result<Vec<RetainedSourceParse>, Vec<Diagnostic>> {
        let files = self.0.sources.span_mut_or_empty(self.0.batch);
        // No source ID escapes the projection. A compact ID keeps authored
        // identifiers inline even for files discovered before admission.
        for file in files.iter_mut() {
            file.source_id = source_text::SourceId(1);
        }
        batch::map_independent_pages(self.0, 1, timings, |syntax, file| {
            RetainedSourceParse::project(syntax, &file)
        })
    }
}

pub use source_syntax::ScannedUseImport;

thread_local! {
    static SCAN_SCRATCH: std::cell::RefCell<tokens::TokenScratch> =
        std::cell::RefCell::new(tokens::TokenScratch::default());
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = SCAN_SCRATCH.try_with(|cell| {
        if let Ok(mut scratch) = cell.try_borrow_mut() {
            *scratch = tokens::TokenScratch::default();
        }
    });
}

/// Scan top-level `use` imports from source text with thread-local lexer
/// scratch, returning `false` when lexical scanning cannot read the file.
pub fn scan_use_imports(text: &str, imports: &mut Vec<ScannedUseImport>) -> bool {
    SCAN_SCRATCH.with(|cell| {
        let mut scratch = cell.borrow_mut();
        source_syntax::scan_use_imports_reusing(text, &mut scratch, imports)
    })
}

#[cfg(test)]
mod reused_sources;
#[cfg(test)]
mod tests;
