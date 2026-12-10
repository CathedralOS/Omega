//! Parse captured files into an invocation's source forest. Fresh and retained
//! files enter the same ordered batch before any pages are appended.

mod batch;
mod import_advisories;
mod parsed_files;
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
    pub admission: crate::source_inputs::SourceCatalogue,
    parsed: std::collections::HashMap<std::path::PathBuf, std::sync::Arc<RetainedSourceParse>>,
}

impl CompilationSources {
    /// Drop cached per-file syntax trees once assembled into `AssembledSyntax`.
    pub fn clear_parsed(&mut self) {
        self.parsed.clear();
        self.parsed.shrink_to_fit();
    }

    pub fn retain_parse(
        &mut self,
        path: &std::path::Path,
        unit: &std::sync::Arc<RetainedSourceParse>,
    ) {
        self.parsed.insert(path.to_owned(), unit.clone());
    }

    /// Look up an already-cached parse for `path` without populating the cache.
    pub fn lookup_cached_parse(
        &self,
        path: &std::path::Path,
        expected_source: &str,
    ) -> Option<std::sync::Arc<RetainedSourceParse>> {
        self.parsed
            .get(path)
            .filter(|unit| unit.source().as_ref() == expected_source)
            .cloned()
    }

    /// Remove and return a cached parse for `path` when its bytes match `expected_source`,
    /// enabling zero-copy in-place relocation when the caller is the sole owner.
    pub fn take_parse(
        &mut self,
        path: &std::path::Path,
        expected_source: &str,
    ) -> Option<std::sync::Arc<RetainedSourceParse>> {
        let matches = self
            .parsed
            .get(path)
            .is_some_and(|unit| unit.source().as_ref() == expected_source);
        if matches {
            self.parsed.remove(path)
        } else {
            None
        }
    }

    /// Resolve retained parses for `SourceOrigin::Toolchain` files (reusing or populating
    /// the toolchain parse store) while leaving non-toolchain slots as `None` so callers
    /// can move uniquely owned units or parse fresh user files directly into shared pages.
    pub fn toolchain_parsed_units(
        &mut self,
        files: &[LoadedSource],
        timings: &mut CompileTimings,
    ) -> Result<Vec<Option<std::sync::Arc<RetainedSourceParse>>>, Vec<Diagnostic>> {
        let mut units: Vec<Option<std::sync::Arc<RetainedSourceParse>>> = files
            .iter()
            .map(|file| {
                if file
                    .origin
                    .is_some_and(source_files::SourceOrigin::is_toolchain)
                {
                    self.parsed
                        .get(&file.path)
                        .filter(|unit| {
                            std::sync::Arc::ptr_eq(unit.source(), &file.source)
                                || unit.source() == &file.source
                        })
                        .cloned()
                } else {
                    None
                }
            })
            .collect();
        let lookup_requests: Vec<(usize, Option<source_files::SourceOrigin>, &str)> = files
            .iter()
            .enumerate()
            .filter(|(i, file)| {
                units[*i].is_none()
                    && file
                        .origin
                        .is_some_and(source_files::SourceOrigin::is_toolchain)
            })
            .map(|(i, file)| (i, file.origin, file.source.as_ref()))
            .collect();
        if !lookup_requests.is_empty() {
            toolchain_store::load_retained_parses(&lookup_requests, &mut units);
            for &(i, _, _) in &lookup_requests {
                if let Some(unit) = &units[i] {
                    self.parsed
                        .insert(files[i].path.clone(), std::sync::Arc::clone(unit));
                }
            }
        }
        let missing: Vec<usize> = files
            .iter()
            .enumerate()
            .filter_map(|(i, file)| {
                (units[i].is_none()
                    && file
                        .origin
                        .is_some_and(source_files::SourceOrigin::is_toolchain))
                .then_some(i)
            })
            .collect();
        if !missing.is_empty() {
            let inputs = missing
                .iter()
                .map(|&i| LoadedSource {
                    source_id: source_text::SourceId(usize::MAX - i),
                    ..files[i].clone()
                })
                .collect();
            let parsed_missing: Vec<(usize, std::sync::Arc<RetainedSourceParse>)> = missing
                .into_iter()
                .zip(SourceInput(inputs).into_parsed_units(timings)?)
                .map(|(i, unit)| (i, std::sync::Arc::new(unit)))
                .collect();
            let to_store: Vec<(
                Option<source_files::SourceOrigin>,
                &str,
                &std::sync::Arc<RetainedSourceParse>,
            )> = parsed_missing
                .iter()
                .map(|(i, unit)| (files[*i].origin, files[*i].source.as_ref(), unit))
                .collect();
            toolchain_store::store_retained_parses(&to_store);
            for (i, unit) in parsed_missing {
                self.parsed.insert(files[i].path.clone(), unit.clone());
                units[i] = Some(unit);
            }
        }
        Ok(units)
    }

    /// Different stages supply their own origins, roots and bindings. Only a
    /// file's syntax can move between them on the strength of identical bytes.
    pub fn parsed_units(
        &mut self,
        files: &[LoadedSource],
        timings: &mut CompileTimings,
    ) -> Result<Vec<std::sync::Arc<RetainedSourceParse>>, Vec<Diagnostic>> {
        let mut units: Vec<_> = files
            .iter()
            .map(|file| {
                self.parsed
                    .get(&file.path)
                    .filter(|unit| unit.source() == &file.source)
                    .cloned()
            })
            .collect();
        let lookup_requests: Vec<(usize, Option<source_files::SourceOrigin>, &str)> = files
            .iter()
            .enumerate()
            .map(|(i, file)| (i, file.origin, file.source.as_ref()))
            .collect();
        toolchain_store::load_retained_parses(&lookup_requests, &mut units);
        let missing: Vec<_> = units
            .iter()
            .enumerate()
            .filter_map(|(i, unit)| unit.is_none().then_some(i))
            .collect();
        if !missing.is_empty() {
            let inputs = missing
                .iter()
                .map(|&i| LoadedSource {
                    source_id: source_text::SourceId(usize::MAX - i),
                    ..files[i].clone()
                })
                .collect();
            let parsed_missing: Vec<(usize, std::sync::Arc<RetainedSourceParse>)> = missing
                .into_iter()
                .zip(SourceInput(inputs).into_parsed_units(timings)?)
                .map(|(i, unit)| (i, std::sync::Arc::new(unit)))
                .collect();
            let to_store: Vec<(
                Option<source_files::SourceOrigin>,
                &str,
                &std::sync::Arc<RetainedSourceParse>,
            )> = parsed_missing
                .iter()
                .map(|(i, unit)| (files[*i].origin, files[*i].source.as_ref(), unit))
                .collect();
            toolchain_store::store_retained_parses(&to_store);
            for (i, unit) in parsed_missing {
                self.parsed.insert(files[i].path.clone(), unit.clone());
                units[i] = Some(unit);
            }
        }
        Ok(units
            .into_iter()
            .map(|unit| unit.expect("each source has its parsed unit"))
            .collect())
    }
}

pub struct SourceInput(pub LoadedSources);

impl SourceInput {
    pub fn append(
        self,
        syntax: &mut SourceSyntax,
        timings: &mut CompileTimings,
    ) -> Result<ParsedSourceBatch, Vec<Diagnostic>> {
        let parsed = self.append_pages(&mut syntax.trees, Layout::Shared, timings)?;
        Ok(syntax.retain_batch(parsed))
    }

    /// Parse while reusing any stored `SourceOrigin::Toolchain` parses across
    /// invocations and populating the store with newly parsed toolchain files.
    pub fn append_with_toolchain_store(
        self,
        syntax: &mut SourceSyntax,
        timings: &mut CompileTimings,
    ) -> Result<ParsedSourceBatch, Vec<Diagnostic>> {
        let toolchain_positions: Vec<usize> = {
            let files = self.0.sources.span_or_empty(self.0.batch);
            files
                .iter()
                .enumerate()
                .filter_map(|(index, file)| {
                    file.origin
                        .is_some_and(source_files::SourceOrigin::is_toolchain)
                        .then_some(index)
                })
                .collect()
        };
        if toolchain_positions.is_empty() {
            return self.append(syntax, timings);
        }
        let mut units: Vec<Option<std::sync::Arc<RetainedSourceParse>>> = {
            let files = self.0.sources.span_or_empty(self.0.batch);
            let mut slots = vec![None; files.len()];
            let requests: Vec<(usize, Option<source_files::SourceOrigin>, &str)> = files
                .iter()
                .enumerate()
                .map(|(index, file)| (index, file.origin, file.source.as_ref()))
                .collect();
            toolchain_store::load_retained_parses(&requests, &mut slots);
            slots
        };
        let missing_toolchain: Vec<usize> = toolchain_positions
            .into_iter()
            .filter(|&index| units[index].is_none())
            .collect();
        if !missing_toolchain.is_empty() {
            let inputs: LoadedSources = {
                let files = self.0.sources.span_or_empty(self.0.batch);
                missing_toolchain
                    .iter()
                    .enumerate()
                    .map(|(offset, &index)| LoadedSource {
                        source_id: source_text::SourceId(usize::MAX - offset),
                        ..files[index].clone()
                    })
                    .collect()
            };
            let parsed: Vec<(usize, std::sync::Arc<RetainedSourceParse>)> = missing_toolchain
                .into_iter()
                .zip(SourceInput(inputs).into_parsed_units(timings)?)
                .map(|(index, unit)| (index, std::sync::Arc::new(unit)))
                .collect();
            {
                let files = self.0.sources.span_or_empty(self.0.batch);
                let to_store: Vec<(
                    Option<source_files::SourceOrigin>,
                    &str,
                    &std::sync::Arc<RetainedSourceParse>,
                )> = parsed
                    .iter()
                    .map(|(index, unit)| {
                        (files[*index].origin, files[*index].source.as_ref(), unit)
                    })
                    .collect();
                toolchain_store::store_retained_parses(&to_store);
            }
            for (index, unit) in parsed {
                units[index] = Some(unit);
            }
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
                    .filter(|unit| unit.source == file.source)
                    .map(ReusableUnit::Borrowed)
            })
            .collect();
        let layout = if units.iter().any(Option::is_some) {
            Layout::Reuse(&mut units)
        } else {
            Layout::Shared
        };
        let parsed = self.append_pages(&mut syntax.trees, layout, timings)?;
        Ok(syntax.retain_batch(parsed))
    }

    /// Append a batch while deferring `SourceOrigin::Toolchain` retained parses so
    /// their `SyntaxTrees` are only relocated when `core_store` / `base_store` miss.
    /// Non-toolchain retained `Arc`s relocate in place when uniquely owned; `None`
    /// entries parse directly into shared pages.
    pub fn append_reusing_arcs(
        self,
        syntax: &mut SourceSyntax,
        timings: &mut CompileTimings,
        units: Vec<Option<std::sync::Arc<RetainedSourceParse>>>,
    ) -> Result<ParsedSourceBatch, Vec<Diagnostic>> {
        let files = self.0.sources.span_or_empty(self.0.batch);
        let has_deferrable = files.iter().zip(&units).any(|(file, unit)| {
            file.origin
                .is_some_and(source_files::SourceOrigin::is_toolchain)
                && unit
                    .as_ref()
                    .is_some_and(|arc| arc.source() == &file.source)
        });
        if !has_deferrable {
            let parsed = self.append_reusing_arcs_eager(&mut syntax.trees, timings, units)?;
            return Ok(syntax.retain_batch(parsed));
        }

        let mut ordered_summaries: Vec<Option<ParsedSourceSummary>> = vec![None; files.len()];
        let mut eager_indices: Vec<usize> = Vec::new();
        let mut eager_files: Vec<LoadedSource> = Vec::new();
        let mut eager_units: Vec<Option<std::sync::Arc<RetainedSourceParse>>> = Vec::new();
        for (index, (file, unit)) in files.iter().zip(units).enumerate() {
            if file
                .origin
                .is_some_and(source_files::SourceOrigin::is_toolchain)
                && unit
                    .as_ref()
                    .is_some_and(|arc| arc.source() == &file.source)
            {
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
                &mut syntax.trees,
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
        enum Slot {
            Owned(Box<ParsedUnit>),
            Shared(std::sync::Arc<RetainedSourceParse>),
            Fresh,
        }
        let files = self.0.sources.span_or_empty(self.0.batch);
        let mut slots: Vec<Slot> = files
            .iter()
            .zip(units)
            .map(|(file, unit)| match unit {
                Some(arc) if arc.source() == &file.source => {
                    match std::sync::Arc::try_unwrap(arc) {
                        Ok(owned) => match owned.into_parsed_unit() {
                            Ok(unit) => Slot::Owned(Box::new(unit)),
                            Err(_) => Slot::Fresh,
                        },
                        Err(shared) => {
                            if shared.parsed_unit().is_ok() {
                                Slot::Shared(shared)
                            } else {
                                Slot::Fresh
                            }
                        }
                    }
                }
                _ => Slot::Fresh,
            })
            .collect();
        let mut shared_keepalive: Vec<std::sync::Arc<RetainedSourceParse>> = Vec::new();
        let mut owned_slots: Vec<Option<Box<ParsedUnit>>> = Vec::with_capacity(slots.len());
        let mut shared_indices: Vec<Option<usize>> = Vec::with_capacity(slots.len());
        for slot in slots.drain(..) {
            match slot {
                Slot::Owned(unit) => {
                    owned_slots.push(Some(unit));
                    shared_indices.push(None);
                }
                Slot::Shared(arc) => {
                    let idx = shared_keepalive.len();
                    shared_keepalive.push(arc);
                    owned_slots.push(None);
                    shared_indices.push(Some(idx));
                }
                Slot::Fresh => {
                    owned_slots.push(None);
                    shared_indices.push(None);
                }
            }
        }
        let mut reusable: Vec<Option<ReusableUnit<'_>>> = owned_slots
            .into_iter()
            .zip(shared_indices)
            .map(|(owned, shared_idx)| match (owned, shared_idx) {
                (Some(unit), _) => Some(ReusableUnit::Owned(unit)),
                (None, Some(idx)) => Some(ReusableUnit::Borrowed(
                    shared_keepalive[idx]
                        .parsed_unit()
                        .expect("verified decoded above"),
                )),
                (None, None) => None,
            })
            .collect();
        let layout = if reusable.iter().any(Option::is_some) {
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
