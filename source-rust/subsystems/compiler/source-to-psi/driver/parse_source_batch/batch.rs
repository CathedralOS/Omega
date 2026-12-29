// Lex and parse in capture order. The callback consumes a page before the
// next file is scanned. Discovery projects its headers and recycles the page.
// Admission assigns final coordinates and transfers the page into the forest.

use artifacts::compile_timings::{BoundaryCounts, CompileTimings, source as stages};
use diagnostics::{Diagnostic, DiagnosticStage, DriverRefusalKind};
use source_files::{LoadedSource, LoadedSources};
use source_text::SourcePosition;
use std::time::Instant;
use syntax_trees::{ParsedSource, SyntaxTrees};
use worker_budget::prelude::*;

pub(super) enum Layout {
    Shared,
    Independent,
    ParallelLanes,
    ParallelLanesDeclarationsOnly,
}

#[derive(Default)]
struct PageTimings {
    lex_us: u128,
    lex_files: u64,
    lex_bytes: u64,
    lex_tokens: u64,
    parse_us: u128,
    parse_files: u64,
    parse_tokens: u64,
    parse_nodes: u64,
}

impl PageTimings {
    fn merge(&mut self, other: &Self) {
        self.lex_us = self.lex_us.saturating_add(other.lex_us);
        self.lex_files = self.lex_files.saturating_add(other.lex_files);
        self.lex_bytes = self.lex_bytes.saturating_add(other.lex_bytes);
        self.lex_tokens = self.lex_tokens.saturating_add(other.lex_tokens);
        self.parse_us = self.parse_us.saturating_add(other.parse_us);
        self.parse_files = self.parse_files.saturating_add(other.parse_files);
        self.parse_tokens = self.parse_tokens.saturating_add(other.parse_tokens);
        self.parse_nodes = self.parse_nodes.saturating_add(other.parse_nodes);
    }

    fn scale_to_wall(&mut self, wall_us: u128) {
        let total_cpu = self.lex_us.saturating_add(self.parse_us);
        if total_cpu == 0 {
            return;
        }
        let lex_wall = wall_us.saturating_mul(self.lex_us) / total_cpu;
        let parse_wall = wall_us.saturating_sub(lex_wall);
        self.lex_us = if self.lex_files > 0 {
            lex_wall.max(1)
        } else {
            0
        };
        self.parse_us = if self.parse_files > 0 {
            parse_wall.max(1)
        } else {
            0
        };
    }

    fn record(self, timings: &mut CompileTimings) {
        if self.lex_files > 0 {
            timings.add_measurements_with_counts(
                stages::LEX_FILES,
                self.lex_us,
                self.lex_files,
                BoundaryCounts::new(self.lex_bytes, "bytes", self.lex_tokens, "tokens"),
            );
        }
        if self.parse_files > 0 {
            timings.add_measurements_with_counts(
                stages::PARSE_FILES,
                self.parse_us,
                self.parse_files,
                BoundaryCounts::new(
                    self.parse_tokens,
                    "tokens",
                    self.parse_nodes,
                    "syntax_nodes",
                ),
            );
        }
    }
}

#[derive(Default)]
struct WorkerScratch {
    tokens: tokens::TokenScratch,
    bitmask: source_lexer::NonTriviaBitmaskScratch,
    timings: PageTimings,
}

pub(super) fn for_each_page(
    mut loaded: LoadedSources,
    first_page: u32,
    layout: Layout,
    timings: &mut CompileTimings,
    mut consume: impl FnMut(&mut SyntaxTrees, Vec<ParsedSource>),
) -> Result<(), Vec<Diagnostic>> {
    let sources = loaded.sources.span_mut_or_empty(loaded.batch);
    let width = match layout {
        Layout::Shared | Layout::ParallelLanes | Layout::ParallelLanesDeclarationsOnly => {
            sources.len().max(1)
        }
        Layout::Independent => 1,
    };
    let page_count = sources.len().div_ceil(width);
    if first_page == 0
        || (page_count != 0
            && u32::try_from(page_count - 1)
                .ok()
                .and_then(|last| first_page.checked_add(last))
                .is_none())
    {
        return Err(vec![
            Diagnostic::error("parser exhausted its source-page directory")
                .with_refusal_kind(DriverRefusalKind::SourcePageOverflow),
        ]);
    }
    let mut scratch = WorkerScratch::default();
    let mut syntax = SyntaxTrees::default();
    let mut failure = None;
    for (index, files) in sources.chunks_mut(width).enumerate() {
        syntax.reset_retain_capacity_with_generation(files[0].source_id, first_page + index as u32);
        let mut parsed = Vec::with_capacity(files.len());
        match parse_page(
            files,
            &mut syntax,
            &mut scratch,
            timings.is_enabled(),
            false,
            &mut parsed,
        ) {
            None => consume(&mut syntax, parsed),
            Some((DiagnosticStage::Lexing, error)) => {
                // Lexical refusals outrank even an earlier page's parse failure.
                failure = Some((DiagnosticStage::Lexing, error));
                break;
            }
            Some(error) => {
                failure.get_or_insert(error);
            }
        }
    }
    scratch.timings.record(timings);
    if let Some((stage, error)) = failure {
        return Err(stage.attribute(vec![error]));
    }
    Ok(())
}

fn failure_priority(stage: DiagnosticStage, file_index: usize) -> (u8, usize) {
    let rank = match stage {
        DiagnosticStage::Lexing => 0,
        _ => 1,
    };
    (rank, file_index)
}

/// Lex and parse independent one-file-per-page batches in parallel across
/// worker lanes while keeping exact input order, per-lane recycled scratch,
/// and deterministic Lexical-before-Parsing earliest-file error precedence.
pub(super) fn map_independent_pages<T: Send>(
    mut loaded: LoadedSources,
    first_page: u32,
    timings: &mut CompileTimings,
    consume: impl Fn(&mut SyntaxTrees, ParsedSource) -> T + Sync,
) -> Result<Vec<T>, Vec<Diagnostic>> {
    let sources = loaded.sources.span_mut_or_empty(loaded.batch);
    let count = sources.len();
    if first_page == 0
        || (count != 0
            && u32::try_from(count - 1)
                .ok()
                .and_then(|last| first_page.checked_add(last))
                .is_none())
    {
        return Err(vec![
            Diagnostic::error("parser exhausted its source-page directory")
                .with_refusal_kind(DriverRefusalKind::SourcePageOverflow),
        ]);
    }
    if count == 0 {
        return Ok(Vec::new());
    }
    let workers = worker_budget::current_workers();
    if count < 4 || workers <= 1 {
        let mut results = Vec::with_capacity(count);
        for_each_page(
            loaded,
            first_page,
            Layout::Independent,
            timings,
            |syntax, mut parsed| {
                let file = parsed.pop().expect("one file per independent page");
                results.push(consume(syntax, file));
            },
        )?;
        return Ok(results);
    }

    // Cap parallel parse lanes so per-lane `SyntaxTrees` arenas stay bounded in
    // thread-local allocator segments while saturating multi-core throughput,
    // and balance files across lanes by descending byte length (LPT).
    let total_bytes: usize = sources.iter().map(|file| file.source.len()).sum();
    let byte_lanes = total_bytes.div_ceil(64 * 1024).max(1);
    let lane_count = workers.min(count).min(16).min(byte_lanes);
    if lane_count <= 1 {
        let mut results = Vec::with_capacity(count);
        for_each_page(
            loaded,
            first_page,
            Layout::Independent,
            timings,
            |syntax, mut parsed| {
                let file = parsed.pop().expect("one file per independent page");
                results.push(consume(syntax, file));
            },
        )?;
        return Ok(results);
    }
    let mut order: Vec<(usize, usize)> = sources
        .iter()
        .enumerate()
        .map(|(index, file)| (index, file.source.len()))
        .collect();
    order.sort_unstable_by(|left, right| right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0)));
    let mut lane_loads = vec![0usize; lane_count];
    let mut lane_indices: Vec<Vec<usize>> = (0..lane_count).map(|_| Vec::new()).collect();
    for (file_index, byte_len) in order {
        let best_lane = lane_loads
            .iter()
            .enumerate()
            .min_by_key(|&(_, load)| *load)
            .map_or(0, |(lane, _)| lane);
        lane_loads[best_lane] = lane_loads[best_lane].saturating_add(byte_len);
        lane_indices[best_lane].push(file_index);
    }
    let mut lanes: Vec<Vec<(usize, LoadedSource)>> = lane_indices
        .into_iter()
        .filter(|indices| !indices.is_empty())
        .map(|mut indices| {
            indices.sort_unstable();
            indices
                .into_iter()
                .map(|file_index| (file_index, std::mem::take(&mut sources[file_index])))
                .collect()
        })
        .collect();

    let timings_enabled = timings.is_enabled();
    let wall_start = timings_enabled.then(Instant::now);
    let lane_outputs: Vec<(
        Vec<(usize, T)>,
        Option<(DiagnosticStage, usize, Diagnostic)>,
        PageTimings,
    )> = lanes
        .par_iter_mut()
        .map(|lane| {
            let mut scratch = WorkerScratch::default();
            let mut syntax = SyntaxTrees::default();
            let mut outputs = Vec::with_capacity(lane.len());
            let mut failure: Option<(DiagnosticStage, usize, Diagnostic)> = None;
            let mut parsed = Vec::with_capacity(1);
            for (file_index, file) in lane.iter_mut() {
                if failure.is_some() {
                    // Already recorded a parse failure in this lane; lex-only
                    // subsequent files so an earlier or later lexical refusal
                    // still outranks parse failures across the batch.
                    let bytes = file.source.len() as u64;
                    let lex_start = timings_enabled.then(Instant::now);
                    let lexed = source_lexer::index_unit_non_trivia_bitmask_reusing(
                        &file.source,
                        &mut scratch.bitmask,
                    );
                    if let Some(start) = lex_start {
                        scratch.timings.lex_us += start.elapsed().as_micros();
                        scratch.timings.lex_files += 1;
                        scratch.timings.lex_bytes += bytes;
                    }
                    match lexed {
                        Ok(index) => {
                            if timings_enabled {
                                scratch.timings.lex_tokens += index.len() as u64;
                            }
                            index.recycle(&mut scratch.bitmask);
                        }
                        Err(error) => {
                            failure = Some((
                                DiagnosticStage::Lexing,
                                *file_index,
                                lex_error_diagnostic(file, error),
                            ));
                            break;
                        }
                    }
                    continue;
                }
                syntax.reset_retain_capacity_with_generation(
                    file.source_id,
                    first_page + *file_index as u32,
                );
                parsed.clear();
                match parse_page(
                    std::slice::from_mut(file),
                    &mut syntax,
                    &mut scratch,
                    timings_enabled,
                    false,
                    &mut parsed,
                ) {
                    None => {
                        let parsed_file = parsed.pop().expect("one file per independent page");
                        outputs.push((*file_index, consume(&mut syntax, parsed_file)));
                    }
                    Some((DiagnosticStage::Lexing, error)) => {
                        failure = Some((DiagnosticStage::Lexing, *file_index, error));
                        break;
                    }
                    Some((stage, error)) => {
                        failure = Some((stage, *file_index, error));
                    }
                }
            }
            (outputs, failure, scratch.timings)
        })
        .collect();

    let mut total_timings = PageTimings::default();
    let mut best_failure: Option<(DiagnosticStage, usize, Diagnostic)> = None;
    let mut ordered: Vec<Option<T>> = (0..count).map(|_| None).collect();
    for (outputs, lane_failure, lane_timings) in lane_outputs {
        total_timings.merge(&lane_timings);
        if let Some(candidate) = lane_failure {
            let replace = best_failure.as_ref().is_none_or(|current| {
                failure_priority(candidate.0, candidate.1) < failure_priority(current.0, current.1)
            });
            if replace {
                best_failure = Some(candidate);
            }
        }
        if best_failure.is_none() {
            for (file_index, value) in outputs {
                ordered[file_index] = Some(value);
            }
        }
    }
    if let Some(start) = wall_start {
        total_timings.scale_to_wall(start.elapsed().as_micros());
        total_timings.record(timings);
    }
    if let Some((stage, _, error)) = best_failure {
        return Err(stage.attribute(vec![error]));
    }
    Ok(ordered
        .into_iter()
        .map(|slot| slot.expect("all independent pages populated"))
        .collect())
}

/// Lex and parse files in parallel across up to 16 contiguous byte-balanced
/// lanes, emitting one shrunk `SyntaxTrees` page per lane instead of one page
/// per file while preserving exact input order and lexical-first error priority.
pub(super) fn parse_parallel_lanes(
    loaded: LoadedSources,
    first_page: u32,
    timings: &mut CompileTimings,
) -> Result<Vec<(SyntaxTrees, Vec<ParsedSource>)>, Vec<Diagnostic>> {
    parse_parallel_lanes_mode(loaded, first_page, timings, false)
}

pub(super) fn parse_parallel_lanes_declarations_only(
    loaded: LoadedSources,
    first_page: u32,
    timings: &mut CompileTimings,
) -> Result<Vec<(SyntaxTrees, Vec<ParsedSource>)>, Vec<Diagnostic>> {
    parse_parallel_lanes_mode(loaded, first_page, timings, true)
}

fn parse_parallel_lanes_mode(
    mut loaded: LoadedSources,
    first_page: u32,
    timings: &mut CompileTimings,
    declarations_only: bool,
) -> Result<Vec<(SyntaxTrees, Vec<ParsedSource>)>, Vec<Diagnostic>> {
    let sources = loaded.sources.span_mut_or_empty(loaded.batch);
    let count = sources.len();
    if count == 0 {
        return Ok(Vec::new());
    }
    let workers = worker_budget::current_workers();
    let total_bytes: usize = sources.iter().map(|file| file.source.len()).sum();
    let byte_lanes = total_bytes.div_ceil(64 * 1024).max(1);
    let lane_count = if count < 4 || workers <= 1 {
        1
    } else {
        workers.min(count).min(16).min(byte_lanes)
    };
    if first_page == 0
        || u32::try_from(lane_count - 1)
            .ok()
            .and_then(|last| first_page.checked_add(last))
            .is_none()
    {
        return Err(vec![
            Diagnostic::error("parser exhausted its source-page directory")
                .with_refusal_kind(DriverRefusalKind::SourcePageOverflow),
        ]);
    }

    if lane_count == 1 {
        let mut scratch = WorkerScratch::default();
        let mut syntax = SyntaxTrees::new_with_generation(sources[0].source_id, first_page);
        let mut parsed = Vec::with_capacity(count);
        let result = parse_page(
            sources,
            &mut syntax,
            &mut scratch,
            timings.is_enabled(),
            declarations_only,
            &mut parsed,
        );
        scratch.timings.record(timings);
        if let Some((stage, error)) = result {
            return Err(stage.attribute(vec![error]));
        }
        syntax.shrink_to_fit_exact();
        return Ok(vec![(syntax, parsed)]);
    }

    // Partition contiguously by cumulative byte weight so adopting lanes in
    // order keeps root declarations in exact input order.
    let mut lanes: Vec<(usize, Vec<LoadedSource>)> = Vec::with_capacity(lane_count);
    let mut cursor = 0usize;
    let mut remaining_bytes = total_bytes;
    for lane_index in 0..lane_count {
        let remaining_lanes = lane_count - lane_index;
        let remaining_files = count - cursor;
        if remaining_files == 0 {
            break;
        }
        let max_end = count - (remaining_lanes - 1);
        let target_bytes = remaining_bytes.div_ceil(remaining_lanes);
        let start = cursor;
        let mut lane_bytes = 0usize;
        while cursor < max_end {
            let file_bytes = sources[cursor].source.len();
            if cursor > start && lane_bytes + file_bytes > target_bytes && remaining_lanes > 1 {
                break;
            }
            lane_bytes += file_bytes;
            cursor += 1;
            if lane_bytes >= target_bytes && remaining_lanes > 1 {
                break;
            }
        }
        if lane_index + 1 == lane_count {
            cursor = count;
        }
        remaining_bytes = remaining_bytes.saturating_sub(lane_bytes);
        let mut lane_files = Vec::with_capacity(cursor - start);
        for slot in &mut sources[start..cursor] {
            lane_files.push(std::mem::take(slot));
        }
        lanes.push((start, lane_files));
    }

    let timings_enabled = timings.is_enabled();
    let wall_start = timings_enabled.then(Instant::now);
    let lane_outputs: Vec<(
        Option<(SyntaxTrees, Vec<ParsedSource>)>,
        Option<(DiagnosticStage, usize, Diagnostic)>,
        PageTimings,
    )> = lanes
        .par_iter_mut()
        .enumerate()
        .map(|(lane_index, (start_file_index, lane_files))| {
            let mut scratch = WorkerScratch::default();
            let generation = first_page + lane_index as u32;
            let mut syntax = SyntaxTrees::new_with_generation(lane_files[0].source_id, generation);
            let page_bytes: usize = lane_files.iter().map(|source| source.source.len()).sum();
            syntax.reserve_for_source_bytes(if declarations_only {
                page_bytes / 8
            } else {
                page_bytes
            });
            let mut parsed_sources = Vec::with_capacity(lane_files.len());
            let mut failure: Option<(DiagnosticStage, usize, Diagnostic)> = None;
            let token_scratch = &mut scratch.tokens;
            let bitmask_scratch = &mut scratch.bitmask;
            for (local_index, source) in lane_files.iter_mut().enumerate() {
                let global_index = *start_file_index + local_index;
                let bytes = source.source.len() as u64;
                let lex_start = timings_enabled.then(Instant::now);
                let lexed = source_lexer::index_unit_non_trivia_bitmask_reusing(
                    &source.source,
                    bitmask_scratch,
                );
                if let Some(start) = lex_start {
                    scratch.timings.lex_us += start.elapsed().as_micros();
                    scratch.timings.lex_files += 1;
                    scratch.timings.lex_bytes += bytes;
                }
                let mut index = match lexed {
                    Ok(index) => index,
                    Err(error) => {
                        failure = Some((
                            DiagnosticStage::Lexing,
                            global_index,
                            lex_error_diagnostic(source, error),
                        ));
                        break;
                    }
                };
                let token_count = index.len() as u64;
                if timings_enabled {
                    scratch.timings.lex_tokens += token_count;
                }
                if failure.is_none() {
                    let measurement = timings_enabled
                        .then(|| (syntax.syntax_node_count() as u64, Instant::now()));
                    let tokens = source_lexer::structural_tokens(&mut index, token_scratch);
                    let path =
                        std::mem::replace(&mut source.path, Box::from(std::path::Path::new("")));
                    let parsed = if declarations_only {
                        source_parser::parse_structural_tokens_declarations_only(
                            &mut syntax,
                            source.source_id,
                            source.source.clone(),
                            &tokens,
                            index.structure(),
                        )
                    } else {
                        source_parser::parse_structural_tokens(
                            &mut syntax,
                            source.source_id,
                            source.source.clone(),
                            &tokens,
                            index.structure(),
                        )
                    };
                    if let Some((before, start)) = measurement {
                        scratch.timings.parse_us += start.elapsed().as_micros();
                        scratch.timings.parse_files += 1;
                        scratch.timings.parse_tokens += token_count;
                        if parsed.is_ok() {
                            scratch.timings.parse_nodes +=
                                (syntax.syntax_node_count() as u64).saturating_sub(before);
                        }
                    }
                    tokens.recycle(token_scratch);
                    match parsed {
                        Ok(root_items) => {
                            parsed_sources.push(ParsedSource {
                                source_id: source.source_id,
                                path,
                                source: source.source.clone(),
                                origin: source.origin,
                                root_items: root_items.items,
                                import_root_range: root_items.import_range,
                                scope: source.scope,
                            });
                        }
                        Err(error) => {
                            let position =
                                SourcePosition::of(&source.source, error.source_span.span.start);
                            failure = Some((
                                DiagnosticStage::Parsing,
                                global_index,
                                Diagnostic::error(diagnostics::located_message(
                                    &path,
                                    position,
                                    &error.message,
                                ))
                                .with_source_span(error.source_span)
                                .with_refusal_kind(error.kind),
                            ));
                        }
                    }
                }
                index.recycle(bitmask_scratch);
            }
            let output = if failure.is_none() {
                syntax.shrink_to_fit_exact();
                Some((syntax, parsed_sources))
            } else {
                None
            };
            (output, failure, scratch.timings)
        })
        .collect();

    let mut total_timings = PageTimings::default();
    let mut best_failure: Option<(DiagnosticStage, usize, Diagnostic)> = None;
    let mut pages = Vec::with_capacity(lane_outputs.len());
    for (output, lane_failure, lane_timings) in lane_outputs {
        total_timings.merge(&lane_timings);
        if let Some(candidate) = lane_failure {
            let replace = best_failure.as_ref().is_none_or(|current| {
                failure_priority(candidate.0, candidate.1) < failure_priority(current.0, current.1)
            });
            if replace {
                best_failure = Some(candidate);
            }
        }
        if best_failure.is_none()
            && let Some(page) = output
        {
            pages.push(page);
        }
    }
    if let Some(start) = wall_start {
        total_timings.scale_to_wall(start.elapsed().as_micros());
        total_timings.record(timings);
    }
    if let Some((stage, _, error)) = best_failure {
        return Err(stage.attribute(vec![error]));
    }
    Ok(pages)
}

#[cold]
#[inline(never)]
fn lex_error_diagnostic(source: &LoadedSource, error: source_lexer::LexError) -> Diagnostic {
    let position = SourcePosition::of(&source.source, error.span.start);
    Diagnostic::error(diagnostics::located_message(
        &source.path,
        position,
        &error.message,
    ))
    .with_refusal_kind(error.kind)
}

fn parse_page(
    sources: &mut [LoadedSource],
    syntax: &mut SyntaxTrees,
    worker: &mut WorkerScratch,
    timings_enabled: bool,
    declarations_only: bool,
    parsed_sources: &mut Vec<ParsedSource>,
) -> Option<(DiagnosticStage, Diagnostic)> {
    let page_bytes: usize = sources.iter().map(|source| source.source.len()).sum();
    syntax.reserve_for_source_bytes(if declarations_only {
        page_bytes / 8
    } else {
        page_bytes
    });
    let mut failure = None;
    let scratch = &mut worker.tokens;
    let bitmask_scratch = &mut worker.bitmask;
    // Keep lexical refusals ahead of parse failures across the whole batch.
    for source in sources {
        let bytes = source.source.len() as u64;
        let lex_start = timings_enabled.then(Instant::now);
        let lexed =
            source_lexer::index_unit_non_trivia_bitmask_reusing(&source.source, bitmask_scratch);
        if let Some(start) = lex_start {
            worker.timings.lex_us += start.elapsed().as_micros();
            worker.timings.lex_files += 1;
            worker.timings.lex_bytes += bytes;
        }
        let mut index = match lexed {
            Ok(index) => index,
            Err(error) => {
                failure = Some((DiagnosticStage::Lexing, lex_error_diagnostic(source, error)));
                break;
            }
        };
        let token_count = index.len() as u64;
        if timings_enabled {
            worker.timings.lex_tokens += token_count;
        }
        if failure.is_none() {
            let measurement =
                timings_enabled.then(|| (syntax.syntax_node_count() as u64, Instant::now()));
            let tokens = source_lexer::structural_tokens(&mut index, scratch);
            let path = std::mem::replace(&mut source.path, Box::from(std::path::Path::new("")));
            let parsed = if declarations_only {
                source_parser::parse_structural_tokens_declarations_only(
                    syntax,
                    source.source_id,
                    source.source.clone(),
                    &tokens,
                    index.structure(),
                )
            } else {
                source_parser::parse_structural_tokens(
                    syntax,
                    source.source_id,
                    source.source.clone(),
                    &tokens,
                    index.structure(),
                )
            };
            if let Some((before, start)) = measurement {
                worker.timings.parse_us += start.elapsed().as_micros();
                worker.timings.parse_files += 1;
                worker.timings.parse_tokens += token_count;
                if parsed.is_ok() {
                    worker.timings.parse_nodes +=
                        (syntax.syntax_node_count() as u64).saturating_sub(before);
                }
            }
            tokens.recycle(scratch);
            match parsed {
                Ok(root_items) => {
                    parsed_sources.push(ParsedSource {
                        source_id: source.source_id,
                        path,
                        source: source.source.clone(),
                        origin: source.origin,
                        root_items: root_items.items,
                        import_root_range: root_items.import_range,
                        scope: source.scope,
                    });
                }
                Err(error) => {
                    let position = SourcePosition::of(&source.source, error.source_span.span.start);
                    failure = Some((
                        DiagnosticStage::Parsing,
                        error.with_location(path, position).into_diagnostic(),
                    ));
                }
            }
        }
        index.recycle(bitmask_scratch);
    }
    failure
}
