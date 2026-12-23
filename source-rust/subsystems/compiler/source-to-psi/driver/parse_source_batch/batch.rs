// Executes stages 00 (lex) and 01 (parse) across worker-budgeted pages, mixing fresh parses and relocated retained units in input order.

use arena::Arena;
use artifacts::compile_timings::{BoundaryCounts, CompileTimings, source as stages};
use diagnostics::{Diagnostic, DiagnosticStage, DriverRefusalKind};
use source_files::LoadedSource;
use source_files::LoadedSources;
use source_text::SourcePosition;
use std::time::Instant;
use syntax_trees::{ParsedSource, ParsedSources, ParsedUnit, SyntaxTrees};
use worker_budget::prelude::*;

pub(super) enum ReusableUnit<'a> {
    Borrowed(&'a ParsedUnit),
    Owned(Box<ParsedUnit>),
}

pub(super) enum Layout<'slice, 'unit> {
    Shared,      // Pack fresh files onto shared worker-sized pages.
    Independent, // One page per file so each unit can be cached and relocated later.
    Reuse(&'slice mut [Option<ReusableUnit<'unit>>]), // Mix relocated retained units (one page each) with shared fresh pages.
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

// Ordered by precedence. Reuse is a parsing failure, but a fresh parse
// failure takes priority even when it occurs on a later page.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum PageErrorKind {
    Lexical,
    Parse,
    Reuse,
}

#[derive(Default)]
struct ParsedPageSources {
    sources: Vec<ParsedSource>,
    error: Option<(PageErrorKind, Diagnostic)>,
    timings: PageTimings,
}

pub(super) fn parse(
    mut loaded: LoadedSources,
    first_page: u32,
    mut layout: Layout<'_, '_>,
    timings: &mut CompileTimings,
) -> Result<(Vec<SyntaxTrees>, ParsedSources), Vec<Diagnostic>> {
    let timings_enabled = timings.is_enabled();
    let sources = loaded.sources.span_mut_or_empty(loaded.batch);
    let count = sources.len();
    let page_ends = page_ends(count, &layout);
    let page_count = page_ends.len();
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
    #[derive(Default)]
    struct WorkerScratch {
        tokens: tokens::TokenScratch,
        bitmask: source_lexer::NonTriviaBitmaskScratch,
        ends: Vec<u32>,
    }
    let restore_or_parse = |page_index: usize,
                            reused: Option<ReusableUnit<'_>>,
                            sources: &mut [LoadedSource],
                            worker: &mut WorkerScratch|
     -> (SyntaxTrees, ParsedPageSources) {
        if let Some(unit) = reused {
            let [file] = sources else {
                unreachable!("a retained file owns one page")
            };
            let mut page = ParsedPageSources::default();
            let (import_root_range, relocated) = match unit {
                ReusableUnit::Owned(unit) => {
                    let import_root_range = unit.import_root_range.clone();
                    let relocated =
                        (*unit).into_coordinates(file.source_id, first_page + page_index as u32);
                    (import_root_range, relocated)
                }
                ReusableUnit::Borrowed(unit) => {
                    let import_root_range = unit.import_root_range.clone();
                    let relocated =
                        unit.at_coordinates(file.source_id, first_page + page_index as u32);
                    (import_root_range, relocated)
                }
            };
            match relocated {
                Ok((relocated, root_items)) => {
                    page.sources.push(ParsedSource {
                        source_id: file.source_id,
                        path: std::mem::take(&mut file.path),
                        source: file.source.clone(),
                        origin: file.origin,
                        scope: file.scope,
                        root_items,
                        import_root_range,
                    });
                    return (relocated, page);
                }
                Err(reason) => {
                    page.error = Some((
                        PageErrorKind::Reuse,
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::ParsedSourceMismatch),
                    ));
                    return (SyntaxTrees::default(), page);
                }
            }
        }
        let mut syntax =
            SyntaxTrees::new_with_generation(sources[0].source_id, first_page + page_index as u32);
        let page = parse_page(
            sources,
            &mut syntax,
            &mut worker.tokens,
            &mut worker.bitmask,
            &mut worker.ends,
            timings_enabled,
        );
        (syntax, page)
    };
    let mut page_files = Vec::with_capacity(page_count);
    let mut remaining = sources;
    let mut page_start = 0;
    for page_index in 0..page_count {
        let page_end = page_ends.end(page_index);
        let (files, rest) = std::mem::take(&mut remaining).split_at_mut(page_end - page_start);
        let reused = match &mut layout {
            Layout::Reuse(units) => units[page_start].take(),
            Layout::Shared | Layout::Independent => None,
        };
        page_files.push((reused, files));
        remaining = rest;
        page_start = page_end;
    }
    let mut trees = Vec::with_capacity(page_count);
    let mut pages = Vec::with_capacity(if page_count == 1 { 0 } else { page_count });
    let mut single_page_sources = worker_budget::within_budget(|| {
        if let [(reused, files)] = page_files.as_mut_slice() {
            let mut worker = WorkerScratch::default();
            let (syntax, page) = restore_or_parse(0, reused.take(), files, &mut worker);
            trees.push(syntax);
            Some(page)
        } else {
            let mut results = Vec::with_capacity(page_count);
            page_files
                .par_iter_mut()
                .enumerate()
                .map_init(
                    WorkerScratch::default,
                    |worker, (index, (reused, files))| {
                        restore_or_parse(index, reused.take(), files, worker)
                    },
                )
                .collect_into_vec(&mut results);
            for (syntax, page) in results {
                trees.push(syntax);
                pages.push(page);
            }
            None
        }
    });
    if timings_enabled {
        let mut total = PageTimings::default();
        for page in single_page_sources.iter().chain(&pages) {
            total.lex_us = total.lex_us.saturating_add(page.timings.lex_us);
            total.lex_files = total.lex_files.saturating_add(page.timings.lex_files);
            total.lex_bytes = total.lex_bytes.saturating_add(page.timings.lex_bytes);
            total.lex_tokens = total.lex_tokens.saturating_add(page.timings.lex_tokens);
            total.parse_us = total.parse_us.saturating_add(page.timings.parse_us);
            total.parse_files = total.parse_files.saturating_add(page.timings.parse_files);
            total.parse_tokens = total.parse_tokens.saturating_add(page.timings.parse_tokens);
            total.parse_nodes = total.parse_nodes.saturating_add(page.timings.parse_nodes);
        }
        if total.lex_files > 0 {
            timings.add_measurements_with_counts(
                stages::LEX_FILES,
                total.lex_us,
                total.lex_files,
                BoundaryCounts::new(total.lex_bytes, "bytes", total.lex_tokens, "tokens"),
            );
        }
        if total.parse_files > 0 {
            timings.add_measurements_with_counts(
                stages::PARSE_FILES,
                total.parse_us,
                total.parse_files,
                BoundaryCounts::new(
                    total.parse_tokens,
                    "tokens",
                    total.parse_nodes,
                    "syntax_nodes",
                ),
            );
        }
    }
    // min_by_key keeps the first page in capture order on equal priorities.
    if let Some((kind, error)) = single_page_sources
        .iter_mut()
        .chain(&mut pages)
        .filter_map(|page| page.error.take())
        .min_by_key(|(kind, _)| *kind)
    {
        let stage = match kind {
            PageErrorKind::Lexical => DiagnosticStage::Lexing,
            PageErrorKind::Parse | PageErrorKind::Reuse => DiagnosticStage::Parsing,
        };
        return Err(stage.attribute(vec![error]));
    }
    let mut parsed = Arena::with_capacity(count);
    let batch = parsed.insert_many(
        single_page_sources
            .into_iter()
            .chain(pages)
            .flat_map(|page| page.sources),
    );
    Ok((
        trees,
        ParsedSources {
            sources: parsed,
            batch,
        },
    ))
}

// Only interrupted fresh runs need a directory of explicit boundaries.
enum PageEnds {
    Uniform { count: usize, files_per_page: usize },
    Split(Vec<usize>),
}

impl PageEnds {
    fn len(&self) -> usize {
        match self {
            Self::Uniform {
                count,
                files_per_page,
            } => count.div_ceil(*files_per_page),
            Self::Split(ends) => ends.len(),
        }
    }

    fn end(&self, page_index: usize) -> usize {
        match self {
            Self::Uniform {
                count,
                files_per_page,
            } => (page_index + 1).saturating_mul(*files_per_page).min(*count),
            Self::Split(ends) => ends[page_index],
        }
    }
}

/// Return the exclusive end of each page's file range, in input order.
///
/// A retained file needs a page of its own because its relocated parse
/// replaces the whole page. Fresh files share pages of the size the shared
/// layout would give the fresh files alone, so a few retained files split
/// the fresh pages only where they interrupt them instead of turning every
/// fresh file into a single-file page.
fn page_ends(count: usize, layout: &Layout<'_, '_>) -> PageEnds {
    let units = match layout {
        Layout::Independent => {
            return PageEnds::Uniform {
                count,
                files_per_page: 1,
            };
        }
        Layout::Shared => &[][..],
        Layout::Reuse(units) => &units[..count],
    };
    let retained = units.iter().filter(|unit| unit.is_some()).count();
    let fresh = count - retained;
    // Aim for ~4 pages per worker so uneven file sizes balance across rayon
    // without creating a separate page for every small file.
    let page_budget = worker_budget::current_workers().saturating_mul(4).max(1);
    let files_per_page = fresh.div_ceil(page_budget).max(1);
    if retained == 0 || files_per_page == 1 {
        return PageEnds::Uniform {
            count,
            files_per_page,
        };
    }

    // Each retained file can end one fresh page early and needs its own page.
    let capacity = (fresh.div_ceil(files_per_page) + 2 * retained).min(count);
    let mut ends = Vec::with_capacity(capacity);
    let mut page_start = 0;
    for (index, unit) in units.iter().enumerate() {
        if unit.is_some() && index > page_start {
            ends.push(index);
        }
        if unit.is_some() || index + 1 - page_start == files_per_page {
            ends.push(index + 1);
            page_start = index + 1;
        }
    }
    if page_start < count {
        ends.push(count);
    }
    PageEnds::Split(ends)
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
    scratch: &mut tokens::TokenScratch,
    bitmask_scratch: &mut source_lexer::NonTriviaBitmaskScratch,
    ends_scratch: &mut Vec<u32>,
    timings_enabled: bool,
) -> ParsedPageSources {
    let page_bytes: usize = sources.iter().map(|source| source.source.len()).sum();
    syntax.reserve_for_source_bytes(page_bytes);
    let mut page = ParsedPageSources {
        sources: Vec::with_capacity(sources.len()),
        ..Default::default()
    };
    // Strict linear Stage 00 -> Stage 01 boundary: Stage 00 emits the 2-bit/byte
    // `NonTriviaBitmaskIndex` (whitespace/comment starts cleared in SIMD registers),
    // and Stage 01 consumes only non-trivia tokens via recycled per-worker buffers.
    // After a parse error we still scan later units to preserve lexical-error precedence.

    if !timings_enabled {
        for source in sources {
            let index = match source_lexer::index_unit_non_trivia_bitmask_reusing(
                &source.source,
                bitmask_scratch,
            ) {
                Ok(index) => index,
                Err(error) => {
                    page.error =
                        Some((PageErrorKind::Lexical, lex_error_diagnostic(source, error)));
                    break;
                }
            };
            if page.error.is_none() {
                let tokens = source_lexer::materialize_non_trivia_stream_with_ends_reusing(
                    &index,
                    scratch,
                    ends_scratch,
                );
                let path = std::mem::take(&mut source.path);
                match source_parser::parse_non_trivia_with_shared_source(
                    syntax,
                    source.source_id,
                    source.source.clone(),
                    &tokens,
                    ends_scratch,
                ) {
                    Ok(root_items) => page.sources.push(ParsedSource {
                        source_id: source.source_id,
                        path,
                        source: source.source.clone(),
                        origin: source.origin,
                        root_items: root_items.items,
                        import_root_range: root_items.import_range,
                        scope: source.scope,
                    }),
                    Err(error) => {
                        let position =
                            SourcePosition::of(&source.source, error.source_span.span.start);
                        page.error = Some((
                            PageErrorKind::Parse,
                            error.with_location(path, position).into_diagnostic(),
                        ));
                    }
                }
                tokens.recycle(scratch);
            }
            index.recycle(bitmask_scratch);
        }
        return page;
    }

    for source in sources {
        let bytes = source.source.len() as u64;
        let lex_start = Instant::now();
        let lexed =
            source_lexer::index_unit_non_trivia_bitmask_reusing(&source.source, bitmask_scratch);
        page.timings.lex_us = page
            .timings
            .lex_us
            .saturating_add(lex_start.elapsed().as_micros());
        page.timings.lex_files = page.timings.lex_files.saturating_add(1);
        page.timings.lex_bytes = page.timings.lex_bytes.saturating_add(bytes);
        let index = match lexed {
            Ok(index) => index,
            Err(error) => {
                page.error = Some((PageErrorKind::Lexical, lex_error_diagnostic(source, error)));
                break;
            }
        };
        let token_count = index.len() as u64;
        page.timings.lex_tokens = page.timings.lex_tokens.saturating_add(token_count);
        if page.error.is_none() {
            let nodes_before = syntax.syntax_node_count() as u64;
            let parse_start = Instant::now();
            let tokens = source_lexer::materialize_non_trivia_stream_with_ends_reusing(
                &index,
                scratch,
                ends_scratch,
            );
            let path = std::mem::take(&mut source.path);
            let parsed = source_parser::parse_non_trivia_with_shared_source(
                syntax,
                source.source_id,
                source.source.clone(),
                &tokens,
                ends_scratch,
            );
            page.timings.parse_us = page
                .timings
                .parse_us
                .saturating_add(parse_start.elapsed().as_micros());
            page.timings.parse_files = page.timings.parse_files.saturating_add(1);
            page.timings.parse_tokens = page.timings.parse_tokens.saturating_add(token_count);
            tokens.recycle(scratch);
            match parsed {
                Ok(root_items) => {
                    let nodes_after = syntax.syntax_node_count() as u64;
                    page.timings.parse_nodes = page
                        .timings
                        .parse_nodes
                        .saturating_add(nodes_after.saturating_sub(nodes_before));
                    page.sources.push(ParsedSource {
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
                    page.error = Some((
                        PageErrorKind::Parse,
                        error.with_location(path, position).into_diagnostic(),
                    ));
                }
            }
        }
        index.recycle(bitmask_scratch);
    }
    page
}
