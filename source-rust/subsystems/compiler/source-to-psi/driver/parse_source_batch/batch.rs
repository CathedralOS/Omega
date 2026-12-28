// Lex and parse in capture order. The callback consumes a page before the
// next file is scanned. Discovery projects its headers and recycles the page.
// Admission assigns final coordinates and transfers the page into the forest.

use artifacts::compile_timings::{BoundaryCounts, CompileTimings, source as stages};
use diagnostics::{Diagnostic, DiagnosticStage, DriverRefusalKind};
use source_files::{LoadedSource, LoadedSources};
use source_text::SourcePosition;
use std::time::Instant;
use syntax_trees::{ParsedSource, SyntaxTrees};

pub(super) enum Layout {
    Shared,
    Independent,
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
        Layout::Shared => sources.len().max(1),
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
    parsed_sources: &mut Vec<ParsedSource>,
) -> Option<(DiagnosticStage, Diagnostic)> {
    let page_bytes: usize = sources.iter().map(|source| source.source.len()).sum();
    syntax.reserve_for_source_bytes(page_bytes);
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
            let parsed = source_parser::parse_structural_tokens(
                syntax,
                source.source_id,
                source.source.clone(),
                &tokens,
                index.structure(),
            );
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
