//! Mark 3 per-machine body streaming pipeline (`ProgramArena` + reset-and-reused `ScratchArena`).
//!
//! Mirrors §5.7 of `wiki/drafts/designs/compiler_pipeline_architecture.md`:
//! - [`ProgramArena`] keeps only whole-program declarations, signatures, and machine body byte
//!   spans (zero whole-program body AST for ordinary monomorphic machines).
//! - A machine body's AST is retained across machines in `ProgramArena::retained_bodies` only
//!   when cross-body comptime evaluation or generic specialization demands it.
//! - [`ScratchArena`] provides a single reset-and-reused per-machine working set (`clear()` sets
//!   length to 0 while keeping heap capacities hot in L1/L2) through which each machine streams
//!   `lex -> parse -> resolve -> type -> prepare -> lower -> check`.

use std::ops::Range;
use std::time::{Duration, Instant};

use diagnostics::Diagnostic;
use lowered_program_to_checked_program::{CheckedPublication, ProofWorkPolicy, judge_publication};
use optimization::PsiOptimizationSelections;
use prepared_typed_trees_to_lowered_program::{
    SideTableLoweringInput, SideTableScratchStats, lower_from_side_tables_with_metrics,
};
use source_lexer::lex_unit_reusing;
use source_text::SourceId;
use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};
use terminal_check_tables::compilation::CompilationForPublication;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};
use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table;

/// Why a machine body is streamed or retained in [`ProgramArena`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BodyRetentionReason {
    /// Ordinary monomorphic machine: streamed through [`ScratchArena`] and discarded after lowering.
    Streamed,
    /// Generic machine template: retained in [`ProgramArena`] for cross-machine specialization.
    GenericTemplate,
    /// Compile-time demanded machine: retained in [`ProgramArena`] for cross-body comptime evaluation.
    ComptimeDemanded,
}

/// Whole-program index entry for one top-level machine (header + body byte span, zero body AST).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StreamedMachineIndex {
    pub name: String,
    pub source_id: SourceId,
    /// Byte range of the full machine declaration (`machine name(...) -> T { ... }`) in source text.
    pub declaration_bytes: Range<usize>,
    /// Byte range of the machine's `{ ... }` body in source text.
    pub body_bytes: Range<usize>,
    pub retention: BodyRetentionReason,
}

/// Retained source slice for a machine whose body AST is demanded across machines
/// (generic templates or comptime-evaluated machines).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedMachineBody {
    pub machine_index: usize,
    pub name: String,
    pub source_slice: String,
    pub reason: BodyRetentionReason,
}

/// Whole-program arena holding only shared declarations (`data`, `domain`, `const`, `trait`,
/// `use`), machine headers/body byte spans, and selectively retained generic/comptime bodies.
#[derive(Debug, Clone)]
pub struct ProgramArena {
    /// Shared non-machine declarations visible to every streamed machine body.
    pub shared_declarations: String,
    /// Dense table of top-level machines with their exact byte spans in the original source.
    pub machines: Vec<StreamedMachineIndex>,
    /// Bodies retained across machines solely for generic specialization or comptime evaluation.
    pub retained_bodies: Vec<RetainedMachineBody>,
}

impl ProgramArena {
    /// Scans source text into a [`ProgramArena`] using lightweight brace-balanced scanning,
    /// keeping only shared declarations and machine body byte spans (zero whole-program body AST).
    pub fn index_source(
        source_text: &str,
        source_id: SourceId,
        comptime_demanded_names: &[&str],
    ) -> Self {
        let mut shared_declarations = String::new();
        let mut machines = Vec::new();
        let mut retained_bodies = Vec::new();

        let bytes = source_text.as_bytes();
        let mut cursor = 0usize;
        while cursor < bytes.len() {
            let item_start = skip_whitespace_and_comments(bytes, cursor);
            if item_start >= bytes.len() {
                break;
            }
            if let Some(parsed_machine) = scan_top_level_machine(source_text, item_start) {
                let is_comptime = comptime_demanded_names
                    .iter()
                    .any(|&demanded| demanded == parsed_machine.name);
                let retention = if parsed_machine.is_generic {
                    BodyRetentionReason::GenericTemplate
                } else if is_comptime {
                    BodyRetentionReason::ComptimeDemanded
                } else {
                    BodyRetentionReason::Streamed
                };
                let machine_index = machines.len();
                let decl_range = parsed_machine.declaration_bytes.clone();
                if retention != BodyRetentionReason::Streamed {
                    retained_bodies.push(RetainedMachineBody {
                        machine_index,
                        name: parsed_machine.name.clone(),
                        source_slice: source_text[decl_range.clone()].to_owned(),
                        reason: retention,
                    });
                }
                machines.push(StreamedMachineIndex {
                    name: parsed_machine.name,
                    source_id,
                    declaration_bytes: decl_range.clone(),
                    body_bytes: parsed_machine.body_bytes,
                    retention,
                });
                cursor = decl_range.end;
            } else {
                let item_end = scan_top_level_item_end(bytes, item_start);
                shared_declarations.push_str(&source_text[item_start..item_end]);
                shared_declarations.push('\n');
                cursor = item_end;
            }
        }

        Self {
            shared_declarations,
            machines,
            retained_bodies,
        }
    }

    pub fn streamed_count(&self) -> usize {
        self.machines
            .iter()
            .filter(|entry| entry.retention == BodyRetentionReason::Streamed)
            .count()
    }

    pub fn retained_count(&self) -> usize {
        self.retained_bodies.len()
    }
}

/// Reset-and-reused per-machine working-set arena kept hot in L1/L2 across machines.
#[derive(Default)]
pub struct ScratchArena {
    /// Reused source assembly buffer for the active machine unit (`clear()` keeps capacity).
    pub unit_source_buffer: String,
    /// Reused lexer token scratch (`clear()` keeps capacity across machines).
    pub token_scratch: tokens::TokenScratch,
    /// Number of times this scratch arena has been reset for a new machine.
    pub scratch_resets: usize,
    /// Peak byte capacity reached by `unit_source_buffer`.
    pub peak_unit_source_capacity: usize,
    /// Peak token count observed in a single streamed machine unit.
    pub peak_token_count: usize,
    /// Peak AST node count (`items + expressions + statements`) live in a single machine unit.
    pub peak_scratch_ast_nodes: usize,
    /// Cumulative AST node count streamed across all machines.
    pub total_streamed_ast_nodes: usize,
}

impl ScratchArena {
    /// Resets scratch buffer lengths to 0 while keeping heap capacities hot.
    pub fn reset(&mut self) {
        self.unit_source_buffer.clear();
        self.scratch_resets += 1;
    }

    fn record_watermarks(&mut self, unit_tokens: usize, unit_ast_nodes: usize) {
        self.peak_unit_source_capacity = self
            .peak_unit_source_capacity
            .max(self.unit_source_buffer.capacity());
        self.peak_token_count = self.peak_token_count.max(unit_tokens);
        self.peak_scratch_ast_nodes = self.peak_scratch_ast_nodes.max(unit_ast_nodes);
        self.total_streamed_ast_nodes += unit_ast_nodes;
    }
}

/// Request to stream a source file through [`ProgramArena`] and [`ScratchArena`].
pub struct StreamingPipelineRequest<'a> {
    pub source_name: &'a str,
    pub source_text: &'a str,
    pub comptime_demanded_names: &'a [&'a str],
    pub optimization: PsiOptimizationSelections,
    pub proof_policy: ProofWorkPolicy,
}

/// Per-machine checked output produced by streaming one body through Stages 00–06.
pub struct StreamedMachineResult {
    pub name: String,
    pub retention: BodyRetentionReason,
    pub checked: CheckedPublication<StreamingLoweredCompilation>,
    pub stage05_scratch: SideTableScratchStats,
}

/// Aggregate memory-shape and timing metrics for [`stream_program_via_side_tables`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct StreamingPipelineStats {
    pub total_machines: usize,
    pub streamed_machines: usize,
    pub retained_machines: usize,
    pub scratch_resets: usize,
    pub peak_unit_source_capacity: usize,
    pub peak_token_count: usize,
    pub peak_scratch_ast_nodes: usize,
    pub total_streamed_ast_nodes: usize,
    pub stage05_scratch_resets: usize,
    pub stage05_peak_slot_capacity: usize,
    pub elapsed: Duration,
}

/// Result of streaming an entire program one machine body at a time.
pub struct StreamingPipelineOutput {
    pub program_arena: ProgramArena,
    pub results: Vec<StreamedMachineResult>,
    pub stats: StreamingPipelineStats,
}

pub struct StreamingLoweredCompilation {
    program: TerminalCompilation,
}

impl CompilationForPublication for StreamingLoweredCompilation {
    type Source = ();

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self.program, ())
    }
}

/// Streams a program through [`ProgramArena`] (headers + body spans only) and a single
/// reset-and-reused [`ScratchArena`] (`lex -> parse -> resolve -> type -> prepare -> lower -> check`).
pub fn stream_program_via_side_tables(
    request: StreamingPipelineRequest<'_>,
) -> Result<StreamingPipelineOutput, Vec<Diagnostic>> {
    let started = Instant::now();
    let program_arena = ProgramArena::index_source(
        request.source_text,
        SourceId(0),
        request.comptime_demanded_names,
    );
    let mut scratch = ScratchArena::default();
    let mut results = Vec::with_capacity(program_arena.machines.len());
    let mut stage05_scratch_resets = 0usize;
    let mut stage05_peak_slot_capacity = 0usize;

    for machine_entry in &program_arena.machines {
        scratch.reset();
        scratch
            .unit_source_buffer
            .push_str(&program_arena.shared_declarations);
        scratch
            .unit_source_buffer
            .push_str(&request.source_text[machine_entry.declaration_bytes.clone()]);

        let source_id = machine_entry.source_id;
        let lexed = lex_unit_reusing(&scratch.unit_source_buffer, &mut scratch.token_scratch)
            .map_err(|error| {
                vec![Diagnostic::error(format!(
                    "streaming lex failed for `{}` ({}): {error:?}",
                    machine_entry.name, request.source_name
                ))]
            })?;
        let unit_tokens = lexed.len();

        let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
        source_parser::parse_into(&mut syntax, source_id, &lexed).map_err(|error| {
            vec![Diagnostic::error(format!(
                "streaming parse failed for `{}` ({}): {error:?}",
                machine_entry.name, request.source_name
            ))]
        })?;
        drop(lexed);

        let dense_index = syntax_trees::DenseSyntaxIndex::from_trees(&syntax);
        let unit_ast_nodes =
            dense_index.items.len() + dense_index.expressions.len() + dense_index.statements.len();
        scratch.record_watermarks(unit_tokens, unit_ast_nodes);

        let resolution = ResolutionRequest {
            syntax,
            sources: None,
            top_level_bindings: Vec::new(),
            retained_base: None,
        };
        let resolved_program = resolve_to_side_table(resolution);
        if !resolved_program.is_ok() {
            return Err(resolved_program
                .side_table
                .refusals()
                .iter()
                .map(|refusal| {
                    Diagnostic::error(format!("streaming resolve refused ({:?})", refusal.kind))
                        .with_source_span(refusal.span)
                })
                .collect());
        }

        let typed_program =
            symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program);
        if !typed_program.typed.is_ok() {
            return Err(typed_program
                .typed
                .refusals()
                .iter()
                .map(|refusal| {
                    Diagnostic::error(format!("streaming typecheck refused ({:?})", refusal.kind))
                        .with_source_span(refusal.span)
                })
                .collect());
        }

        let prepared = prepare_syntax_side_table(
            &typed_program.ast,
            &typed_program.dense_index,
            &typed_program.resolved,
            &typed_program.typed,
        );
        if !prepared.is_ok() {
            return Err(prepared
                .refusals()
                .iter()
                .map(|refusal| {
                    Diagnostic::error(format!("streaming prepare refused ({:?})", refusal.kind))
                })
                .collect());
        }

        let (elaboration, _calls, stage05_scratch) =
            lower_from_side_tables_with_metrics(SideTableLoweringInput {
                syntax: &typed_program.ast,
                dense_index: &typed_program.dense_index,
                resolved: &typed_program.resolved,
                typed: &typed_program.typed,
                prepared: &prepared,
                entry_specialization: None,
            })
            .map_err(|refusal| {
                vec![Diagnostic::error(format!(
                    "streaming Stage 05 lowering refused ({:?}: {})",
                    refusal.reason, refusal.detail
                ))]
            })?;

        stage05_scratch_resets += stage05_scratch.scratch_resets;
        stage05_peak_slot_capacity =
            stage05_peak_slot_capacity.max(stage05_scratch.peak_slot_capacity);

        // Translation cliff: drop per-machine AST and side-tables before Stage 06 checking.
        drop(prepared);
        drop(typed_program);

        let compilation = StreamingLoweredCompilation {
            program: TerminalCompilation::Prepared(PreparedCompilation {
                root_purpose: RootPurpose::Execution,
                synchronization_providers: Vec::new(),
                closure: Ok(elaboration),
                further: Vec::new(),
                arrivals: Vec::new(),
                forms: Vec::new(),
                witnesses: Vec::new(),
                specializations: arena::IdTable::default(),
                selection_witnesses: Vec::new(),
                mathematics: Default::default(),
            }),
        };
        let (checked, _advisories) = judge_publication(
            compilation,
            request.optimization.clone(),
            request.proof_policy,
        )?;

        results.push(StreamedMachineResult {
            name: machine_entry.name.clone(),
            retention: machine_entry.retention,
            checked,
            stage05_scratch,
        });
    }

    let stats = StreamingPipelineStats {
        total_machines: program_arena.machines.len(),
        streamed_machines: program_arena.streamed_count(),
        retained_machines: program_arena.retained_count(),
        scratch_resets: scratch.scratch_resets,
        peak_unit_source_capacity: scratch.peak_unit_source_capacity,
        peak_token_count: scratch.peak_token_count,
        peak_scratch_ast_nodes: scratch.peak_scratch_ast_nodes,
        total_streamed_ast_nodes: scratch.total_streamed_ast_nodes,
        stage05_scratch_resets,
        stage05_peak_slot_capacity,
        elapsed: started.elapsed(),
    };

    Ok(StreamingPipelineOutput {
        program_arena,
        results,
        stats,
    })
}

struct ScannedMachine {
    name: String,
    declaration_bytes: Range<usize>,
    body_bytes: Range<usize>,
    is_generic: bool,
}

fn skip_whitespace_and_comments(bytes: &[u8], mut cursor: usize) -> usize {
    loop {
        while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
            cursor += 1;
        }
        if cursor + 1 < bytes.len() && bytes[cursor] == b'/' && bytes[cursor + 1] == b'/' {
            cursor += 2;
            while cursor < bytes.len() && bytes[cursor] != b'\n' {
                cursor += 1;
            }
            continue;
        }
        if cursor + 1 < bytes.len() && bytes[cursor] == b'/' && bytes[cursor + 1] == b'*' {
            cursor += 2;
            while cursor + 1 < bytes.len() && !(bytes[cursor] == b'*' && bytes[cursor + 1] == b'/')
            {
                cursor += 1;
            }
            cursor = (cursor + 2).min(bytes.len());
            continue;
        }
        break;
    }
    cursor
}

fn read_identifier(source_text: &str, start: usize) -> Option<(&str, usize)> {
    let bytes = source_text.as_bytes();
    if start >= bytes.len() || !(bytes[start].is_ascii_alphabetic() || bytes[start] == b'_') {
        return None;
    }
    let mut end = start + 1;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    Some((&source_text[start..end], end))
}

fn scan_top_level_machine(source_text: &str, item_start: usize) -> Option<ScannedMachine> {
    let bytes = source_text.as_bytes();
    let mut cursor = item_start;
    let (first_word, after_first) = read_identifier(source_text, cursor)?;
    if first_word == "public" || first_word == "boundary" {
        cursor = skip_whitespace_and_comments(bytes, after_first);
        let (second_word, after_second) = read_identifier(source_text, cursor)?;
        if second_word != "machine" {
            return None;
        }
        cursor = skip_whitespace_and_comments(bytes, after_second);
    } else if first_word == "machine" {
        cursor = skip_whitespace_and_comments(bytes, after_first);
    } else {
        return None;
    }

    let (name_str, after_name) = read_identifier(source_text, cursor)?;
    let after_name_ws = skip_whitespace_and_comments(bytes, after_name);
    let is_generic = after_name_ws < bytes.len() && bytes[after_name_ws] == b'<';

    // Advance to the opening `{` of the machine body (skipping any `;` bodyless declaration).
    let mut scan = after_name_ws;
    while scan < bytes.len() {
        scan = skip_whitespace_and_comments(bytes, scan);
        if scan >= bytes.len() {
            return None;
        }
        if bytes[scan] == b';' {
            return None;
        }
        if bytes[scan] == b'{' {
            let body_end = scan_balanced_braces(bytes, scan)?;
            return Some(ScannedMachine {
                name: name_str.to_owned(),
                declaration_bytes: item_start..body_end,
                body_bytes: scan..body_end,
                is_generic,
            });
        }
        if bytes[scan] == b'"' {
            scan = skip_string_literal(bytes, scan);
        } else {
            scan += 1;
        }
    }
    None
}

fn scan_top_level_item_end(bytes: &[u8], start: usize) -> usize {
    let mut cursor = start;
    while cursor < bytes.len() {
        cursor = skip_whitespace_and_comments(bytes, cursor);
        if cursor >= bytes.len() {
            break;
        }
        match bytes[cursor] {
            b';' => return cursor + 1,
            b'{' => {
                return scan_balanced_braces(bytes, cursor).unwrap_or(bytes.len());
            }
            b'"' => cursor = skip_string_literal(bytes, cursor),
            _ => cursor += 1,
        }
    }
    bytes.len()
}

fn scan_balanced_braces(bytes: &[u8], open_brace: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut cursor = open_brace;
    while cursor < bytes.len() {
        cursor = skip_whitespace_and_comments(bytes, cursor);
        if cursor >= bytes.len() {
            return None;
        }
        match bytes[cursor] {
            b'{' => {
                depth += 1;
                cursor += 1;
            }
            b'}' => {
                depth -= 1;
                cursor += 1;
                if depth == 0 {
                    return Some(cursor);
                }
            }
            b'"' => cursor = skip_string_literal(bytes, cursor),
            _ => cursor += 1,
        }
    }
    None
}

fn skip_string_literal(bytes: &[u8], quote_start: usize) -> usize {
    let mut cursor = quote_start + 1;
    while cursor < bytes.len() {
        if bytes[cursor] == b'\\' && cursor + 1 < bytes.len() {
            cursor += 2;
            continue;
        }
        if bytes[cursor] == b'"' {
            return cursor + 1;
        }
        cursor += 1;
    }
    bytes.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn generate_multi_machine_program(machine_count: usize) -> String {
        let mut source = String::from(
            "const SCALE: u64 = 3;\n\
             data Pair [copy] { left: u64; right: u64; }\n\n",
        );
        for index in 0..machine_count {
            source.push_str(&format!(
                "machine worker_{index}(input: u64) -> u64 {{\n\
                 \tlet pair: Pair = Pair {{ left: input, right: SCALE }};\n\
                 \tlet doubled: u64 = pair.left +% pair.right;\n\
                 \tdoubled +% {index}\n\
                 }}\n\n"
            ));
        }
        source
    }

    #[test]
    fn streams_multi_machine_program_through_single_reused_scratch_arena() {
        let source_text = generate_multi_machine_program(20);
        let output = stream_program_via_side_tables(StreamingPipelineRequest {
            source_name: "streamed_20.omg",
            source_text: &source_text,
            comptime_demanded_names: &[],
            optimization: PsiOptimizationSelections::default(),
            proof_policy: ProofWorkPolicy::default(),
        })
        .expect("20-machine streaming pipeline must pass Stages 00-06");

        assert_eq!(output.results.len(), 20);
        assert_eq!(output.stats.total_machines, 20);
        assert_eq!(output.stats.streamed_machines, 20);
        assert_eq!(output.stats.retained_machines, 0);
        assert_eq!(output.stats.scratch_resets, 20);
        assert_eq!(output.stats.stage05_scratch_resets, 20);
        assert!(
            output.stats.peak_scratch_ast_nodes * 4 < output.stats.total_streamed_ast_nodes,
            "peak single-machine AST working set ({}) must stay far below cumulative AST nodes ({})",
            output.stats.peak_scratch_ast_nodes,
            output.stats.total_streamed_ast_nodes,
        );
    }

    #[test]
    fn retains_only_generic_and_comptime_bodies_while_streaming_monomorphic_bodies() {
        let source_text = "\
data Boxed [copy] { value: u64; }

machine identity<T>(item: T) -> T {
    item
}

machine comptime_seed() -> u64 {
    42
}

machine plain_worker(input: u64) -> u64 {
    input +% 1
}
";
        let arena = ProgramArena::index_source(source_text, SourceId(0), &["comptime_seed"]);
        assert_eq!(arena.machines.len(), 3);
        assert_eq!(arena.streamed_count(), 1);
        assert_eq!(arena.retained_count(), 2);
        assert_eq!(
            arena.machines[0].retention,
            BodyRetentionReason::GenericTemplate
        );
        assert_eq!(
            arena.machines[1].retention,
            BodyRetentionReason::ComptimeDemanded
        );
        assert_eq!(arena.machines[2].retention, BodyRetentionReason::Streamed);
    }

    #[test]
    fn compares_streaming_vs_whole_program_working_set_and_timing() {
        let source_text = generate_multi_machine_program(32);

        // Baseline: whole-program parse (retains all 32 machine bodies simultaneously).
        let whole_started = Instant::now();
        let mut whole_scratch = tokens::TokenScratch::default();
        let lexed = lex_unit_reusing(&source_text, &mut whole_scratch)
            .expect("whole-program lex must succeed");
        let whole_peak_tokens = lexed.len();
        let mut whole_syntax = syntax_trees::SyntaxTrees::new(SourceId(0));
        source_parser::parse_into(&mut whole_syntax, SourceId(0), &lexed)
            .expect("whole-program parse must succeed");
        let whole_index = syntax_trees::DenseSyntaxIndex::from_trees(&whole_syntax);
        let whole_peak_ast_nodes =
            whole_index.items.len() + whole_index.expressions.len() + whole_index.statements.len();
        let whole_elapsed = whole_started.elapsed();

        // Streaming: ProgramArena + single reused ScratchArena across all 32 machines.
        let streamed = stream_program_via_side_tables(StreamingPipelineRequest {
            source_name: "streamed_32.omg",
            source_text: &source_text,
            comptime_demanded_names: &[],
            optimization: PsiOptimizationSelections::default(),
            proof_policy: ProofWorkPolicy::default(),
        })
        .expect("32-machine streaming pipeline must pass Stages 00-06");

        eprintln!(
            "STREAMING_BENCH_32: whole_peak_ast_nodes={} streamed_peak_ast_nodes={} ({:.1}x smaller) whole_tokens={} streamed_peak_tokens={} ({:.1}x smaller) whole_parse={:?} streamed_full_00_06={:?}",
            whole_peak_ast_nodes,
            streamed.stats.peak_scratch_ast_nodes,
            (whole_peak_ast_nodes as f64) / (streamed.stats.peak_scratch_ast_nodes.max(1) as f64),
            whole_peak_tokens,
            streamed.stats.peak_token_count,
            (whole_peak_tokens as f64) / (streamed.stats.peak_token_count.max(1) as f64),
            whole_elapsed,
            streamed.stats.elapsed,
        );

        assert!(
            streamed.stats.peak_scratch_ast_nodes < whole_peak_ast_nodes / 8,
            "32-machine streaming peak AST ({}) must be >8x smaller than whole-program AST ({})",
            streamed.stats.peak_scratch_ast_nodes,
            whole_peak_ast_nodes,
        );
    }
}
