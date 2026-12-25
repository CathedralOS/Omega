//! Lock-free thread-local parallel Stage 01 ingest.
//!
//! Each worker thread parses its assigned source units into its own thread-local
//! [`SyntaxTrees`] chunk (pre-sized from `source.len()`) using a thread-local
//! [`TokenScratch`] with zero shared `Mutex` locks in the hot loop, returning a
//! zero-copy [`ParallelSyntaxBatch`] in deterministic input order (with optional
//! [`ParallelSyntaxBatch::merge_into_single`] at the Stage 02 funnel neck).

use crate::errors::parse_error::ParseError;
use crate::{parse_pull_declarations, parse_with_shared_source};
use source_text::SourceId;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use syntax_trees::{ParsedRootItems, SyntaxTrees};
use tokens::{TokenScratch, TokenStream};

/// One source file submitted to lock-free parallel Stage 01 ingest.
#[derive(Debug, Clone)]
pub struct ParallelSourceUnit {
    pub source_id: SourceId,
    pub source: Arc<str>,
}

/// Zero-copy parallel ingest output retaining one pre-sized [`SyntaxTrees`] per source unit
/// in deterministic input order (zero AST cloning at the join neck). Call [`Self::merge_into_single`]
/// only when a downstream consumer specifically needs a single combined [`SyntaxTrees`].
#[derive(Debug)]
pub struct ParallelSyntaxBatch {
    pub units: Vec<(SourceId, SyntaxTrees, ParsedRootItems)>, // Always in caller input order, regardless of worker completion order.
}

impl ParallelSyntaxBatch {
    /// Total root items parsed across all parallel units.
    pub fn total_root_item_count(&self) -> usize {
        self.units
            .iter()
            .map(|(_, trees, _)| trees.root_item_count())
            .sum()
    }

    /// Merges all per-unit [`SyntaxTrees`] chunks into one combined [`SyntaxTrees`] in
    /// deterministic input order.
    pub fn merge_into_single(self) -> MergedSyntaxBatch {
        let count = self.units.len();
        let mut iter = self.units.into_iter().enumerate();
        let Some((_, (_, mut merged, first_roots))) = iter.next() else {
            return MergedSyntaxBatch {
                syntax_trees: SyntaxTrees::new(SourceId(0)),
                roots_by_unit: Vec::new(),
            };
        };
        let mut roots_by_unit = Vec::with_capacity(count);
        roots_by_unit.push(first_roots);
        for (index, (_, chunk_trees, mut chunk_roots)) in iter {
            merged.begin_page((index + 1) as u32);
            let root_start = merged.roots.items.len();
            merged.extend_from(&chunk_trees);
            chunk_roots.items = merged.roots.items[root_start..].to_vec();
            roots_by_unit.push(chunk_roots);
        }
        MergedSyntaxBatch {
            syntax_trees: merged,
            roots_by_unit,
        }
    }
}

/// Result of merging a [`ParallelSyntaxBatch`] into a single [`SyntaxTrees`].
#[derive(Debug)]
pub struct MergedSyntaxBatch {
    pub syntax_trees: SyntaxTrees,
    pub roots_by_unit: Vec<ParsedRootItems>,
}

/// Error returned from parallel pull-stream ingest (either a producer/lex error or a parse error).
#[derive(Debug)]
pub enum ParallelIngestError<E> {
    Producer(E),
    Parse(ParseError),
}

fn resolve_worker_count(requested_threads: usize, unit_count: usize) -> usize {
    let base = if requested_threads == 0 {
        std::thread::available_parallelism()
            .map(|parallelism| parallelism.get())
            .unwrap_or(1)
    } else {
        requested_threads
    };
    base.max(1).min(unit_count.max(1))
}

/// Parses a batch of already-lexed [`TokenStream`]s in parallel using lock-free thread-local
/// [`SyntaxTrees`] chunks (pre-sized from each unit's byte length), returning a zero-copy
/// [`ParallelSyntaxBatch`] in deterministic input order.
pub fn parse_streams_parallel_lock_free(
    units: &[(ParallelSourceUnit, TokenStream<'_>)],
    threads: usize,
) -> Result<ParallelSyntaxBatch, (usize, ParseError)> {
    let count = units.len();
    if count == 0 {
        return Ok(ParallelSyntaxBatch { units: Vec::new() });
    }

    let worker_count = resolve_worker_count(threads, count);
    if worker_count <= 1 {
        let mut results = Vec::with_capacity(count);
        for (unit_index, (unit, stream)) in units.iter().enumerate() {
            let mut trees = SyntaxTrees::new(unit.source_id);
            let roots = parse_with_shared_source(
                &mut trees,
                unit.source_id,
                Arc::clone(&unit.source),
                stream,
            )
            .map_err(|parse_error| (unit_index, parse_error))?;
            results.push((unit.source_id, trees, roots));
        }
        return Ok(ParallelSyntaxBatch { units: results });
    }

    // Schedule largest units first (longest-processing-time heuristic) so a
    // single huge file starts immediately instead of stalling the tail.
    let mut work_order: Vec<usize> = (0..count).collect();
    work_order.sort_unstable_by(|&left, &right| {
        units[right]
            .0
            .source
            .len()
            .cmp(&units[left].0.source.len())
            .then_with(|| left.cmp(&right))
    });

    let next_work_index = AtomicUsize::new(0);
    // Tracks the lowest input index that failed so workers skip units strictly
    // after it while still finishing earlier units for deterministic first-error reporting.
    let earliest_error_unit = AtomicUsize::new(usize::MAX);

    let worker_outputs: Vec<(
        Vec<(usize, SyntaxTrees, ParsedRootItems)>,
        Option<(usize, ParseError)>,
    )> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let work_order = &work_order;
            let next_work_index = &next_work_index;
            let earliest_error_unit = &earliest_error_unit;
            handles.push(scope.spawn(move || {
                let mut local_chunks = Vec::with_capacity((count / worker_count) + 4);
                let mut local_error: Option<(usize, ParseError)> = None;
                loop {
                    let order_idx = next_work_index.fetch_add(1, Ordering::Relaxed);
                    if order_idx >= count {
                        break;
                    }
                    let unit_index = work_order[order_idx];
                    if unit_index >= earliest_error_unit.load(Ordering::Relaxed) {
                        continue;
                    }
                    let (unit, stream) = &units[unit_index];
                    let mut local_trees = SyntaxTrees::new(unit.source_id);
                    match parse_with_shared_source(
                        &mut local_trees,
                        unit.source_id,
                        Arc::clone(&unit.source),
                        stream,
                    ) {
                        Ok(roots) => local_chunks.push((unit_index, local_trees, roots)),
                        Err(parse_error) => {
                            earliest_error_unit.fetch_min(unit_index, Ordering::Relaxed);
                            if local_error
                                .as_ref()
                                .is_none_or(|(prev, _)| unit_index < *prev)
                            {
                                local_error = Some((unit_index, parse_error));
                            }
                        }
                    }
                }
                (local_chunks, local_error)
            }));
        }
        handles
            .into_iter()
            .map(|handle| handle.join().expect("parallel parser worker panicked"))
            .collect()
    });

    let source_ids: Vec<SourceId> = units.iter().map(|(unit, _)| unit.source_id).collect();
    collect_worker_outputs(&source_ids, worker_outputs)
}

/// Parses a batch of raw source units in parallel using lock-free thread-local pull-stream
/// declaration batching and thread-local [`SyntaxTrees`] chunks, returning a zero-copy
/// [`ParallelSyntaxBatch`] in deterministic input order with zero `Mutex` locks in the hot loop.
pub fn parse_pull_units_parallel_lock_free<E, F>(
    units: &[ParallelSourceUnit],
    threads: usize,
    parse_unit_pull: F,
) -> Result<ParallelSyntaxBatch, (usize, ParallelIngestError<E>)>
where
    E: Send,
    F: Fn(
            &ParallelSourceUnit,
            &mut SyntaxTrees,
            &mut TokenScratch,
        ) -> Result<ParsedRootItems, ParallelIngestError<E>>
        + Sync,
{
    let count = units.len();
    if count == 0 {
        return Ok(ParallelSyntaxBatch { units: Vec::new() });
    }

    let worker_count = resolve_worker_count(threads, count);
    if worker_count <= 1 {
        let mut scratch = TokenScratch::default();
        let mut results = Vec::with_capacity(count);
        for (unit_index, unit) in units.iter().enumerate() {
            let mut trees = SyntaxTrees::new(unit.source_id);
            let roots = parse_unit_pull(unit, &mut trees, &mut scratch)
                .map_err(|parse_error| (unit_index, parse_error))?;
            results.push((unit.source_id, trees, roots));
        }
        return Ok(ParallelSyntaxBatch { units: results });
    }

    // Same longest-first schedule and earliest-error fence as
    // `parse_streams_parallel_lock_free`, with a thread-local `TokenScratch`
    // recycled across each worker's pull chunks.
    let mut work_order: Vec<usize> = (0..count).collect();
    work_order.sort_unstable_by(|&left, &right| {
        units[right]
            .source
            .len()
            .cmp(&units[left].source.len())
            .then_with(|| left.cmp(&right))
    });

    let next_work_index = AtomicUsize::new(0);
    let earliest_error_unit = AtomicUsize::new(usize::MAX);

    let worker_outputs: Vec<(
        Vec<(usize, SyntaxTrees, ParsedRootItems)>,
        Option<(usize, ParallelIngestError<E>)>,
    )> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let work_order = &work_order;
            let next_work_index = &next_work_index;
            let earliest_error_unit = &earliest_error_unit;
            let parse_unit_pull = &parse_unit_pull;
            handles.push(scope.spawn(move || {
                let mut local_scratch = TokenScratch::default();
                let mut local_chunks = Vec::with_capacity((count / worker_count) + 4);
                let mut local_error: Option<(usize, ParallelIngestError<E>)> = None;
                loop {
                    let order_idx = next_work_index.fetch_add(1, Ordering::Relaxed);
                    if order_idx >= count {
                        break;
                    }
                    let unit_index = work_order[order_idx];
                    if unit_index >= earliest_error_unit.load(Ordering::Relaxed) {
                        continue;
                    }
                    let unit = &units[unit_index];
                    let mut local_trees = SyntaxTrees::new(unit.source_id);
                    match parse_unit_pull(unit, &mut local_trees, &mut local_scratch) {
                        Ok(roots) => local_chunks.push((unit_index, local_trees, roots)),
                        Err(parse_error) => {
                            earliest_error_unit.fetch_min(unit_index, Ordering::Relaxed);
                            if local_error
                                .as_ref()
                                .is_none_or(|(prev, _)| unit_index < *prev)
                            {
                                local_error = Some((unit_index, parse_error));
                            }
                        }
                    }
                }
                (local_chunks, local_error)
            }));
        }
        handles
            .into_iter()
            .map(|handle| handle.join().expect("parallel pull parser worker panicked"))
            .collect()
    });

    let source_ids: Vec<SourceId> = units.iter().map(|unit| unit.source_id).collect();
    collect_worker_outputs(&source_ids, worker_outputs)
}

/// Helper invoking [`parse_pull_declarations`] for a [`ParallelSourceUnit`] inside
/// [`parse_pull_units_parallel_lock_free`].
pub fn parse_parallel_unit_with_pull<'source, E, F>(
    unit: &'source ParallelSourceUnit,
    syntax_trees: &mut SyntaxTrees,
    scratch: &mut TokenScratch,
    next_chunk: F,
) -> Result<ParsedRootItems, ParallelIngestError<E>>
where
    F: FnMut(&mut TokenScratch) -> Result<Option<TokenStream<'source>>, E>,
{
    parse_pull_declarations(
        syntax_trees,
        unit.source_id,
        Arc::clone(&unit.source),
        scratch,
        next_chunk,
    )
}

fn collect_worker_outputs<Err>(
    source_ids: &[SourceId],
    worker_outputs: Vec<(
        Vec<(usize, SyntaxTrees, ParsedRootItems)>,
        Option<(usize, Err)>,
    )>,
) -> Result<ParallelSyntaxBatch, (usize, Err)> {
    let count = source_ids.len();
    let mut earliest_error: Option<(usize, Err)> = None;
    let mut ordered_chunks: Vec<Option<(SyntaxTrees, ParsedRootItems)>> =
        (0..count).map(|_| None).collect();

    for (chunks, local_error) in worker_outputs {
        if let Some((err_idx, parse_error)) = local_error
            && earliest_error
                .as_ref()
                .is_none_or(|(prev, _)| err_idx < *prev)
        {
            earliest_error = Some((err_idx, parse_error));
        }
        for (unit_index, trees, roots) in chunks {
            ordered_chunks[unit_index] = Some((trees, roots));
        }
    }

    if let Some(error) = earliest_error {
        return Err(error);
    }

    let ordered_units = ordered_chunks
        .into_iter()
        .enumerate()
        .map(|(index, slot)| {
            let (trees, roots) = slot.expect("every parallel unit parsed");
            (source_ids[index], trees, roots)
        })
        .collect();
    Ok(ParallelSyntaxBatch {
        units: ordered_units,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_into;
    use source_lexer::{PullTokenCursor, lex_unit_reusing};

    fn sample_unit_source(unit_index: usize, decl_pairs: usize) -> String {
        let mut source = String::with_capacity(decl_pairs * 160);
        for index in 0..decl_pairs {
            source.push_str(&format!(
                "data Point_{unit_index}_{index} {{ x: i32; y: i32; }}\n\
                 const SCALE_{unit_index}_{index}: i32 = 3i32;\n\
                 machine eval_{unit_index}_{index}(p: Point_{unit_index}_{index}) -> i32 {{\n\
                     let sum: i32 = p.x + p.y;\n\
                     sum * SCALE_{unit_index}_{index}\n\
                 }}\n"
            ));
        }
        source
    }

    #[test]
    fn pull_declaration_parsing_matches_whole_file_parsing_and_presizes() {
        let text: Arc<str> = sample_unit_source(0, 96).into();
        let mut whole_scratch = TokenScratch::default();
        let whole_tokens = lex_unit_reusing(&text, &mut whole_scratch).unwrap();
        let mut whole_trees = SyntaxTrees::new(SourceId(1));
        let whole_roots = parse_into(&mut whole_trees, SourceId(1), &whole_tokens).unwrap();

        let mut pull_trees = SyntaxTrees::new(SourceId(1));
        let mut pull_scratch = TokenScratch::default();
        let mut cursor = PullTokenCursor::new(&text).unwrap();
        let pull_roots = parse_pull_declarations(
            &mut pull_trees,
            SourceId(1),
            Arc::clone(&text),
            &mut pull_scratch,
            |scratch| {
                cursor.next_declaration_batch_stream(scratch, PullTokenCursor::TARGET_BATCH_TOKENS)
            },
        )
        .expect("pull parse should succeed");

        // All declaration chunks share one retained source in the syntax page.
        assert_eq!(Arc::strong_count(&text), 2);
        assert_eq!(pull_roots.items.len(), whole_roots.items.len());
        assert_eq!(pull_trees.root_item_count(), whole_trees.root_item_count());
        assert_eq!(pull_trees.table_counts(), whole_trees.table_counts());
    }

    #[test]
    fn lock_free_parallel_pull_ingest_matches_sequential_deterministically() {
        let units: Vec<ParallelSourceUnit> = (0..12)
            .map(|index| ParallelSourceUnit {
                source_id: SourceId(index + 1),
                source: sample_unit_source(index, 8).into(),
            })
            .collect();

        let run_pull =
            |unit: &ParallelSourceUnit,
             trees: &mut SyntaxTrees,
             scratch: &mut TokenScratch|
             -> Result<ParsedRootItems, ParallelIngestError<source_lexer::LexError>> {
                let mut cursor =
                    PullTokenCursor::new(&unit.source).map_err(ParallelIngestError::Producer)?;
                parse_parallel_unit_with_pull(unit, trees, scratch, |s| {
                    cursor.next_declaration_batch_stream(s, PullTokenCursor::TARGET_BATCH_TOKENS)
                })
            };

        let seq = parse_pull_units_parallel_lock_free(&units, 1, run_pull).expect("seq pull");
        let par = parse_pull_units_parallel_lock_free(&units, 4, run_pull).expect("par pull");

        assert_eq!(par.units.len(), seq.units.len());
        assert_eq!(par.total_root_item_count(), seq.total_root_item_count());
        for ((p_id, _, p_roots), (s_id, _, s_roots)) in par.units.iter().zip(seq.units.iter()) {
            assert_eq!(p_id, s_id);
            assert_eq!(p_roots.items.len(), s_roots.items.len());
        }
        let merged = par.merge_into_single();
        assert_eq!(
            merged.syntax_trees.root_item_count(),
            seq.total_root_item_count()
        );
    }

    #[test]
    #[ignore = "manual release benchmark for Mark 3 Track A before/after measurement"]
    fn bench_pull_vs_whole_file_and_parallel_ingest() {
        use std::hint::black_box;
        use std::time::Instant;

        let units: Vec<ParallelSourceUnit> = (0..24)
            .map(|index| ParallelSourceUnit {
                source_id: SourceId(index + 1),
                source: sample_unit_source(index, 40).into(),
            })
            .collect();
        let total_bytes: usize = units.iter().map(|u| u.source.len()).sum();
        let rounds = 10usize;

        // 1. Baseline: sequential whole-file lex + parse
        let t0 = Instant::now();
        let mut whole_items = 0usize;
        for _ in 0..rounds {
            let mut scratch = TokenScratch::default();
            for unit in &units {
                let tokens = lex_unit_reusing(&unit.source, &mut scratch).unwrap();
                let mut trees = SyntaxTrees::new(unit.source_id);
                let roots = parse_with_shared_source(
                    &mut trees,
                    unit.source_id,
                    Arc::clone(&unit.source),
                    &tokens,
                )
                .unwrap();
                whole_items += black_box(roots.items.len());
                tokens.recycle(&mut scratch);
            }
        }
        let whole_seq_ms = t0.elapsed().as_secs_f64() * 1000.0;

        // 2. Sequential pull-stream declaration batching + pre-sizing
        let run_pull =
            |unit: &ParallelSourceUnit,
             trees: &mut SyntaxTrees,
             scratch: &mut TokenScratch|
             -> Result<ParsedRootItems, ParallelIngestError<source_lexer::LexError>> {
                let mut cursor =
                    PullTokenCursor::new(&unit.source).map_err(ParallelIngestError::Producer)?;
                parse_parallel_unit_with_pull(unit, trees, scratch, |s| {
                    cursor.next_declaration_batch_stream(s, PullTokenCursor::TARGET_BATCH_TOKENS)
                })
            };

        let t1 = Instant::now();
        let mut pull_seq_items = 0usize;
        for _ in 0..rounds {
            let batch = parse_pull_units_parallel_lock_free(&units, 1, run_pull).unwrap();
            pull_seq_items += black_box(batch.total_root_item_count());
        }
        let pull_seq_ms = t1.elapsed().as_secs_f64() * 1000.0;

        // 3. Parallel lock-free thread-local pull-stream ingest (4 workers, zero-copy shards)
        let t2 = Instant::now();
        let mut pull_par_items = 0usize;
        for _ in 0..rounds {
            let batch = parse_pull_units_parallel_lock_free(&units, 4, run_pull).unwrap();
            pull_par_items += black_box(batch.total_root_item_count());
        }
        let pull_par_ms = t2.elapsed().as_secs_f64() * 1000.0;

        assert_eq!(whole_items, pull_seq_items);
        assert_eq!(whole_items, pull_par_items);
        let total_mb = (total_bytes * rounds) as f64 / (1024.0 * 1024.0);
        println!(
            "Mark3 Track A ({total_mb:.2} MiB across {rounds}x24 files): whole_seq={whole_seq_ms:.2}ms ({:.1} MiB/s), pull_seq={pull_seq_ms:.2}ms ({:.1} MiB/s), pull_par4={pull_par_ms:.2}ms ({:.1} MiB/s, {:.2}x vs whole_seq)",
            total_mb / (whole_seq_ms / 1000.0),
            total_mb / (pull_seq_ms / 1000.0),
            total_mb / (pull_par_ms / 1000.0),
            whole_seq_ms / pull_par_ms,
        );
    }

    #[test]
    fn non_trivia_ends_parsing_matches_whole_stream_on_boundary_cases() {
        let cases = [
            "use process_list/platforms/darwin/bindings.omg as darwin_process_list;\n",
            "data Pair { left: i32; right: i32; }\n\
             machine shift(a: i32, b: i32) -> i32 { (a >> b) + (a +% b) }\n",
            "machine spaced_gt(a: i32) -> bool { a > > 0 }\n",
            "machine op_demo() -> i32 { 1 + 2 }\n",
            "machine str_demo() -> str { \"hello\\nworld\" }\n",
        ];
        let mut token_scratch = TokenScratch::default();
        let mut non_trivia_scratch = source_lexer::NonTriviaBitmaskScratch::default();
        let mut ends = Vec::new();
        for pad in [0usize, 1, 31, 62, 63, 64, 65] {
            let prefix = " ".repeat(pad);
            for case in cases {
                let source: Arc<str> = format!("{prefix}{case}").into();
                let whole_tokens = lex_unit_reusing(&source, &mut token_scratch).unwrap();
                let mut whole_trees = SyntaxTrees::new(SourceId(1));
                let whole_res = parse_with_shared_source(
                    &mut whole_trees,
                    SourceId(1),
                    Arc::clone(&source),
                    &whole_tokens,
                );
                whole_tokens.recycle(&mut token_scratch);

                let index = source_lexer::index_unit_non_trivia_bitmask_reusing(
                    &source,
                    &mut non_trivia_scratch,
                )
                .unwrap();
                let non_trivia_tokens =
                    source_lexer::materialize_non_trivia_stream_with_ends_reusing(
                        &index,
                        &mut token_scratch,
                        &mut ends,
                    );
                let mut non_trivia_trees = SyntaxTrees::new(SourceId(1));
                let non_trivia_res = crate::parse_non_trivia_with_shared_source(
                    &mut non_trivia_trees,
                    SourceId(1),
                    Arc::clone(&source),
                    &non_trivia_tokens,
                    &ends,
                );
                non_trivia_tokens.recycle(&mut token_scratch);
                index.recycle(&mut non_trivia_scratch);

                match (whole_res, non_trivia_res) {
                    (Ok(w_roots), Ok(nt_roots)) => {
                        assert_eq!(
                            w_roots.items.len(),
                            nt_roots.items.len(),
                            "pad={pad} {case:?}"
                        );
                        assert_eq!(
                            whole_trees.table_counts(),
                            non_trivia_trees.table_counts(),
                            "pad={pad} {case:?}"
                        );
                    }
                    (Err(w_err), Err(nt_err)) => {
                        assert_eq!(w_err.source_span, nt_err.source_span, "pad={pad} {case:?}");
                    }
                    (w, nt) => panic!("Ok/Err mismatch pad={pad} {case:?}: whole={w:?} nt={nt:?}"),
                }
            }
        }
    }
}
