//! Differential equivalence tests and A/B throughput benchmark comparing the
//! legacy 32-byte `Vec<Token>` parse path against the zero-copy 5-byte/token
//! SoA `CompactTokenInput` parse path.

use source_lexer::{CompactTokenScratch, lex_unit_compact_reusing, lex_unit_reusing};
use source_parser::{CompactTokenInput, parse_compact_into, parse_into};
use source_text::SourceId;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;
use syntax_trees::SyntaxTrees;
use tokens::TokenScratch;

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(7)
        .expect("workspace root 7 levels above source-parser")
        .to_path_buf()
}

fn collect_omg_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_omg_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("omg") {
            out.push(path);
        }
    }
}

fn normalized_syntax_debug(syntax: &SyntaxTrees) -> String {
    let raw_debug = format!("{syntax:?}");
    let needle = "source: Handle { arena_index: 1, generation: ";
    let mut normalized_debug = String::with_capacity(raw_debug.len());
    let mut rest = raw_debug.as_str();
    while let Some(generation_prefix_offset) = rest.find(needle) {
        normalized_debug.push_str(&rest[..generation_prefix_offset + needle.len()]);
        let after = &rest[generation_prefix_offset + needle.len()..];
        if let Some(end) = after.find(' ') {
            normalized_debug.push('0');
            rest = &after[end..];
        } else {
            rest = after;
            break;
        }
    }
    normalized_debug.push_str(rest);
    normalized_debug
}

fn assert_identical_parse(source: &str, label: &str) {
    let shared: Arc<str> = Arc::from(source);
    let mut legacy_scratch = TokenScratch::default();
    let mut compact_scratch = CompactTokenScratch::default();

    let legacy_lex = lex_unit_reusing(&shared, &mut legacy_scratch);
    let compact_lex = lex_unit_compact_reusing(&shared, &mut compact_scratch);
    match (legacy_lex, compact_lex) {
        (Err(legacy_error), Err(compact_error)) => {
            assert_eq!(
                legacy_error.message, compact_error.message,
                "lex error mismatch on {label}"
            );
            assert_eq!(
                legacy_error.span, compact_error.span,
                "lex error span mismatch on {label}"
            );
        }
        (Ok(legacy_tokens), Ok(compact_tokens)) => {
            let mut legacy_syntax = SyntaxTrees::new(SourceId(1));
            let legacy_result = parse_into(&mut legacy_syntax, SourceId(1), &legacy_tokens);

            let mut compact_syntax = SyntaxTrees::new(SourceId(1));
            let literal_lookup = |index: usize| compact_tokens.literal_bytes(index);
            let compact_input = CompactTokenInput::new(
                compact_tokens.source_text(),
                compact_tokens.kinds_raw(),
                compact_tokens.starts(),
                &literal_lookup,
            );
            let compact_result = parse_compact_into(
                &mut compact_syntax,
                SourceId(1),
                Some(shared.clone()),
                &compact_input,
            );

            match (legacy_result, compact_result) {
                (Ok(legacy_roots), Ok(compact_roots)) => {
                    assert_eq!(
                        legacy_roots.items, compact_roots.items,
                        "root items mismatch on {label}"
                    );
                    assert_eq!(
                        legacy_roots.import_range, compact_roots.import_range,
                        "import_range mismatch on {label}"
                    );
                    assert_eq!(
                        normalized_syntax_debug(&legacy_syntax),
                        normalized_syntax_debug(&compact_syntax),
                        "SyntaxTrees mismatch on {label}"
                    );
                }
                (Err(legacy_error), Err(compact_error)) => {
                    assert_eq!(
                        legacy_error.kind, compact_error.kind,
                        "parse error kind mismatch on {label}"
                    );
                    assert_eq!(
                        legacy_error.message, compact_error.message,
                        "parse error message mismatch on {label}"
                    );
                    assert_eq!(
                        legacy_error.source_span, compact_error.source_span,
                        "parse error span mismatch on {label}"
                    );
                }
                (legacy, compact) => {
                    panic!(
                        "parse outcome mismatch on {label}: legacy={legacy:?} compact={compact:?}"
                    );
                }
            }
        }
        (legacy, compact) => {
            panic!("lex outcome mismatch on {label}: legacy={legacy:?} compact={compact:?}");
        }
    }
}

#[test]
fn compact_parser_matches_legacy_on_positive_and_negative_cases() {
    let cases = [
        ("empty", ""),
        ("comments_only", "// line\n/* block */\n"),
        (
            "machine_and_strings",
            "use {core}/text.omg as text;\n\
             public machine demo(x: u64, y: u64) -> u64\n\
             requires x >= 0\n\
             ensures result >= x\n\
             {\n\
                 let msg = \"hello\\nworld\";\n\
                 let shifted = x >> 1;\n\
                 let wrapped = x +% y;\n\
                 return wrapped;\n\
             }\n",
        ),
        (
            "negative_missing_semicolon",
            "machine broken() -> u64 { let x = 1 return x; }",
        ),
        (
            "negative_unexpected_eof",
            "machine truncated(x: u64) -> u64 {",
        ),
        (
            "negative_invalid_integer",
            "machine bad_int() -> u64 { return 0x; }",
        ),
    ];
    for (label, source) in cases {
        assert_identical_parse(source, label);
    }
}

#[test]
fn compact_parser_matches_legacy_on_entire_source_corpus() {
    let source_dir = workspace_root().join("source");
    let mut files = Vec::new();
    collect_omg_files(&source_dir, &mut files);
    assert!(
        files.len() > 100,
        "expected full source/ corpus, found {} files",
        files.len()
    );
    for path in &files {
        let text = std::fs::read_to_string(path).expect("read corpus file");
        assert_identical_parse(&text, &path.display().to_string());
    }
}

#[test]
#[ignore = "A/B performance benchmark; run with --release -- --ignored --nocapture"]
fn bench_compact_vs_legacy_source_corpus() {
    let source_dir = workspace_root().join("source");
    let mut paths = Vec::new();
    collect_omg_files(&source_dir, &mut paths);
    let files: Vec<Arc<str>> = paths
        .iter()
        .map(|p| Arc::from(std::fs::read_to_string(p).expect("read corpus file")))
        .collect();
    let total_bytes: usize = files.iter().map(|s| s.len()).sum();
    let total_mib = total_bytes as f64 / (1024.0 * 1024.0);

    // Warmup & verify 100% identical ASTs across the full corpus first.
    let mut total_tokens = 0usize;
    let mut legacy_scratch = TokenScratch::default();
    let mut compact_scratch = CompactTokenScratch::default();
    let mut max_file_tokens = 0usize;
    for (file_index, source) in files.iter().enumerate() {
        let legacy_tokens = lex_unit_reusing(source, &mut legacy_scratch).expect("legacy lex");
        let compact_tokens =
            lex_unit_compact_reusing(source, &mut compact_scratch).expect("compact lex");
        assert_eq!(legacy_tokens.len(), compact_tokens.len());
        total_tokens += compact_tokens.len();
        max_file_tokens = max_file_tokens.max(compact_tokens.len());

        let mut legacy_syntax = SyntaxTrees::new(SourceId(file_index));
        let legacy_roots = parse_into(&mut legacy_syntax, SourceId(file_index), &legacy_tokens)
            .expect("legacy parse");

        let mut compact_syntax = SyntaxTrees::new(SourceId(file_index));
        let literal_lookup = |token_index: usize| compact_tokens.literal_bytes(token_index);
        let compact_input = CompactTokenInput::new(
            compact_tokens.source_text(),
            compact_tokens.kinds_raw(),
            compact_tokens.starts(),
            &literal_lookup,
        );
        let compact_roots = parse_compact_into(
            &mut compact_syntax,
            SourceId(file_index),
            Some(source.clone()),
            &compact_input,
        )
        .expect("compact parse");
        assert_eq!(legacy_roots.items, compact_roots.items);
        assert_eq!(
            normalized_syntax_debug(&legacy_syntax),
            normalized_syntax_debug(&compact_syntax),
            "AST mismatch on file {file_index}"
        );

        legacy_tokens.recycle(&mut legacy_scratch);
        compact_tokens.recycle(&mut compact_scratch);
    }

    const ROUNDS: usize = 5;

    // Interleaved 1T A/B: Legacy Vec<Token> vs Compact 5 B/token SoA
    let mut legacy_1t_lex_best = f64::INFINITY;
    let mut legacy_1t_parse_best = f64::INFINITY;
    let mut legacy_1t_total_best = f64::INFINITY;
    let mut compact_1t_lex_best = f64::INFINITY;
    let mut compact_1t_parse_best = f64::INFINITY;
    let mut compact_1t_total_best = f64::INFINITY;
    let mut legacy_1t_roots = 0usize;
    let mut compact_1t_roots = 0usize;

    for round in 0..ROUNDS {
        // Legacy
        {
            let mut scratch = TokenScratch::default();
            let mut lex_secs = 0.0f64;
            let mut parse_secs = 0.0f64;
            let mut roots_sum = 0usize;
            let t_all = Instant::now();
            for (file_index, source) in files.iter().enumerate() {
                let tl = Instant::now();
                let tokens = lex_unit_reusing(black_box(source), &mut scratch).unwrap();
                lex_secs += tl.elapsed().as_secs_f64();

                let tp = Instant::now();
                let mut syntax = SyntaxTrees::new(SourceId(file_index));
                syntax.reserve_for_source_bytes(source.len());
                let roots = parse_into(&mut syntax, SourceId(file_index), &tokens).unwrap();
                parse_secs += tp.elapsed().as_secs_f64();

                roots_sum += roots.items.len();
                black_box(&syntax);
                tokens.recycle(&mut scratch);
            }
            let total_secs = t_all.elapsed().as_secs_f64();
            legacy_1t_lex_best = legacy_1t_lex_best.min(lex_secs);
            legacy_1t_parse_best = legacy_1t_parse_best.min(parse_secs);
            legacy_1t_total_best = legacy_1t_total_best.min(total_secs);
            legacy_1t_roots = roots_sum;
            println!(
                "  [1T round {}] Legacy : total={:.2}ms (lex={:.2}ms, parse={:.2}ms)",
                round + 1,
                total_secs * 1e3,
                lex_secs * 1e3,
                parse_secs * 1e3
            );
        }

        // Compact
        {
            let mut scratch = CompactTokenScratch::default();
            let mut lex_secs = 0.0f64;
            let mut parse_secs = 0.0f64;
            let mut roots_sum = 0usize;
            let t_all = Instant::now();
            for (file_index, source) in files.iter().enumerate() {
                let tl = Instant::now();
                let tokens = lex_unit_compact_reusing(black_box(source), &mut scratch).unwrap();
                lex_secs += tl.elapsed().as_secs_f64();

                let tp = Instant::now();
                let mut syntax = SyntaxTrees::new(SourceId(file_index));
                syntax.reserve_for_source_bytes(source.len());
                let literal_lookup = |i: usize| tokens.literal_bytes(i);
                let compact = CompactTokenInput::new(
                    tokens.source_text(),
                    tokens.kinds_raw(),
                    tokens.starts(),
                    &literal_lookup,
                );
                let roots = parse_compact_into(
                    &mut syntax,
                    SourceId(file_index),
                    Some(source.clone()),
                    &compact,
                )
                .unwrap();
                parse_secs += tp.elapsed().as_secs_f64();

                roots_sum += roots.items.len();
                black_box(&syntax);
                tokens.recycle(&mut scratch);
            }
            let total_secs = t_all.elapsed().as_secs_f64();
            compact_1t_lex_best = compact_1t_lex_best.min(lex_secs);
            compact_1t_parse_best = compact_1t_parse_best.min(parse_secs);
            compact_1t_total_best = compact_1t_total_best.min(total_secs);
            compact_1t_roots = roots_sum;
            println!(
                "  [1T round {}] Compact: total={:.2}ms (lex={:.2}ms, parse={:.2}ms)",
                round + 1,
                total_secs * 1e3,
                lex_secs * 1e3,
                parse_secs * 1e3
            );
        }
    }
    assert_eq!(legacy_1t_roots, compact_1t_roots);

    // Interleaved 10T Parallel Legacy vs Compact
    let threads = 10usize.min(
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1),
    );
    let chunk_size = files.len().div_ceil(threads);

    let mut legacy_mt_best = f64::INFINITY;
    let mut compact_mt_best = f64::INFINITY;
    for _ in 0..ROUNDS {
        let t0 = Instant::now();
        std::thread::scope(|s| {
            for (t_idx, chunk) in files.chunks(chunk_size).enumerate() {
                s.spawn(move || {
                    let mut scratch = TokenScratch::default();
                    let mut sum = 0usize;
                    for (local_i, source) in chunk.iter().enumerate() {
                        let id = SourceId(t_idx * chunk_size + local_i);
                        let tokens = lex_unit_reusing(black_box(source), &mut scratch).unwrap();
                        let mut syntax = SyntaxTrees::new(id);
                        syntax.reserve_for_source_bytes(source.len());
                        let roots = parse_into(&mut syntax, id, &tokens).unwrap();
                        sum += roots.items.len();
                        black_box(&syntax);
                        tokens.recycle(&mut scratch);
                    }
                    black_box(sum);
                });
            }
        });
        legacy_mt_best = legacy_mt_best.min(t0.elapsed().as_secs_f64());

        let t0 = Instant::now();
        std::thread::scope(|s| {
            for (t_idx, chunk) in files.chunks(chunk_size).enumerate() {
                s.spawn(move || {
                    let mut scratch = CompactTokenScratch::default();
                    let mut sum = 0usize;
                    for (local_i, source) in chunk.iter().enumerate() {
                        let id = SourceId(t_idx * chunk_size + local_i);
                        let tokens =
                            lex_unit_compact_reusing(black_box(source), &mut scratch).unwrap();
                        let mut syntax = SyntaxTrees::new(id);
                        syntax.reserve_for_source_bytes(source.len());
                        let literal_lookup = |i: usize| tokens.literal_bytes(i);
                        let compact = CompactTokenInput::new(
                            tokens.source_text(),
                            tokens.kinds_raw(),
                            tokens.starts(),
                            &literal_lookup,
                        );
                        let roots =
                            parse_compact_into(&mut syntax, id, Some(source.clone()), &compact)
                                .unwrap();
                        sum += roots.items.len();
                        black_box(&syntax);
                        tokens.recycle(&mut scratch);
                    }
                    black_box(sum);
                });
            }
        });
        compact_mt_best = compact_mt_best.min(t0.elapsed().as_secs_f64());
    }

    let legacy_token_traffic_mib =
        (total_tokens * std::mem::size_of::<tokens::Token>()) as f64 / (1024.0 * 1024.0);
    let compact_token_traffic_mib = (total_tokens * 5) as f64 / (1024.0 * 1024.0);

    println!("\n=== Lex+Parse A/B Benchmark (source/ corpus) ===");
    println!(
        "Corpus: {} files, {:.2} MiB, {} tokens (max file: {} tokens), 100% AST identical",
        files.len(),
        total_mib,
        total_tokens,
        max_file_tokens
    );
    println!(
        "Token buffer traffic: Legacy Vec<Token> ({} B/tok) = {:.2} MiB vs Compact SoA (5 B/tok) = {:.2} MiB ({:.2}x reduction)",
        std::mem::size_of::<tokens::Token>(),
        legacy_token_traffic_mib,
        compact_token_traffic_mib,
        legacy_token_traffic_mib / compact_token_traffic_mib
    );
    println!(
        "1T Lex only:    Legacy = {:.2} ms ({:.1} MiB/s) | Compact = {:.2} ms ({:.1} MiB/s) | Speedup = {:.2}x",
        legacy_1t_lex_best * 1e3,
        total_mib / legacy_1t_lex_best,
        compact_1t_lex_best * 1e3,
        total_mib / compact_1t_lex_best,
        legacy_1t_lex_best / compact_1t_lex_best
    );
    println!(
        "1T Parse only:  Legacy = {:.2} ms ({:.1} MiB/s) | Compact = {:.2} ms ({:.1} MiB/s) | Speedup = {:.2}x",
        legacy_1t_parse_best * 1e3,
        total_mib / legacy_1t_parse_best,
        compact_1t_parse_best * 1e3,
        total_mib / compact_1t_parse_best,
        legacy_1t_parse_best / compact_1t_parse_best
    );
    println!(
        "1T Lex+Parse:   Legacy = {:.2} ms ({:.1} MiB/s) | Compact = {:.2} ms ({:.1} MiB/s) | Speedup = {:.2}x",
        legacy_1t_total_best * 1e3,
        total_mib / legacy_1t_total_best,
        compact_1t_total_best * 1e3,
        total_mib / compact_1t_total_best,
        legacy_1t_total_best / compact_1t_total_best
    );
    println!(
        "{}T Lex+Parse:  Legacy = {:.2} ms ({:.1} MiB/s) | Compact = {:.2} ms ({:.1} MiB/s) | Speedup = {:.2}x",
        threads,
        legacy_mt_best * 1e3,
        total_mib / legacy_mt_best,
        compact_mt_best * 1e3,
        total_mib / compact_mt_best,
        legacy_mt_best / compact_mt_best
    );
}
