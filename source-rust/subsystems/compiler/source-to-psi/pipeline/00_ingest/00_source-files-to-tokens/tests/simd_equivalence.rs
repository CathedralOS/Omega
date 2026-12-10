use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::Instant;

use source_lexer::{
    CompactTokenScratch, CompactTokenStream, ParallelCompactScratch, lex_unit_compact_reusing,
    lex_unit_reusing, lex_unit_scalar_oracle, lex_units_compact_parallel,
    lex_units_compact_parallel_reusing, lex_units_parallel,
};
use tokens::{TokenScratch, TokenStream};

fn collect_omg_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_omg_files(&path, out);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("omg") {
            out.push(path);
        }
    }
}

fn repo_source_dir() -> PathBuf {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest
        .ancestors()
        .nth(7)
        .expect("workspace root 7 levels above source-lexer");
    repo_root.join("source")
}

fn load_real_omega_corpus_files() -> (String, Vec<String>) {
    let mut files = Vec::new();
    collect_omg_files(&repo_source_dir(), &mut files);
    files.sort();

    let mut corpus = String::new();
    let mut valid_files = Vec::new();
    let mut scratch = TokenScratch::default();
    for path in &files {
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        if let Ok(stream) = lex_unit_reusing(&text, &mut scratch) {
            stream.recycle(&mut scratch);
            corpus.push_str(&text);
            corpus.push('\n');
            valid_files.push(text);
        }
    }
    (corpus, valid_files)
}

fn fingerprint_stream(stream: &TokenStream<'_>) -> u64 {
    let mut hasher = DefaultHasher::new();
    stream.len().hash(&mut hasher);
    for token in stream.iter() {
        format!("{:?}", token.kind).hash(&mut hasher);
        token.span.start.hash(&mut hasher);
        token.span.end.hash(&mut hasher);
        if let Some(bytes) = stream.literal_bytes(token) {
            bytes.as_ref().hash(&mut hasher);
        } else {
            stream.spelling(token).as_bytes().hash(&mut hasher);
        }
    }
    hasher.finish()
}

fn fingerprint_compact_stream(stream: &CompactTokenStream<'_>) -> u64 {
    let mut hasher = DefaultHasher::new();
    stream.len().hash(&mut hasher);
    for i in 0..stream.len() {
        let kind = stream.kind(i);
        let span = stream.span(i);
        format!("{kind:?}").hash(&mut hasher);
        span.start.hash(&mut hasher);
        span.end.hash(&mut hasher);
        if let Some(bytes) = stream.literal_bytes(i) {
            bytes.hash(&mut hasher);
        } else {
            stream.spelling(i).as_bytes().hash(&mut hasher);
        }
    }
    hasher.finish()
}

fn assert_compact_matches_scalar(
    compact: &CompactTokenStream<'_>,
    scalar: &TokenStream<'_>,
    context: &str,
) {
    assert_eq!(
        compact.len(),
        scalar.len(),
        "compact vs scalar token count mismatch on {context}"
    );
    for (i, token) in scalar.iter().enumerate() {
        assert_eq!(
            compact.kind(i),
            token.kind,
            "compact vs scalar kind mismatch at token {i} on {context}"
        );
        assert_eq!(
            compact.span(i),
            token.span,
            "compact vs scalar span mismatch at token {i} on {context}"
        );
        let expected_bytes = scalar.literal_bytes(token);
        assert_eq!(
            compact.literal_bytes(i),
            expected_bytes.as_deref(),
            "compact vs scalar literal_bytes mismatch at token {i} on {context}"
        );
    }
}

#[test]
fn parallel_compact_and_standard_lexers_match_scalar_oracle_on_real_omega_sources() {
    let (_corpus, files) = load_real_omega_corpus_files();
    assert!(!files.is_empty(), "expected .omg files under source/");
    let refs: Vec<&str> = files.iter().map(String::as_str).collect();

    let compact_streams =
        lex_units_compact_parallel(&refs, 0).expect("parallel compact lex must succeed");
    let standard_streams =
        lex_units_parallel(&refs, 0).expect("parallel standard lex must succeed");
    assert_eq!(compact_streams.len(), refs.len());
    assert_eq!(standard_streams.len(), refs.len());

    let mut scratch_scalar = TokenScratch::default();
    for (idx, ((&src, compact), standard)) in refs
        .iter()
        .zip(compact_streams.iter())
        .zip(standard_streams.iter())
        .enumerate()
    {
        let scalar = lex_unit_scalar_oracle(src, &mut scratch_scalar)
            .expect("valid corpus file must lex with scalar oracle");
        assert_eq!(
            standard, &scalar,
            "parallel standard vs scalar mismatch at file index {idx}"
        );
        assert_compact_matches_scalar(compact, &scalar, &format!("parallel file {idx}"));
        scalar.recycle(&mut scratch_scalar);
    }

    // Verify deterministic lowest-index error reporting when multiple files fail in parallel.
    let bad_batch = ["let ok = 1;", "let bad1 = `x`;", "let bad2 = \0;"];
    let err_compact = lex_units_compact_parallel(&bad_batch, 4).unwrap_err();
    let err_std = lex_units_parallel(&bad_batch, 4).unwrap_err();
    let expected = lex_unit_scalar_oracle(bad_batch[1], &mut scratch_scalar).unwrap_err();
    assert_eq!(err_compact, (1, expected.clone()));
    assert_eq!(err_std, (1, expected));
}

#[test]
fn compact_lexer_matches_scalar_oracle_on_real_omega_sources() {
    let mut files = Vec::new();
    collect_omg_files(&repo_source_dir(), &mut files);
    files.sort();
    assert!(!files.is_empty(), "expected .omg files under source/");

    let mut scratch_compact = CompactTokenScratch::default();
    let mut scratch_scalar = TokenScratch::default();
    let mut checked_files = 0usize;
    let mut checked_tokens = 0usize;

    for path in &files {
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        let compact_res = lex_unit_compact_reusing(&text, &mut scratch_compact);
        let scalar_res = lex_unit_scalar_oracle(&text, &mut scratch_scalar);
        match (compact_res, scalar_res) {
            (Ok(compact), Ok(scalar)) => {
                assert_compact_matches_scalar(&compact, &scalar, &path.display().to_string());
                checked_tokens += compact.len();
                compact.recycle(&mut scratch_compact);
                scalar.recycle(&mut scratch_scalar);
            }
            (Err(c_err), Err(s_err)) => {
                assert_eq!(
                    c_err, s_err,
                    "compact vs scalar error mismatch on {}",
                    path.display()
                );
            }
            (c, s) => panic!(
                "compact vs scalar Ok/Err mismatch on {}: compact={:?} scalar={:?}",
                path.display(),
                c.err(),
                s.err()
            ),
        }
        checked_files += 1;
    }
    assert!(checked_files > 0 && checked_tokens > 0);
}

#[test]
fn simd_and_scalar_lexers_agree_on_real_omega_sources() {
    let mut files = Vec::new();
    collect_omg_files(&repo_source_dir(), &mut files);
    files.sort();
    assert!(!files.is_empty(), "expected .omg files under source/");

    let mut scratch_simd = TokenScratch::default();
    let mut scratch_scalar = TokenScratch::default();
    let mut checked_files = 0usize;
    let mut checked_tokens = 0usize;

    for path in &files {
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        let simd_res = lex_unit_reusing(&text, &mut scratch_simd);
        let scalar_res = lex_unit_scalar_oracle(&text, &mut scratch_scalar);
        assert_eq!(
            simd_res,
            scalar_res,
            "SIMD vs scalar mismatch on {}",
            path.display()
        );
        if let Ok(stream) = simd_res {
            checked_tokens += stream.len();
            stream.recycle(&mut scratch_simd);
        }
        if let Ok(stream) = scalar_res {
            stream.recycle(&mut scratch_scalar);
        }
        checked_files += 1;
    }
    assert!(checked_files > 0 && checked_tokens > 0);
}

#[test]
fn simd_and_scalar_lexers_agree_on_tricky_boundaries_utf8_comments_and_escapes() {
    let mut scratch_simd = TokenScratch::default();
    let mut scratch_compact = CompactTokenScratch::default();
    let mut scratch_scalar = TokenScratch::default();

    let tricky_cases = [
        // All 28 keywords, including 2-byte, 8-byte, 10-byte, and 18-byte
        "as calling_convention capability contains data else false foreign host if let library loop machine match owns platform public return self state struct target transition true use when while",
        // Keyword near-misses and mixed case
        "AS If calling_convention_2 capability_x transition_y _if return1 self_",
        // Punctuation (1-, 2-, 3-byte, touching >>, :::, &&&, |:, ->=, <<= ..=, dots, ranges)
        "+% +| +! += + -% -| -! -> ->= -= - *% *| *! *= * /% /| /! /= / %% %| %! %= % <<% <<| <<! <<= << <= < ::: :: |: :< : ..= .. . === == = != ! >= > >> \\ $ @ &&& && & || | ' ^ , # { [ ( } ] ) ; ? ~",
        // Numeric literals mixed with digit-suffixed identifiers (u32: 0, x1::1, etc.)
        "0 1 42 123456 0xDEAD_BEEF_u64 0b1010_0101 0o755 1.5 .5 1. 1..2 1e10 1.2e-3_f64 0x 1e u32: 0 u64::1 i32 = 42",
        // Strings with escapes and UTF-8
        "\"\" \"hello\" \"café\\n\\r\\t\\0\\\"\\\\\\x41\\xff\" \"😀文\"",
        // Comments (line, CRLF, UTF-8, nested block)
        "// line café\nnext // crlf\r\n/* outer /* inner 😀 */ end */ // eof",
        // Raw string refusals and valid r identifiers
        "r\"raw\"",
        "r#\"raw\"#",
        "r###\"raw\"###",
        "r r_ident r# not_quote",
        // Errors: unterminated string, raw newline, bad escape, unterminated block comment, non-ASCII, NUL, BOM
        "\"unterminated",
        "\"raw\nnewline\"",
        "\"raw\rnewline\"",
        "\"\\u1234\"",
        "\"\\xZZ\"",
        "\"\\q\"",
        "/* unterminated /* nested */",
        "é_invalid",
        "\u{FEFF}let x = 1;",
        "let x = \0;",
        "`backtick`",
    ];

    for pad in [
        0usize, 1, 14, 15, 16, 17, 30, 31, 32, 33, 61, 62, 63, 64, 65, 70, 71, 72, 73, 127, 128,
    ] {
        let prefix = " ".repeat(pad);
        for case in tricky_cases {
            let input = format!("{prefix}{case} tail_ident 99");
            let simd_res = lex_unit_reusing(&input, &mut scratch_simd);
            let compact_res = lex_unit_compact_reusing(&input, &mut scratch_compact);
            let scalar_res = lex_unit_scalar_oracle(&input, &mut scratch_scalar);
            assert_eq!(
                simd_res, scalar_res,
                "SIMD vs scalar mismatch at pad={pad}, case={case:?}"
            );
            match (&compact_res, &scalar_res) {
                (Ok(compact), Ok(scalar)) => {
                    assert_compact_matches_scalar(
                        compact,
                        scalar,
                        &format!("pad={pad}, case={case:?}"),
                    );
                }
                (Err(c_err), Err(s_err)) => {
                    assert_eq!(
                        c_err, s_err,
                        "compact vs scalar error mismatch at pad={pad}, case={case:?}"
                    );
                }
                _ => panic!("compact vs scalar Ok/Err mismatch at pad={pad}, case={case:?}"),
            }
            if let Ok(s) = simd_res {
                s.recycle(&mut scratch_simd);
            }
            if let Ok(c) = compact_res {
                c.recycle(&mut scratch_compact);
            }
            if let Ok(s) = scalar_res {
                s.recycle(&mut scratch_scalar);
            }
        }
    }
}

#[test]
#[ignore = "manual throughput benchmark"]
fn bench_lexer_throughput() {
    let (corpus, files) = load_real_omega_corpus_files();
    let valid_files = files.len();
    let file_refs: Vec<&str> = files.iter().map(String::as_str).collect();
    let file_bytes: f64 = file_refs.iter().map(|s| s.len() as f64).sum();
    assert!(
        !corpus.is_empty(),
        "expected real .omg corpus under source/"
    );
    let bytes = corpus.len() as f64;

    let mut scratch = TokenScratch::default();
    let initial = lex_unit_reusing(&corpus, &mut scratch).expect("corpus must lex");
    let token_count = initial.len();
    let fp = fingerprint_stream(&initial);
    initial.recycle(&mut scratch);

    let mut compact_scratch = CompactTokenScratch::default();
    let compact_init =
        lex_unit_compact_reusing(&corpus, &mut compact_scratch).expect("compact corpus must lex");
    assert_eq!(compact_init.len(), token_count);
    let compact_fp = fingerprint_compact_stream(&compact_init);
    assert_eq!(compact_fp, fp, "compact fingerprint must match Vec<Token>");
    compact_init.recycle(&mut compact_scratch);

    // Warmup both
    for _ in 0..5 {
        let stream = lex_unit_reusing(black_box(&corpus), &mut scratch).unwrap();
        black_box(stream.as_slice());
        stream.recycle(&mut scratch);

        let cstream = lex_unit_compact_reusing(black_box(&corpus), &mut compact_scratch).unwrap();
        black_box(cstream.kinds_raw());
        black_box(cstream.starts());
        cstream.recycle(&mut compact_scratch);
    }

    let reps = 25;
    let mut durations_ns = Vec::with_capacity(reps);
    let mut compact_durations_ns = Vec::with_capacity(reps);
    for _ in 0..reps {
        let start = Instant::now();
        let stream = lex_unit_reusing(black_box(&corpus), &mut scratch).unwrap();
        let len = black_box(stream.len());
        let elapsed = start.elapsed().as_nanos() as u64;
        assert_eq!(len, token_count);
        stream.recycle(&mut scratch);
        durations_ns.push(elapsed);

        let cstart = Instant::now();
        let cstream = lex_unit_compact_reusing(black_box(&corpus), &mut compact_scratch).unwrap();
        let clen = black_box(cstream.len());
        let celapsed = cstart.elapsed().as_nanos() as u64;
        assert_eq!(clen, token_count);
        cstream.recycle(&mut compact_scratch);
        compact_durations_ns.push(celapsed);
    }

    durations_ns.sort_unstable();
    let min_ns = durations_ns[0] as f64;
    let max_ns = durations_ns[durations_ns.len() - 1] as f64;
    let avg_ns = durations_ns.iter().map(|&n| n as f64).sum::<f64>() / (reps as f64);

    compact_durations_ns.sort_unstable();
    let c_min = compact_durations_ns[0] as f64;
    let c_max = compact_durations_ns[compact_durations_ns.len() - 1] as f64;
    let c_avg = compact_durations_ns.iter().map(|&n| n as f64).sum::<f64>() / (reps as f64);

    let to_mibs = |ns: f64| (bytes / (1024.0 * 1024.0)) / (ns / 1e9);
    let to_gibs = |ns: f64| (bytes / (1024.0 * 1024.0 * 1024.0)) / (ns / 1e9);

    eprintln!(
        "CORPUS: {valid_files} files, {:.2} MiB ({} bytes), {token_count} tokens, fingerprint={fp:#018x}",
        bytes / (1024.0 * 1024.0),
        corpus.len()
    );
    eprintln!(
        "VEC<TOKEN> (25 reps): min={:.1} MiB/s ({:.3} GiB/s) | avg={:.1} MiB/s ({:.3} GiB/s) | max={:.1} MiB/s ({:.3} GiB/s) | min_ms={:.2} avg_ms={:.2} ns/tok={:.2}",
        to_mibs(max_ns),
        to_gibs(max_ns),
        to_mibs(avg_ns),
        to_gibs(avg_ns),
        to_mibs(min_ns),
        to_gibs(min_ns),
        min_ns / 1e6,
        avg_ns / 1e6,
        avg_ns / (token_count as f64),
    );
    eprintln!(
        "COMPACT 1T (25 reps): min={:.1} MiB/s ({:.3} GiB/s) | avg={:.1} MiB/s ({:.3} GiB/s) | max={:.1} MiB/s ({:.3} GiB/s) | min_ms={:.2} avg_ms={:.2} ns/tok={:.2} | ratio={:.2}x",
        to_mibs(c_max),
        to_gibs(c_max),
        to_mibs(c_avg),
        to_gibs(c_avg),
        to_mibs(c_min),
        to_gibs(c_min),
        c_min / 1e6,
        c_avg / 1e6,
        c_avg / (token_count as f64),
        min_ns / c_min,
    );

    // Scalar oracle baseline (5 reps) on the same corpus for apples-to-apples comparison.
    let scalar_reps = 5;
    let mut scalar_durations_ns = Vec::with_capacity(scalar_reps);
    for _ in 0..scalar_reps {
        let sstart = Instant::now();
        let sstream = lex_unit_scalar_oracle(black_box(&corpus), &mut scratch).unwrap();
        let slen = black_box(sstream.len());
        let selapsed = sstart.elapsed().as_nanos() as u64;
        assert_eq!(slen, token_count);
        sstream.recycle(&mut scratch);
        scalar_durations_ns.push(selapsed);
    }
    scalar_durations_ns.sort_unstable();
    let s_min = scalar_durations_ns[0] as f64;
    let s_max = scalar_durations_ns[scalar_durations_ns.len() - 1] as f64;
    let s_avg =
        scalar_durations_ns.iter().map(|&n| n as f64).sum::<f64>() / (scalar_reps as f64);
    eprintln!(
        "SCALAR 1T  ( 5 reps): min={:.1} MiB/s ({:.3} GiB/s) | avg={:.1} MiB/s ({:.3} GiB/s) | max={:.1} MiB/s ({:.3} GiB/s) | min_ms={:.2} avg_ms={:.2} ns/tok={:.2}",
        to_mibs(s_max),
        to_gibs(s_max),
        to_mibs(s_avg),
        to_gibs(s_avg),
        to_mibs(s_min),
        to_gibs(s_min),
        s_min / 1e6,
        s_avg / 1e6,
        s_avg / (token_count as f64),
    );

    // Multi-core parallel corpus benchmarks on the individual real .omg files.
    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let mut par_scratch = ParallelCompactScratch::default();
    let par_init = lex_units_compact_parallel_reusing(&file_refs, threads, &mut par_scratch)
        .expect("parallel compact corpus must lex");
    let file_tokens: usize = par_init.iter().map(CompactTokenStream::len).sum();
    par_scratch.recycle(par_init);

    // Warmup
    for _ in 0..3 {
        let streams =
            lex_units_compact_parallel_reusing(black_box(&file_refs), threads, &mut par_scratch)
                .unwrap();
        black_box(streams.len());
        par_scratch.recycle(streams);
    }

    let mut par_reusing_ns = Vec::with_capacity(reps);
    let mut par_fresh_ns = Vec::with_capacity(reps);
    let mut par_vec_ns = Vec::with_capacity(reps);
    for _ in 0..reps {
        let t0 = Instant::now();
        let streams =
            lex_units_compact_parallel_reusing(black_box(&file_refs), threads, &mut par_scratch)
                .unwrap();
        let tok_sum: usize = black_box(streams.iter().map(CompactTokenStream::len).sum());
        let dt = t0.elapsed().as_nanos() as u64;
        assert_eq!(tok_sum, file_tokens);
        par_scratch.recycle(streams);
        par_reusing_ns.push(dt);

        let t1 = Instant::now();
        let streams_fresh = lex_units_compact_parallel(black_box(&file_refs), threads).unwrap();
        let tok_sum_fresh: usize =
            black_box(streams_fresh.iter().map(CompactTokenStream::len).sum());
        let dt_fresh = t1.elapsed().as_nanos() as u64;
        assert_eq!(tok_sum_fresh, file_tokens);
        drop(streams_fresh);
        par_fresh_ns.push(dt_fresh);

        let t2 = Instant::now();
        let streams_vec = lex_units_parallel(black_box(&file_refs), threads).unwrap();
        let tok_sum_vec: usize = black_box(streams_vec.iter().map(|s| s.len()).sum());
        let dt_vec = t2.elapsed().as_nanos() as u64;
        assert_eq!(tok_sum_vec, file_tokens);
        drop(streams_vec);
        par_vec_ns.push(dt_vec);
    }

    let report_mt = |label: &str, mut times: Vec<u64>| {
        times.sort_unstable();
        let mn = times[0] as f64;
        let mx = times[times.len() - 1] as f64;
        let av = times.iter().map(|&n| n as f64).sum::<f64>() / (times.len() as f64);
        let mibs = |ns: f64| (file_bytes / (1024.0 * 1024.0)) / (ns / 1e9);
        let gibs = |ns: f64| (file_bytes / (1024.0 * 1024.0 * 1024.0)) / (ns / 1e9);
        eprintln!(
            "{label} ({threads}T, {reps} reps): min={:.1} MiB/s ({:.3} GiB/s) | avg={:.1} MiB/s ({:.3} GiB/s) | max={:.1} MiB/s ({:.3} GiB/s) | min_ms={:.2} avg_ms={:.2} ns/tok={:.2}",
            mibs(mx),
            gibs(mx),
            mibs(av),
            gibs(av),
            mibs(mn),
            gibs(mn),
            mn / 1e6,
            av / 1e6,
            av / (file_tokens as f64),
        );
    };

    report_mt("COMPACT MT (reuse)", par_reusing_ns);
    report_mt("COMPACT MT (fresh)", par_fresh_ns);
    report_mt("VEC<TOK> MT (fresh)", par_vec_ns);
}
