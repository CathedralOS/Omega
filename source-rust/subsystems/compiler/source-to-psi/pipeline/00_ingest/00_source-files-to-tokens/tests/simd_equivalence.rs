use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::Instant;

use source_lexer::{lex_unit_reusing, lex_unit_scalar_oracle};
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

fn load_real_omega_corpus() -> (String, usize) {
    let mut files = Vec::new();
    collect_omg_files(&repo_source_dir(), &mut files);
    files.sort();

    let mut corpus = String::new();
    let mut valid_files = 0usize;
    let mut scratch = TokenScratch::default();
    for path in &files {
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        if let Ok(stream) = lex_unit_reusing(&text, &mut scratch) {
            stream.recycle(&mut scratch);
            corpus.push_str(&text);
            corpus.push('\n');
            valid_files += 1;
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
            let scalar_res = lex_unit_scalar_oracle(&input, &mut scratch_scalar);
            assert_eq!(
                simd_res, scalar_res,
                "SIMD vs scalar mismatch at pad={pad}, case={case:?}"
            );
            if let Ok(s) = simd_res {
                s.recycle(&mut scratch_simd);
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
    let (corpus, valid_files) = load_real_omega_corpus();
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

    // Warmup
    for _ in 0..5 {
        let stream = lex_unit_reusing(black_box(&corpus), &mut scratch).unwrap();
        black_box(stream.as_slice());
        stream.recycle(&mut scratch);
    }

    let reps = 25;
    let mut durations_ns = Vec::with_capacity(reps);
    for _ in 0..reps {
        let start = Instant::now();
        let stream = lex_unit_reusing(black_box(&corpus), &mut scratch).unwrap();
        let len = black_box(stream.len());
        let elapsed = start.elapsed().as_nanos() as u64;
        assert_eq!(len, token_count);
        stream.recycle(&mut scratch);
        durations_ns.push(elapsed);
    }

    durations_ns.sort_unstable();
    let min_ns = durations_ns[0] as f64;
    let max_ns = durations_ns[durations_ns.len() - 1] as f64;
    let avg_ns = durations_ns.iter().map(|&n| n as f64).sum::<f64>() / (reps as f64);

    let to_mibs = |ns: f64| (bytes / (1024.0 * 1024.0)) / (ns / 1e9);
    let to_gibs = |ns: f64| (bytes / (1024.0 * 1024.0 * 1024.0)) / (ns / 1e9);

    eprintln!(
        "CORPUS: {valid_files} files, {:.2} MiB ({} bytes), {token_count} tokens, fingerprint={fp:#018x}",
        bytes / (1024.0 * 1024.0),
        corpus.len()
    );
    eprintln!(
        "THROUGHPUT (25 reps): min={:.1} MiB/s ({:.3} GiB/s) | avg={:.1} MiB/s ({:.3} GiB/s) | max={:.1} MiB/s ({:.3} GiB/s)",
        to_mibs(max_ns),
        to_gibs(max_ns),
        to_mibs(avg_ns),
        to_gibs(avg_ns),
        to_mibs(min_ns),
        to_gibs(min_ns),
    );
    eprintln!(
        "LATENCY    (25 reps): min={:.2} ms | avg={:.2} ms | max={:.2} ms | ns/tok={:.2}",
        min_ns / 1e6,
        avg_ns / 1e6,
        max_ns / 1e6,
        avg_ns / (token_count as f64),
    );
}
