// Differential equivalence tests checking that SIMD, bitmask, compact-offset, and parallel
// lexers agree bit-for-bit with `lex_unit_scalar_oracle` across the real `.omg` corpus and
// chunk-boundary edge cases, plus ignored throughput benchmarks.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::Instant;

use source_lexer::{
    BitmaskTokenIndex, BitmaskTokenScratch, ParallelBitmaskScratch, ParallelCompactScratch,
    ParallelSimdCompactOffsetsScratch, SimdCompactOffsets, SimdCompactOffsetsScratch,
    index_unit_bitmask_reusing, index_units_bitmask_parallel, index_units_bitmask_parallel_reusing,
    lex_unit_reusing, lex_unit_scalar_oracle, lex_unit_simd_compact_offsets_reusing,
    lex_units_compact_parallel, lex_units_compact_parallel_reusing,
    lex_units_simd_compact_offsets_parallel, lex_units_simd_compact_offsets_parallel_reusing,
};
use source_text::Span;
use tokens::{TokenScratch, TokenStream};

#[test]
fn deferred_literal_requires_one_complete_indexed_span() {
    let source = r#""A\x00" "" /* "hidden" */"#;
    let mut scratch = BitmaskTokenScratch::default();
    let index = index_unit_bitmask_reusing(source, &mut scratch).unwrap();
    let mut cursor = index.cursor();
    let (_, first) = cursor.next().unwrap();
    let mut decoded = Vec::new();
    assert_eq!(cursor.decode_literal_bytes(first, &mut decoded), Some(()));
    assert_eq!(decoded, b"A\0");
    for invalid in [
        Span::new(0, 3),  // truncated escape
        Span::new(0, 10), // two literals
        Span::new(0, usize::MAX),
        Span::new(6, 9),   // closing quote to opening quote
        Span::new(14, 22), // quoted text inside a comment
        Span::new(8, 7),   // reversed
    ] {
        assert_eq!(
            cursor.decode_literal_bytes(invalid, &mut decoded),
            None,
            "{invalid:?}"
        );
        assert_eq!(decoded, b"A\0");
    }
    assert_eq!(
        cursor.decode_literal_bytes(Span::new(8, 10), &mut decoded),
        Some(())
    );
    assert!(decoded.is_empty());
}

#[test]
fn deferred_literal_can_start_at_the_last_bit_and_cross_empty_chunks() {
    let payload = "π".repeat(80);
    let source = format!("{}\"{payload}\"name", " ".repeat(63));
    let mut scratch = BitmaskTokenScratch::default();
    let index = index_unit_bitmask_reusing(&source, &mut scratch).unwrap();
    let mut cursor = index.cursor();
    let (_, literal) = cursor.nth(1).unwrap();
    assert_eq!(literal, Span::new(63, 225));
    let mut decoded = Vec::new();
    assert_eq!(cursor.decode_literal_bytes(literal, &mut decoded), Some(()));
    assert_eq!(decoded, payload.as_bytes());
    assert_eq!(cursor.next().unwrap().1, Span::new(225, 229));
    assert_eq!(cursor.decode_literal_bytes(literal, &mut decoded), Some(()));
}

#[test]
fn deferred_literal_rejects_missing_offsets() {
    let mut scratch = SimdCompactOffsetsScratch::default();
    let tokens = lex_unit_simd_compact_offsets_reusing(r#""""#, &mut scratch).unwrap();
    let mut decoded = Vec::new();
    assert_eq!(tokens.decode_literal_bytes(0, &mut decoded), Some(()));
    assert!(decoded.is_empty());
    for missing in [tokens.len(), usize::MAX] {
        assert_eq!(tokens.decode_literal_bytes(missing, &mut decoded), None);
    }
}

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
    for (token_index, token) in stream.iter().enumerate() {
        format!("{:?}", token.kind).hash(&mut hasher);
        token.span.start.hash(&mut hasher);
        token.span.end.hash(&mut hasher);
        if let Some(bytes) = stream.literal_slice(token_index) {
            bytes.hash(&mut hasher);
        } else {
            stream.spelling(token_index).as_bytes().hash(&mut hasher);
        }
    }
    hasher.finish()
}

fn fingerprint_bitmask_index(index: &BitmaskTokenIndex<'_>) -> u64 {
    let mut hasher = DefaultHasher::new();
    index.len().hash(&mut hasher);
    let mut cursor = index.cursor();
    let mut decoded = Vec::new();
    while let Some((kind, span)) = cursor.next_token() {
        format!("{kind:?}").hash(&mut hasher);
        span.start.hash(&mut hasher);
        span.end.hash(&mut hasher);
        if cursor.decode_literal_bytes(span, &mut decoded).is_some() {
            decoded.as_slice().hash(&mut hasher);
        } else {
            index.source().as_bytes()[span.start..span.end].hash(&mut hasher);
        }
    }
    hasher.finish()
}

fn fingerprint_simd_compact_offsets(stream: &SimdCompactOffsets<'_>) -> u64 {
    let mut hasher = DefaultHasher::new();
    stream.len().hash(&mut hasher);
    let mut decoded = Vec::new();
    for token_index in 0..stream.len() {
        let kind = stream.kind(token_index);
        let span = stream.span(token_index);
        format!("{kind:?}").hash(&mut hasher);
        span.start.hash(&mut hasher);
        span.end.hash(&mut hasher);
        if stream
            .decode_literal_bytes(token_index, &mut decoded)
            .is_some()
        {
            decoded.as_slice().hash(&mut hasher);
        } else {
            stream.spelling(token_index).as_bytes().hash(&mut hasher);
        }
    }
    hasher.finish()
}

fn assert_bitmask_matches_scalar(
    index: &BitmaskTokenIndex<'_>,
    scalar: &TokenStream<'_>,
    context: &str,
) {
    assert_eq!(
        index.len(),
        scalar.len(),
        "bitmask vs scalar token count mismatch on {context}"
    );
    let mut cursor = index.cursor();
    let mut decoded = Vec::new();
    for (token_index, token) in scalar.iter().enumerate() {
        let (kind, span) = cursor.next_token().unwrap_or_else(|| {
            panic!("bitmask cursor ended early at token {token_index} on {context}")
        });
        assert_eq!(
            kind, token.kind,
            "bitmask vs scalar kind mismatch at token {token_index} on {context}"
        );
        assert_eq!(
            span, token.span,
            "bitmask vs scalar span mismatch at token {token_index} on {context}"
        );
        let expected_bytes = scalar.literal_slice(token_index);
        let actual_bytes = cursor
            .decode_literal_bytes(span, &mut decoded)
            .map(|()| decoded.as_slice());
        assert_eq!(
            actual_bytes, expected_bytes,
            "bitmask vs scalar literal_bytes mismatch at token {token_index} on {context}"
        );
    }
    assert!(
        cursor.next_token().is_none(),
        "bitmask cursor yielded extra token on {context}"
    );
}

fn assert_simd_compact_matches_scalar(
    offsets: &SimdCompactOffsets<'_>,
    scalar: &TokenStream<'_>,
    context: &str,
) {
    assert_eq!(
        offsets.len(),
        scalar.len(),
        "simd_compact vs scalar token count mismatch on {context}"
    );
    let mut decoded = Vec::new();
    for (token_index, token) in scalar.iter().enumerate() {
        assert_eq!(
            offsets.span(token_index),
            token.span,
            "simd_compact vs scalar span mismatch at token {token_index} on {context}"
        );
        assert_eq!(
            offsets.kind(token_index),
            token.kind,
            "simd_compact vs scalar kind mismatch at token {token_index} on {context}"
        );
        let expected_bytes = scalar.literal_slice(token_index);
        let actual_bytes = offsets
            .decode_literal_bytes(token_index, &mut decoded)
            .map(|()| decoded.as_slice());
        assert_eq!(
            actual_bytes, expected_bytes,
            "simd_compact vs scalar literal_bytes mismatch at token {token_index} on {context}"
        );
    }
}

#[test]
fn parallel_lexers_match_scalar_oracle_on_real_omega_sources() {
    let (_corpus, files) = load_real_omega_corpus_files();
    assert!(!files.is_empty(), "expected .omg files under source/");
    let refs: Vec<&str> = files.iter().map(String::as_str).collect();

    let compact_streams =
        lex_units_compact_parallel(&refs, 0).expect("parallel compact lex must succeed");
    assert_eq!(compact_streams.len(), refs.len());

    let mut scratch_scalar = TokenScratch::default();
    for (source_index, (&src, compact)) in refs.iter().zip(compact_streams.iter()).enumerate() {
        let scalar = lex_unit_scalar_oracle(src, &mut scratch_scalar)
            .expect("valid corpus file must lex with scalar oracle");
        assert_eq!(
            compact, &scalar,
            "parallel compact vs scalar mismatch at file index {source_index}"
        );
        scalar.recycle(&mut scratch_scalar);
    }

    // Verify deterministic lowest-index error reporting when multiple files fail in parallel.
    let bad_batch = ["let ok = 1;", "let bad1 = `x`;", "let bad2 = \0;"];
    let compact_source_error = lex_units_compact_parallel(&bad_batch, 4).unwrap_err();
    let bitmask_source_error = index_units_bitmask_parallel(&bad_batch, 4).unwrap_err();
    let offset_source_error = lex_units_simd_compact_offsets_parallel(&bad_batch, 4).unwrap_err();
    let expected_source_error =
        lex_unit_scalar_oracle(bad_batch[1], &mut scratch_scalar).unwrap_err();
    assert_eq!(compact_source_error, (1, expected_source_error.clone()));
    assert_eq!(bitmask_source_error, (1, expected_source_error.clone()));
    assert_eq!(offset_source_error, (1, expected_source_error));
}

#[test]
fn wave4_bitmask_and_simd_compact_match_scalar_oracle_on_real_omega_sources() {
    let (_corpus, files) = load_real_omega_corpus_files();
    assert!(!files.is_empty(), "expected .omg files under source/");
    let refs: Vec<&str> = files.iter().map(String::as_str).collect();

    let bitmask_par =
        index_units_bitmask_parallel(&refs, 0).expect("parallel bitmask index must succeed");
    let offsets_par = lex_units_simd_compact_offsets_parallel(&refs, 0)
        .expect("parallel simd compact offsets must succeed");
    assert_eq!(bitmask_par.len(), refs.len());
    assert_eq!(offsets_par.len(), refs.len());

    let mut scratch_bitmask = BitmaskTokenScratch::default();
    let mut scratch_offsets = SimdCompactOffsetsScratch::default();
    let mut scratch_scalar = TokenScratch::default();
    let mut checked_tokens = 0usize;

    for (source_index, ((&source_text, parallel_bitmask), parallel_offsets)) in refs
        .iter()
        .zip(bitmask_par.iter())
        .zip(offsets_par.iter())
        .enumerate()
    {
        let scalar = lex_unit_scalar_oracle(source_text, &mut scratch_scalar)
            .expect("valid corpus file must lex with scalar oracle");
        let serial_bitmask = index_unit_bitmask_reusing(source_text, &mut scratch_bitmask)
            .expect("1T bitmask index must succeed");
        let serial_offsets =
            lex_unit_simd_compact_offsets_reusing(source_text, &mut scratch_offsets)
                .expect("1T simd compact offsets must succeed");

        assert_eq!(
            serial_bitmask, *parallel_bitmask,
            "1T vs parallel bitmask mismatch on file {source_index}"
        );
        assert_eq!(
            serial_offsets, *parallel_offsets,
            "1T vs parallel simd_compact mismatch on file {source_index}"
        );
        assert_bitmask_matches_scalar(
            &serial_bitmask,
            &scalar,
            &format!("corpus file {source_index}"),
        );
        assert_simd_compact_matches_scalar(
            &serial_offsets,
            &scalar,
            &format!("corpus file {source_index}"),
        );

        checked_tokens += scalar.len();
        serial_bitmask.recycle(&mut scratch_bitmask);
        serial_offsets.recycle(&mut scratch_offsets);
        scalar.recycle(&mut scratch_scalar);
    }
    assert!(checked_tokens > 0);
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
    let mut scratch_bitmask = BitmaskTokenScratch::default();
    let mut scratch_offsets = SimdCompactOffsetsScratch::default();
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
            let bitmask_res = index_unit_bitmask_reusing(&input, &mut scratch_bitmask);
            let offsets_res = lex_unit_simd_compact_offsets_reusing(&input, &mut scratch_offsets);
            let scalar_res = lex_unit_scalar_oracle(&input, &mut scratch_scalar);
            assert_eq!(
                simd_res, scalar_res,
                "SIMD vs scalar mismatch at pad={pad}, case={case:?}"
            );
            match (&bitmask_res, &scalar_res) {
                (Ok(bm), Ok(scalar)) => {
                    assert_bitmask_matches_scalar(bm, scalar, &format!("pad={pad}, case={case:?}"));
                }
                (Err(b_err), Err(s_err)) => {
                    assert_eq!(
                        b_err, s_err,
                        "bitmask vs scalar error mismatch at pad={pad}, case={case:?}"
                    );
                }
                _ => panic!("bitmask vs scalar Ok/Err mismatch at pad={pad}, case={case:?}"),
            }
            match (&offsets_res, &scalar_res) {
                (Ok(off), Ok(scalar)) => {
                    assert_simd_compact_matches_scalar(
                        off,
                        scalar,
                        &format!("pad={pad}, case={case:?}"),
                    );
                }
                (Err(o_err), Err(s_err)) => {
                    assert_eq!(
                        o_err, s_err,
                        "simd_compact vs scalar error mismatch at pad={pad}, case={case:?}"
                    );
                }
                _ => panic!("simd_compact vs scalar Ok/Err mismatch at pad={pad}, case={case:?}"),
            }
            if let Ok(stream) = simd_res {
                stream.recycle(&mut scratch_simd);
            }
            if let Ok(bitmask) = bitmask_res {
                bitmask.recycle(&mut scratch_bitmask);
            }
            if let Ok(offsets) = offsets_res {
                offsets.recycle(&mut scratch_offsets);
            }
            if let Ok(stream) = scalar_res {
                stream.recycle(&mut scratch_scalar);
            }
        }
    }
}

#[test]
fn quoted_bytes_preserve_nul_and_refuse_raw_line_breaks_at_their_byte() {
    let mut token_scratch = TokenScratch::default();
    let mut bitmask_scratch = BitmaskTokenScratch::default();
    let mut offset_scratch = SimdCompactOffsetsScratch::default();
    for position in [1usize, 15, 16, 17, 63, 64, 65] {
        let prefix = "a".repeat(position - 1);
        let source = format!("\"{prefix}\0\\r\\x00abcdefghijklmnop\"");
        let stream = lex_unit_reusing(&source, &mut token_scratch).unwrap();
        let expected = format!("{prefix}\0\r\0abcdefghijklmnop");
        assert_eq!(stream.literal_slice(0), Some(expected.as_bytes()));
        let indexed = index_unit_bitmask_reusing(&source, &mut bitmask_scratch).unwrap();
        assert_bitmask_matches_scalar(&indexed, &stream, &source);
        let offsets = lex_unit_simd_compact_offsets_reusing(&source, &mut offset_scratch).unwrap();
        assert_simd_compact_matches_scalar(&offsets, &stream, &source);

        for newline in ['\r', '\n'] {
            let source = format!("\"{prefix}{newline}abcdefghijklmnop\"");
            let error = lex_unit_reusing(&source, &mut token_scratch).unwrap_err();
            assert_eq!((error.span.start, error.span.end), (position, position + 1));
            assert_eq!(
                index_unit_bitmask_reusing(&source, &mut bitmask_scratch).unwrap_err(),
                error
            );
            assert_eq!(
                lex_unit_simd_compact_offsets_reusing(&source, &mut offset_scratch).unwrap_err(),
                error
            );
        }
    }
}

#[test]
fn quoted_escape_refusals_agree_across_chunk_boundaries() {
    use diagnostics::LexRefusalKind::{
        InvalidHexEscapeDigit, UnsupportedEscapeSequence, UnterminatedHexEscape,
        UnterminatedStringEscape,
    };

    let mut token_scratch = TokenScratch::default();
    let mut bitmask_scratch = BitmaskTokenScratch::default();
    let mut offset_scratch = SimdCompactOffsetsScratch::default();
    // The escape starts at the last byte of a chunk or in the next chunk.
    for slash in [63usize, 64, 127, 128] {
        let body = "a".repeat(slash - 3);
        for (escape, kind, start, end) in [
            ("\\", UnterminatedStringEscape, 2, slash + 1),
            ("\\x", UnterminatedHexEscape, 2, slash + 2),
            ("\\x4", UnterminatedHexEscape, 2, slash + 3),
            ("\\xé", InvalidHexEscapeDigit, slash + 2, slash + 4),
            ("\\x4😀", InvalidHexEscapeDigit, slash + 3, slash + 7),
            ("\\文", UnsupportedEscapeSequence, slash, slash + 4),
        ] {
            let source = format!("x \"{body}{escape}");
            let error = lex_unit_reusing(&source, &mut token_scratch).unwrap_err();
            assert_eq!(error.kind, kind);
            assert_eq!((error.span.start, error.span.end), (start, end));
            let indexed = index_unit_bitmask_reusing(&source, &mut bitmask_scratch);
            assert_eq!(indexed.unwrap_err(), error);
            let offsets = lex_unit_simd_compact_offsets_reusing(&source, &mut offset_scratch);
            assert_eq!(offsets.unwrap_err(), error);
        }
    }
}

#[test]
fn bitmask_radix_digits_match_scalar_across_chunk_boundaries() {
    let mut bitmask_scratch = BitmaskTokenScratch::default();
    let mut offsets_scratch = SimdCompactOffsetsScratch::default();
    let mut oracle_scratch = TokenScratch::default();
    let long_binary = format!("0b{}2", "1_".repeat(70));
    let long_octal = format!("0o{}8.5", "7_".repeat(70));

    for literal in [
        "0b102",
        "0B2",
        "0b_2",
        "0b1020b12",
        "0o78",
        "0O_9e+2",
        "0b10suffix2",
        "0o7_0_1",
        "0x1g9",
        "0X_aBcD09",
        "identifier0b102",
        &long_binary,
        &long_octal,
    ] {
        for pad in [0, 14, 15, 16, 61, 62, 63, 64, 65] {
            let input = format!("{}{literal}{}", " ".repeat(pad), " ".repeat(70));
            let oracle = lex_unit_scalar_oracle(&input, &mut oracle_scratch).unwrap();
            let bitmask = index_unit_bitmask_reusing(&input, &mut bitmask_scratch).unwrap();
            let offsets =
                lex_unit_simd_compact_offsets_reusing(&input, &mut offsets_scratch).unwrap();
            let context = format!("{literal} at byte {pad}");
            assert_bitmask_matches_scalar(&bitmask, &oracle, &context);
            assert_simd_compact_matches_scalar(&offsets, &oracle, &context);
            bitmask.recycle(&mut bitmask_scratch);
            offsets.recycle(&mut offsets_scratch);
            oracle.recycle(&mut oracle_scratch);
        }
    }
}

#[test]
fn bitmask_operator_matches_are_longest_first_at_every_lane() {
    let mut bitmask_scratch = BitmaskTokenScratch::default();
    let mut oracle_scratch = TokenScratch::default();
    let spellings = [
        "+%", "+|", "+!", "+=", "-%", "-|", "-!", "-=", "->", "*%", "*|", "*!", "*=", "/%", "/|",
        "/!", "/=", "%%", "%|", "%!", "%=", "<<", "<<%", "<<|", "<<!", "<=", "==", "!=", ">=",
        "::", "&&", "||", "..", "..=", "===", "+||", "<<||", "<<%%", "<<!=", "<<<|", ">>", ">>>=",
        "&&&", ":::::", "...=", ".....=", "/||", "/%%", "/!=",
    ];

    for spelling in spellings {
        for offset in 0..64 {
            for prefix in ["", "\"x\" ", "// x\n"] {
                let input = format!("{prefix}{}{spelling}{}", " ".repeat(offset), " ".repeat(70),);
                let oracle = lex_unit_scalar_oracle(&input, &mut oracle_scratch).unwrap();
                let bitmask = index_unit_bitmask_reusing(&input, &mut bitmask_scratch).unwrap();
                let context = format!("{spelling} at byte {offset} after {prefix:?}");
                assert_bitmask_matches_scalar(&bitmask, &oracle, &context);
                bitmask.recycle(&mut bitmask_scratch);
                oracle.recycle(&mut oracle_scratch);
            }
        }
    }
}

#[test]
fn byte_batched_bitmask_workers_preserve_order_and_first_error() {
    let mut scratch = ParallelBitmaskScratch::default();
    let mut oracle_scratch = TokenScratch::default();
    let large = "let value = 42;\n".repeat(8_192);
    let bad_large = format!("{large}\x60");
    let mut sources = vec!["0b102"; 128];
    sources[0] = &large;
    sources[1] = &bad_large;
    sources[73] = "\"unterminated";

    for requested_thread_count in [0, 1, 2, 4, 8] {
        let expected_source_error =
            lex_unit_scalar_oracle(&bad_large, &mut oracle_scratch).unwrap_err();
        assert_eq!(
            index_units_bitmask_parallel_reusing(&sources, requested_thread_count, &mut scratch)
                .unwrap_err(),
            (1, expected_source_error),
        );
    }

    sources[1] = "0o78";
    sources[73] = "";
    for requested_thread_count in [0, 1, 2, 4, 8] {
        let token_indexes =
            index_units_bitmask_parallel_reusing(&sources, requested_thread_count, &mut scratch)
                .unwrap();
        assert_eq!(token_indexes.len(), sources.len());
        for (index, source) in token_indexes.iter().zip(&sources) {
            assert_eq!(index.source(), *source);
            let oracle = lex_unit_scalar_oracle(source, &mut oracle_scratch).unwrap();
            assert_bitmask_matches_scalar(index, &oracle, "byte-batched worker");
            oracle.recycle(&mut oracle_scratch);
        }
        scratch.recycle(token_indexes);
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

    // Warmup
    for _ in 0..5 {
        let stream = lex_unit_reusing(black_box(&corpus), &mut scratch).unwrap();
        black_box(stream.kinds_raw());
        black_box(stream.starts());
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
        "COMPACT 1T (25 reps): min={:.1} MiB/s ({:.3} GiB/s) | avg={:.1} MiB/s ({:.3} GiB/s) | max={:.1} MiB/s ({:.3} GiB/s) | min_ms={:.2} avg_ms={:.2} ns/tok={:.2}",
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
    let s_avg = scalar_durations_ns.iter().map(|&n| n as f64).sum::<f64>() / (scalar_reps as f64);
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
    let file_tokens: usize = par_init.iter().map(TokenStream::len).sum();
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
    for _ in 0..reps {
        let t0 = Instant::now();
        let streams =
            lex_units_compact_parallel_reusing(black_box(&file_refs), threads, &mut par_scratch)
                .unwrap();
        let tok_sum: usize = black_box(streams.iter().map(TokenStream::len).sum());
        let dt = t0.elapsed().as_nanos() as u64;
        assert_eq!(tok_sum, file_tokens);
        par_scratch.recycle(streams);
        par_reusing_ns.push(dt);

        let t1 = Instant::now();
        let streams_fresh = lex_units_compact_parallel(black_box(&file_refs), threads).unwrap();
        let tok_sum_fresh: usize = black_box(streams_fresh.iter().map(TokenStream::len).sum());
        let dt_fresh = t1.elapsed().as_nanos() as u64;
        assert_eq!(tok_sum_fresh, file_tokens);
        drop(streams_fresh);
        par_fresh_ns.push(dt_fresh);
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

    // =========================================================================
    // Wave 4 Mode B (SIMD-Compacted Offsets) & Mode A (BitmaskTokenIndex Stage 1)
    // =========================================================================
    let mut off_scratch = SimdCompactOffsetsScratch::default();
    let off_init = lex_unit_simd_compact_offsets_reusing(&corpus, &mut off_scratch)
        .expect("simd compact offsets corpus must lex");
    assert_eq!(off_init.len(), token_count);
    assert_eq!(
        fingerprint_simd_compact_offsets(&off_init),
        fp,
        "Mode B fingerprint must match Vec<Token>"
    );
    off_init.recycle(&mut off_scratch);

    let mut bm_scratch = BitmaskTokenScratch::default();
    let bm_init =
        index_unit_bitmask_reusing(&corpus, &mut bm_scratch).expect("bitmask corpus must index");
    assert_eq!(bm_init.len(), token_count);
    let bm_bytes = bm_init.bitmask_bytes();
    assert_eq!(
        fingerprint_bitmask_index(&bm_init),
        fp,
        "Mode A fingerprint must match Vec<Token>"
    );
    bm_init.recycle(&mut bm_scratch);

    // Warmup Mode B & Mode A (1T)
    for _ in 0..5 {
        let off =
            lex_unit_simd_compact_offsets_reusing(black_box(&corpus), &mut off_scratch).unwrap();
        black_box(off.starts());
        off.recycle(&mut off_scratch);

        let bm = index_unit_bitmask_reusing(black_box(&corpus), &mut bm_scratch).unwrap();
        black_box(bm.starts_masks());
        bm.recycle(&mut bm_scratch);
    }

    let mut off_1t_ns = Vec::with_capacity(reps);
    let mut bm_1t_ns = Vec::with_capacity(reps);
    for _ in 0..reps {
        let t0 = Instant::now();
        let off =
            lex_unit_simd_compact_offsets_reusing(black_box(&corpus), &mut off_scratch).unwrap();
        let len = black_box(off.len());
        let dt = t0.elapsed().as_nanos() as u64;
        assert_eq!(len, token_count);
        off.recycle(&mut off_scratch);
        off_1t_ns.push(dt);

        let t1 = Instant::now();
        let bm = index_unit_bitmask_reusing(black_box(&corpus), &mut bm_scratch).unwrap();
        let blen = black_box(bm.len());
        let bdt = t1.elapsed().as_nanos() as u64;
        assert_eq!(blen, token_count);
        bm.recycle(&mut bm_scratch);
        bm_1t_ns.push(bdt);
    }

    let report_1t = |label: &str, mut times: Vec<u64>| {
        times.sort_unstable();
        let mn = times[0] as f64;
        let mx = times[times.len() - 1] as f64;
        let av = times.iter().map(|&n| n as f64).sum::<f64>() / (times.len() as f64);
        eprintln!(
            "{label} (1T, {reps} reps): min={:.1} MiB/s ({:.3} GiB/s) | avg={:.1} MiB/s ({:.3} GiB/s) | max={:.1} MiB/s ({:.3} GiB/s) | min_ms={:.2} avg_ms={:.2} ns/tok={:.3}",
            to_mibs(mx),
            to_gibs(mx),
            to_mibs(av),
            to_gibs(av),
            to_mibs(mn),
            to_gibs(mn),
            mn / 1e6,
            av / 1e6,
            av / (token_count as f64),
        );
    };

    report_1t("WAVE4 MODE B OFFSETS", off_1t_ns);
    report_1t("WAVE4 MODE A BITMASK", bm_1t_ns);
    eprintln!(
        "WAVE4 MODE A MEMORY: {:.2} MiB bitmask ({:.2} bits/byte) for {:.2} MiB corpus",
        bm_bytes as f64 / (1024.0 * 1024.0),
        (bm_bytes * 8) as f64 / bytes,
        bytes / (1024.0 * 1024.0),
    );

    // Multi-core Mode B & Mode A (reusing scratch)
    let mut par_off_scratch = ParallelSimdCompactOffsetsScratch::default();
    let mut par_bm_scratch = ParallelBitmaskScratch::default();
    for _ in 0..3 {
        let offs = lex_units_simd_compact_offsets_parallel_reusing(
            black_box(&file_refs),
            threads,
            &mut par_off_scratch,
        )
        .unwrap();
        black_box(offs.len());
        par_off_scratch.recycle(offs);

        let bms = index_units_bitmask_parallel_reusing(
            black_box(&file_refs),
            threads,
            &mut par_bm_scratch,
        )
        .unwrap();
        black_box(bms.len());
        par_bm_scratch.recycle(bms);
    }

    let mut par_off_ns = Vec::with_capacity(reps);
    let mut par_bm_ns = Vec::with_capacity(reps);
    for _ in 0..reps {
        let t0 = Instant::now();
        let offs = lex_units_simd_compact_offsets_parallel_reusing(
            black_box(&file_refs),
            threads,
            &mut par_off_scratch,
        )
        .unwrap();
        let sum: usize = black_box(offs.iter().map(SimdCompactOffsets::len).sum());
        let dt = t0.elapsed().as_nanos() as u64;
        assert_eq!(sum, file_tokens);
        par_off_scratch.recycle(offs);
        par_off_ns.push(dt);

        let t1 = Instant::now();
        let bms = index_units_bitmask_parallel_reusing(
            black_box(&file_refs),
            threads,
            &mut par_bm_scratch,
        )
        .unwrap();
        let bsum: usize = black_box(bms.iter().map(BitmaskTokenIndex::len).sum());
        let bdt = t1.elapsed().as_nanos() as u64;
        assert_eq!(bsum, file_tokens);
        par_bm_scratch.recycle(bms);
        par_bm_ns.push(bdt);
    }

    report_mt("WAVE4 MODE B MT    ", par_off_ns);
    report_mt("WAVE4 MODE A MT    ", par_bm_ns);
}

/// Wave 5 Speed-of-Light benchmark with same-binary M4 hardware memory-bandwidth roofline.
///
/// Measures (50 reps each, 1T / 4T / 10T):
/// 1. Read-only 64-byte streaming XOR-sum and `memcpy` rooflines on the exact corpus buffer.
/// 2. Contiguous aligned corpus buffer (`BitmaskTokenIndex`, Stage 1, 1 bit/byte).
/// 3. Per-file corpus (`1,718` real `.omg` files via `index_units_bitmask_parallel_reusing`).
#[test]
#[ignore = "manual Wave 5 speed-of-light benchmark"]
fn bench_wave5_sol_roofline() {
    let (corpus, files) = load_real_omega_corpus_files();
    let valid_files = files.len();
    let file_refs: Vec<&str> = files.iter().map(String::as_str).collect();
    assert!(
        !corpus.is_empty(),
        "expected real .omg corpus under source/"
    );

    // Build contiguous corpus buffer with file-boundary offsets so MT contiguous runs can
    // partition the exact same contiguous memory across threads with zero per-file Vec overhead.
    let mut contig_buf = String::with_capacity(corpus.len() + 64);
    let mut file_ends = Vec::with_capacity(valid_files);
    for f in &files {
        contig_buf.push_str(f);
        contig_buf.push('\n');
        file_ends.push(contig_buf.len());
    }
    let total_bytes = contig_buf.len() as f64;
    let file_bytes: f64 = file_refs.iter().map(|s| s.len() as f64).sum();

    // Verify 100% bit-exact equivalence against scalar oracle on the contiguous buffer first.
    let mut oracle_scratch = TokenScratch::default();
    let oracle = lex_unit_scalar_oracle(&contig_buf, &mut oracle_scratch)
        .expect("scalar oracle must lex contiguous corpus");
    let token_count = oracle.len();
    let oracle_fp = fingerprint_stream(&oracle);
    oracle.recycle(&mut oracle_scratch);

    let mut bm_scratch = BitmaskTokenScratch::default();
    let bm_check = index_unit_bitmask_reusing(&contig_buf, &mut bm_scratch)
        .expect("bitmask must index contiguous corpus");
    assert_eq!(bm_check.len(), token_count);
    assert_eq!(
        fingerprint_bitmask_index(&bm_check),
        oracle_fp,
        "Wave 5 BitmaskTokenIndex fingerprint must match scalar oracle bit-for-bit"
    );
    let bm_bytes = bm_check.bitmask_bytes();
    bm_check.recycle(&mut bm_scratch);

    let max_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let thread_configs: Vec<usize> = [1, 4, max_threads]
        .into_iter()
        .filter(|&t| t <= max_threads)
        .fold(Vec::new(), |mut acc, t| {
            if !acc.contains(&t) {
                acc.push(t);
            }
            acc
        });

    // Helper: partition `contig_buf` into `t` balanced slices strictly at file boundaries.
    let make_contig_slices = |t: usize| -> Vec<&str> {
        if t <= 1 {
            return vec![contig_buf.as_str()];
        }
        let target = contig_buf.len() / t;
        let mut slices = Vec::with_capacity(t);
        let mut start = 0usize;
        for w in 0..t {
            if w + 1 == t {
                slices.push(&contig_buf[start..]);
                break;
            }
            let want = start + target;
            let idx = file_ends.partition_point(|&e| e < want);
            let end = file_ends.get(idx).copied().unwrap_or(contig_buf.len());
            if end > start {
                slices.push(&contig_buf[start..end]);
                start = end;
            }
        }
        slices
    };

    // Helper: read-only 64-byte streaming bandwidth roofline (4x u64 unrolled per 32B/64B).
    let stream_read_64 = |data: &[u8]| -> u64 {
        let mut acc0 = 0u64;
        let mut acc1 = 0u64;
        let mut acc2 = 0u64;
        let mut acc3 = 0u64;
        for chunk in data.as_chunks::<64>().0 {
            acc0 ^= u64::from_le_bytes(chunk[0..8].try_into().unwrap());
            acc1 ^= u64::from_le_bytes(chunk[8..16].try_into().unwrap());
            acc2 ^= u64::from_le_bytes(chunk[16..24].try_into().unwrap());
            acc3 ^= u64::from_le_bytes(chunk[24..32].try_into().unwrap());
            acc0 ^= u64::from_le_bytes(chunk[32..40].try_into().unwrap());
            acc1 ^= u64::from_le_bytes(chunk[40..48].try_into().unwrap());
            acc2 ^= u64::from_le_bytes(chunk[48..56].try_into().unwrap());
            acc3 ^= u64::from_le_bytes(chunk[56..64].try_into().unwrap());
        }
        acc0 ^ acc1 ^ acc2 ^ acc3
    };

    let reps = 50usize;
    let gib = |bytes: f64, ns: f64| (bytes / (1024.0 * 1024.0 * 1024.0)) / (ns / 1e9);

    eprintln!(
        "=== WAVE 5 SPEED-OF-LIGHT BENCHMARK ({valid_files} files, {:.2} MiB contig, {token_count} tokens, {reps} reps) ===",
        total_bytes / (1024.0 * 1024.0),
    );
    eprintln!(
        "BITMASK FOOTPRINT: {:.2} MiB ({:.2} bits/byte)",
        bm_bytes as f64 / (1024.0 * 1024.0),
        (bm_bytes * 8) as f64 / total_bytes,
    );

    let mut memcpy_dst = vec![0u8; contig_buf.len()];
    let raw_bytes = contig_buf.as_bytes();

    for &t in &thread_configs {
        let slices = make_contig_slices(t);
        let byte_slices: Vec<&[u8]> = slices.iter().map(|s| s.as_bytes()).collect();

        // 1. Read-only streaming roofline (same threads, same buffer).
        let mut ro_ns = Vec::with_capacity(reps);
        for _ in 0..5 {
            black_box(stream_read_64(raw_bytes));
        }
        for _ in 0..reps {
            let t0 = Instant::now();
            if t == 1 {
                black_box(stream_read_64(black_box(raw_bytes)));
            } else {
                std::thread::scope(|s| {
                    let handles: Vec<_> = byte_slices
                        .iter()
                        .map(|&sl| s.spawn(move || stream_read_64(black_box(sl))))
                        .collect();
                    let mut sum = 0u64;
                    for h in handles {
                        sum ^= h.join().unwrap();
                    }
                    black_box(sum);
                });
            }
            ro_ns.push(t0.elapsed().as_nanos() as u64);
        }
        ro_ns.sort_unstable();
        let ro_min = ro_ns[0] as f64;
        let ro_avg = ro_ns.iter().map(|&x| x as f64).sum::<f64>() / reps as f64;
        let ro_max_gibs = gib(total_bytes, ro_min);

        // 2. memcpy roofline (1T only or parallel chunk copy).
        let mut mc_ns = Vec::with_capacity(reps);
        for _ in 0..3 {
            memcpy_dst.copy_from_slice(raw_bytes);
            black_box(&memcpy_dst);
        }
        for _ in 0..reps {
            let t0 = Instant::now();
            if t == 1 {
                memcpy_dst.copy_from_slice(black_box(raw_bytes));
                black_box(memcpy_dst[0]);
            } else {
                let mut rem = memcpy_dst.as_mut_slice();
                let mut dst_slices = Vec::with_capacity(byte_slices.len());
                for &sl in &byte_slices {
                    let (a, b) = rem.split_at_mut(sl.len());
                    dst_slices.push(a);
                    rem = b;
                }
                std::thread::scope(|s| {
                    let handles: Vec<_> = byte_slices
                        .iter()
                        .zip(dst_slices)
                        .map(|(&src, dst)| {
                            s.spawn(move || {
                                dst.copy_from_slice(black_box(src));
                                black_box(dst[0]);
                            })
                        })
                        .collect();
                    for h in handles {
                        h.join().unwrap();
                    }
                });
            }
            mc_ns.push(t0.elapsed().as_nanos() as u64);
        }
        mc_ns.sort_unstable();
        let mc_min = mc_ns[0] as f64;
        let mc_max_gibs = gib(total_bytes, mc_min);

        // 3. Wave 5 Contiguous Buffer (`BitmaskTokenIndex` Stage 1).
        let mut par_contig_scratch = ParallelBitmaskScratch::default();
        for _ in 0..5 {
            let bms = index_units_bitmask_parallel_reusing(
                black_box(&slices),
                t,
                &mut par_contig_scratch,
            )
            .unwrap();
            black_box(bms.len());
            par_contig_scratch.recycle(bms);
        }
        let mut contig_ns = Vec::with_capacity(reps);
        for _ in 0..reps {
            let t0 = Instant::now();
            let bms = index_units_bitmask_parallel_reusing(
                black_box(&slices),
                t,
                &mut par_contig_scratch,
            )
            .unwrap();
            let sum: usize = black_box(bms.iter().map(BitmaskTokenIndex::len).sum());
            let dt = t0.elapsed().as_nanos() as u64;
            assert_eq!(sum, token_count);
            par_contig_scratch.recycle(bms);
            contig_ns.push(dt);
        }
        contig_ns.sort_unstable();
        let c_min = contig_ns[0] as f64;
        let c_max = contig_ns[reps - 1] as f64;
        let c_avg = contig_ns.iter().map(|&x| x as f64).sum::<f64>() / reps as f64;
        let c_peak_gibs = gib(total_bytes, c_min);

        // 4. Wave 5 Per-File Corpus (`1,718` files via `index_units_bitmask_parallel_reusing`).
        let mut par_file_scratch = ParallelBitmaskScratch::default();
        for _ in 0..5 {
            let bms = index_units_bitmask_parallel_reusing(
                black_box(&file_refs),
                t,
                &mut par_file_scratch,
            )
            .unwrap();
            black_box(bms.len());
            par_file_scratch.recycle(bms);
        }
        let mut file_ns = Vec::with_capacity(reps);
        for _ in 0..reps {
            let t0 = Instant::now();
            let bms = index_units_bitmask_parallel_reusing(
                black_box(&file_refs),
                t,
                &mut par_file_scratch,
            )
            .unwrap();
            let sum: usize = black_box(bms.iter().map(BitmaskTokenIndex::len).sum());
            let dt = t0.elapsed().as_nanos() as u64;
            assert!(sum > 0);
            par_file_scratch.recycle(bms);
            file_ns.push(dt);
        }
        file_ns.sort_unstable();
        let f_min = file_ns[0] as f64;
        let f_max = file_ns[reps - 1] as f64;
        let f_avg = file_ns.iter().map(|&x| x as f64).sum::<f64>() / reps as f64;
        let f_peak_gibs = gib(file_bytes, f_min);

        eprintln!(
            "[{t:>2}T] ROOFLINE   : read-only peak={ro_max_gibs:.2} GiB/s (avg={:.2}) | memcpy peak={mc_max_gibs:.2} GiB/s",
            gib(total_bytes, ro_avg),
        );
        eprintln!(
            "[{t:>2}T] CONTIGUOUS : min={:.2} | avg={:.2} | peak={c_peak_gibs:.2} GiB/s | min_ms={:.2} | {:.1}% of read-only / {:.1}% of memcpy",
            gib(total_bytes, c_max),
            gib(total_bytes, c_avg),
            c_min / 1e6,
            100.0 * c_peak_gibs / ro_max_gibs,
            100.0 * c_peak_gibs / mc_max_gibs,
        );
        eprintln!(
            "[{t:>2}T] PER-FILE   : min={:.2} | avg={:.2} | peak={f_peak_gibs:.2} GiB/s | min_ms={:.2} | {:.1}% of read-only / {:.1}% of memcpy",
            gib(file_bytes, f_max),
            gib(file_bytes, f_avg),
            f_min / 1e6,
            100.0 * f_peak_gibs / ro_max_gibs,
            100.0 * f_peak_gibs / mc_max_gibs,
        );
    }

    // Diagnostic: 32 MiB pure-clean buffer (no quotes, no comments, no mm_pairs, no digits)
    // vs 32 MiB string-heavy buffer vs 32 MiB comment-heavy buffer (1T) to isolate NEON throughput
    // from branch mispredicts and cold-path breaks.
    let clean_line = "fn compute_value(alpha: usize, beta: usize) { let res = alpha; }\n";
    let clean_buf = clean_line.repeat(contig_buf.len() / clean_line.len());
    let clean_bytes = clean_buf.len() as f64;
    let mut clean_scratch = BitmaskTokenScratch::default();
    for _ in 0..3 {
        let bm = index_unit_bitmask_reusing(black_box(&clean_buf), &mut clean_scratch).unwrap();
        black_box(bm.len());
        bm.recycle(&mut clean_scratch);
    }
    let mut clean_ns = Vec::with_capacity(20);
    for _ in 0..20 {
        let t0 = Instant::now();
        let bm = index_unit_bitmask_reusing(black_box(&clean_buf), &mut clean_scratch).unwrap();
        black_box(bm.len());
        clean_ns.push(t0.elapsed().as_nanos() as u64);
        bm.recycle(&mut clean_scratch);
    }
    clean_ns.sort_unstable();
    eprintln!(
        "[ 1T] PURE-CLEAN : peak={:.2} GiB/s (min_ms={:.2})",
        gib(clean_bytes, clean_ns[0] as f64),
        clean_ns[0] as f64 / 1e6,
    );
}

#[test]
fn only_initial_bom_is_trivia_and_offsets_remain_file_relative() {
    let source = "\u{feff}machine main() {}";
    let scalar = lex_unit_scalar_oracle(source, &mut TokenScratch::default()).unwrap();
    assert_eq!(scalar.iter().next().unwrap().span.start, 3);
    let fast = lex_unit_reusing(source, &mut TokenScratch::default()).unwrap();
    assert_eq!(fingerprint_stream(&fast), fingerprint_stream(&scalar));
    let index = index_unit_bitmask_reusing(source, &mut BitmaskTokenScratch::default()).unwrap();
    assert_bitmask_matches_scalar(&index, &scalar, source);
    let offsets =
        lex_unit_simd_compact_offsets_reusing(source, &mut SimdCompactOffsetsScratch::default())
            .unwrap();
    assert_simd_compact_matches_scalar(&offsets, &scalar, source);
    for invalid in [" \u{feff}", "\u{feff}\u{feff}"] {
        assert!(lex_unit_reusing(invalid, &mut TokenScratch::default()).is_err());
        assert!(index_unit_bitmask_reusing(invalid, &mut BitmaskTokenScratch::default()).is_err());
    }
}

#[test]
fn compact_stream_matches_oracle_at_every_chunk_density() {
    let mut scratch = TokenScratch::default();
    let mut reference = TokenScratch::default();
    let mut check = |source: &str| {
        let actual = lex_unit_reusing(source, &mut scratch).unwrap();
        let expected = lex_unit_scalar_oracle(source, &mut reference).unwrap();
        assert_eq!(actual, expected);
        actual.recycle(&mut scratch);
        expected.recycle(&mut reference);
    };
    for count in 1..=64 {
        // Exactly count starts, including the identifier spanning the rest of the chunk.
        let chunk = format!("{}{}", ";".repeat(count - 1), "a".repeat(65 - count));
        check(&format!(
            "{}{}",
            format!("{chunk}{}", " ".repeat(64)).repeat(20),
            ";".repeat(72)
        ));
    }
    for lane in 0..64 {
        for keyword in tokens::KeywordKind::IN_CODE_ORDER {
            check(&format!("{}{}", ";".repeat(960 + lane), keyword.lexeme()));
        }
    }
    // Exercise consecutive operator and literal fixups and cross tiles with a single long literal.
    check(&format!(
        "{}{}\"{}\"{}",
        "+%".repeat(1024),
        "\"\"".repeat(1024),
        "x".repeat(4097),
        "if iffy 99 0u8 -> <= // end\n".repeat(128)
    ));
}
