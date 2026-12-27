// Differential equivalence tests checking that SIMD and bitmask lexers agree
// bit-for-bit with `lex_unit_scalar_oracle` across the real `.omg` corpus and
// chunk-boundary edge cases.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};

use source_lexer::{
    BitmaskTokenIndex, BitmaskTokenScratch, index_unit_bitmask_reusing, lex_unit_reusing,
    lex_unit_scalar_oracle,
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

fn load_real_omega_corpus_files() -> Vec<String> {
    let mut files = Vec::new();
    collect_omg_files(&repo_source_dir(), &mut files);
    files.sort();

    let mut valid_files = Vec::new();
    let mut scratch = TokenScratch::default();
    for path in &files {
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        if let Ok(stream) = lex_unit_reusing(&text, &mut scratch) {
            stream.recycle(&mut scratch);
            valid_files.push(text);
        }
    }
    valid_files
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

#[test]
fn bitmask_index_matches_scalar_oracle_on_real_omega_sources() {
    let files = load_real_omega_corpus_files();
    assert!(!files.is_empty(), "expected .omg files under source/");

    let mut scratch_bitmask = BitmaskTokenScratch::default();
    let mut scratch_scalar = TokenScratch::default();
    let mut checked_tokens = 0usize;

    for (source_index, source_text) in files.iter().enumerate() {
        let scalar = lex_unit_scalar_oracle(source_text, &mut scratch_scalar)
            .expect("valid corpus file must lex with scalar oracle");
        let bitmask = index_unit_bitmask_reusing(source_text, &mut scratch_bitmask)
            .expect("bitmask index must succeed");

        assert_bitmask_matches_scalar(&bitmask, &scalar, &format!("corpus file {source_index}"));

        checked_tokens += scalar.len();
        bitmask.recycle(&mut scratch_bitmask);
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
        let simd_result = lex_unit_reusing(&text, &mut scratch_simd);
        let scalar_result = lex_unit_scalar_oracle(&text, &mut scratch_scalar);
        assert_eq!(
            simd_result,
            scalar_result,
            "SIMD vs scalar mismatch on {}",
            path.display()
        );
        if let Ok(stream) = simd_result {
            checked_tokens += stream.len();
            stream.recycle(&mut scratch_simd);
        }
        if let Ok(stream) = scalar_result {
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
            let simd_result = lex_unit_reusing(&input, &mut scratch_simd);
            let bitmask_result = index_unit_bitmask_reusing(&input, &mut scratch_bitmask);
            let scalar_result = lex_unit_scalar_oracle(&input, &mut scratch_scalar);
            assert_eq!(
                simd_result, scalar_result,
                "SIMD vs scalar mismatch at pad={pad}, case={case:?}"
            );
            match (&bitmask_result, &scalar_result) {
                (Ok(bitmask), Ok(scalar)) => {
                    assert_bitmask_matches_scalar(
                        bitmask,
                        scalar,
                        &format!("pad={pad}, case={case:?}"),
                    );
                }
                (Err(bitmask_error), Err(scalar_error)) => {
                    assert_eq!(
                        bitmask_error, scalar_error,
                        "bitmask vs scalar error mismatch at pad={pad}, case={case:?}"
                    );
                }
                _ => panic!("bitmask vs scalar Ok/Err mismatch at pad={pad}, case={case:?}"),
            }
            if let Ok(stream) = simd_result {
                stream.recycle(&mut scratch_simd);
            }
            if let Ok(bitmask) = bitmask_result {
                bitmask.recycle(&mut scratch_bitmask);
            }
            if let Ok(stream) = scalar_result {
                stream.recycle(&mut scratch_scalar);
            }
        }
    }
}

#[test]
fn quoted_bytes_preserve_nul_and_refuse_raw_line_breaks_at_their_byte() {
    let mut token_scratch = TokenScratch::default();
    let mut bitmask_scratch = BitmaskTokenScratch::default();
    for position in [1usize, 15, 16, 17, 63, 64, 65] {
        let prefix = "a".repeat(position - 1);
        let source = format!("\"{prefix}\0\\r\\x00abcdefghijklmnop\"");
        let stream = lex_unit_reusing(&source, &mut token_scratch).unwrap();
        let expected = format!("{prefix}\0\r\0abcdefghijklmnop");
        assert_eq!(stream.literal_slice(0), Some(expected.as_bytes()));
        let indexed = index_unit_bitmask_reusing(&source, &mut bitmask_scratch).unwrap();
        assert_bitmask_matches_scalar(&indexed, &stream, &source);

        for newline in ['\r', '\n'] {
            let source = format!("\"{prefix}{newline}abcdefghijklmnop\"");
            let error = lex_unit_reusing(&source, &mut token_scratch).unwrap_err();
            assert_eq!((error.span.start, error.span.end), (position, position + 1));
            assert_eq!(
                index_unit_bitmask_reusing(&source, &mut bitmask_scratch).unwrap_err(),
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
        }
    }
}

#[test]
fn bitmask_radix_digits_match_scalar_across_chunk_boundaries() {
    let mut bitmask_scratch = BitmaskTokenScratch::default();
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
            let context = format!("{literal} at byte {pad}");
            assert_bitmask_matches_scalar(&bitmask, &oracle, &context);
            bitmask.recycle(&mut bitmask_scratch);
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
fn only_initial_bom_is_trivia_and_offsets_remain_file_relative() {
    let source = "\u{feff}machine main() {}";
    let scalar = lex_unit_scalar_oracle(source, &mut TokenScratch::default()).unwrap();
    assert_eq!(scalar.iter().next().unwrap().span.start, 3);
    let fast = lex_unit_reusing(source, &mut TokenScratch::default()).unwrap();
    assert_eq!(fingerprint_stream(&fast), fingerprint_stream(&scalar));
    let index = index_unit_bitmask_reusing(source, &mut BitmaskTokenScratch::default()).unwrap();
    assert_bitmask_matches_scalar(&index, &scalar, source);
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
