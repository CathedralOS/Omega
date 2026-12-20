//! Deterministic Axis 21 lexer torture suite for UTF-8, escape sequences,
//! CRLF vs LF line endings, UTF-8 BOM handling, and non-ASCII profile boundaries.
//!
//! Every case is differentially verified across all four lexer front-ends:
//! compact SIMD (`lex_unit_reusing`), scalar oracle (`lex_unit_scalar_oracle`),
//! Wave 5 bitmask index (`index_unit_bitmask_reusing`), and SIMD compact offsets
//! (`lex_unit_simd_compact_offsets_reusing`).

use diagnostics::LexRefusalKind;
use source_lexer::{
    BitmaskTokenScratch, SimdCompactOffsetsScratch, index_unit_bitmask_reusing, lex_unit_reusing,
    lex_unit_scalar_oracle, lex_unit_simd_compact_offsets_reusing,
};
use source_text::{SourcePosition, Span};
use tokens::{CommentKind, TokenKind, TokenScratch};

fn assert_all_lexer_paths_agree(source: &str) {
    let mut simd_scratch = TokenScratch::default();
    let mut scalar_scratch = TokenScratch::default();
    let mut bitmask_scratch = BitmaskTokenScratch::default();
    let mut offsets_scratch = SimdCompactOffsetsScratch::default();

    let simd_result = lex_unit_reusing(source, &mut simd_scratch);
    let scalar_result = lex_unit_scalar_oracle(source, &mut scalar_scratch);
    let bitmask_result = index_unit_bitmask_reusing(source, &mut bitmask_scratch);
    let offsets_result = lex_unit_simd_compact_offsets_reusing(source, &mut offsets_scratch);

    assert_eq!(
        simd_result, scalar_result,
        "SIMD compact vs scalar oracle mismatch for {source:?}"
    );

    match (&scalar_result, &bitmask_result) {
        (Ok(scalar_stream), Ok(bitmask_index)) => {
            let scalar_tokens: Vec<(TokenKind, Span)> = scalar_stream
                .iter()
                .map(|token| (token.kind, token.span))
                .collect();
            let bitmask_tokens: Vec<(TokenKind, Span)> = bitmask_index.cursor().collect();
            assert_eq!(
                bitmask_tokens, scalar_tokens,
                "Bitmask index vs scalar oracle mismatch for {source:?}"
            );
        }
        (Err(scalar_error), Err(bitmask_error)) => {
            assert_eq!(
                bitmask_error, scalar_error,
                "Bitmask error vs scalar error mismatch for {source:?}"
            );
        }
        _ => panic!(
            "Bitmask Ok/Err mismatch vs scalar for {source:?}: bitmask={bitmask_result:?}, scalar={scalar_result:?}"
        ),
    }

    match (&scalar_result, &offsets_result) {
        (Ok(scalar_stream), Ok(compact_offsets)) => {
            let scalar_tokens: Vec<(TokenKind, Span)> = scalar_stream
                .iter()
                .map(|token| (token.kind, token.span))
                .collect();
            let offset_tokens: Vec<(TokenKind, Span)> = (0..compact_offsets.len())
                .map(|index| (compact_offsets.kind(index), compact_offsets.span(index)))
                .collect();
            assert_eq!(
                offset_tokens, scalar_tokens,
                "SIMD compact offsets vs scalar oracle mismatch for {source:?}"
            );
        }
        (Err(scalar_error), Err(offsets_error)) => {
            assert_eq!(
                offsets_error, scalar_error,
                "SIMD compact offsets error vs scalar error mismatch for {source:?}"
            );
        }
        _ => panic!(
            "SIMD compact offsets Ok/Err mismatch vs scalar for {source:?}: offsets={offsets_result:?}, scalar={scalar_result:?}"
        ),
    }
}

#[test]
fn multibyte_utf8_literals_and_comments_preserve_exact_bytes_across_simd_alignments() {
    // 2-byte (Latin/Greek/Cyrillic/Hebrew/Arabic), 3-byte (CJK/Hangul/Euro/combining acute),
    // and 4-byte (emoji, ZWJ family, musical symbol, CJK Ext B) without normalization.
    let payloads: &[(&str, &[u8])] = &[
        ("éñΩЯאا", "éñΩЯאا".as_bytes()),
        ("漢字日本語한글€™", "漢字日本語한글€™".as_bytes()),
        // NFD combining sequence (`e` + U+0301) must NOT normalize to NFC (`é`).
        ("e\u{0301}", b"e\xcc\x81"),
        ("é", b"\xc3\xa9"),
        // 4-byte scalars and ZWJ emoji sequence.
        ("😀🦀🚀𝄞𠀀", "😀🦀🚀𝄞𠀀".as_bytes()),
        (
            "👨\u{200d}👩\u{200d}👧\u{200d}👦",
            "👨\u{200d}👩\u{200d}👧\u{200d}👦".as_bytes(),
        ),
        // UTF-8 BOM inside a quoted literal is raw bytes [0xEF, 0xBB, 0xBF].
        ("\u{feff}", &[0xEF, 0xBB, 0xBF]),
    ];

    let mut scratch = TokenScratch::default();
    for pad in [0usize, 1, 15, 31, 58, 59, 60, 61, 62, 63, 64, 65, 71, 72] {
        let prefix = " ".repeat(pad);
        for &(text, expected_bytes) in payloads {
            let source =
                format!("{prefix}// {text}\n/* nested /* {text} */ */\nlet value = \"{text}\";");
            assert_all_lexer_paths_agree(&source);

            let stream = lex_unit_reusing(&source, &mut scratch).expect("valid UTF-8 source lexes");
            let string_index = stream
                .iter()
                .position(|token| token.kind == TokenKind::StringLiteral)
                .expect("string literal token present");
            assert_eq!(
                stream.literal_bytes(string_index).unwrap().as_ref(),
                expected_bytes,
                "decoded literal mismatch at pad={pad} for {text:?}"
            );
            stream.recycle(&mut scratch);
        }
    }
}

#[test]
fn all_valid_escapes_interleaved_with_utf8_across_simd_boundaries() {
    let valid_literal =
        "\"\\n\\r\\t\\0\\\\\\\"é\\x00\\x0a\\x7f\\x80\\xfe\\xff\\x4A\\x4a漢字e\u{0301}😀\"";
    let mut expected = Vec::new();
    expected.extend_from_slice(b"\n\r\t\0\\\"");
    expected.extend_from_slice("é".as_bytes());
    expected.extend_from_slice(&[0x00, 0x0a, 0x7f, 0x80, 0xfe, 0xff, 0x4A, 0x4a]);
    expected.extend_from_slice("漢字".as_bytes());
    expected.extend_from_slice("e\u{0301}".as_bytes());
    expected.extend_from_slice("😀".as_bytes());

    let mut scratch = TokenScratch::default();
    for pad in [0usize, 1, 7, 15, 31, 48, 55, 60, 61, 62, 63, 64, 65, 72] {
        let source = format!("{}let bytes = {valid_literal};", " ".repeat(pad));
        assert_all_lexer_paths_agree(&source);

        let stream = lex_unit_reusing(&source, &mut scratch).expect("valid escapes lex");
        let literal_index = stream
            .iter()
            .position(|token| token.kind == TokenKind::StringLiteral)
            .expect("string literal present");
        assert_eq!(
            stream.literal_bytes(literal_index).unwrap().as_ref(),
            expected.as_slice(),
            "escape decoding mismatch at pad={pad}"
        );
        stream.recycle(&mut scratch);
    }
}

#[test]
fn rejected_escapes_including_unicode_codepoint_escapes_report_exact_spans() {
    let cases: &[(&str, LexRefusalKind, usize, usize)] = &[
        (
            r#""\u{1f600}""#,
            LexRefusalKind::OutsideLexicalProfile,
            1,
            3,
        ),
        (r#""\u{0}""#, LexRefusalKind::OutsideLexicalProfile, 1, 3),
        (
            r#""\u{10ffff}""#,
            LexRefusalKind::OutsideLexicalProfile,
            1,
            3,
        ),
        (r#""\u""#, LexRefusalKind::OutsideLexicalProfile, 1, 3),
        (r#""\u{}""#, LexRefusalKind::OutsideLexicalProfile, 1, 3),
        (
            r#""prefix😀\u{41}""#,
            LexRefusalKind::OutsideLexicalProfile,
            11,
            13,
        ),
        (r#""\a""#, LexRefusalKind::UnsupportedEscapeSequence, 1, 3),
        (r#""\b""#, LexRefusalKind::UnsupportedEscapeSequence, 1, 3),
        (r#""\f""#, LexRefusalKind::UnsupportedEscapeSequence, 1, 3),
        (r#""\v""#, LexRefusalKind::UnsupportedEscapeSequence, 1, 3),
        (r#""\'""#, LexRefusalKind::UnsupportedEscapeSequence, 1, 3),
        // Multi-byte UTF-8 after backslash: span must cover the full UTF-8 scalar, not 1 byte.
        ("\"\\é\"", LexRefusalKind::UnsupportedEscapeSequence, 1, 4),
        ("\"\\😀\"", LexRefusalKind::UnsupportedEscapeSequence, 1, 6),
        // Hex escape errors with multi-byte invalid digits.
        ("\"\\xé0\"", LexRefusalKind::InvalidHexEscapeDigit, 3, 5),
        ("\"\\x0😀\"", LexRefusalKind::InvalidHexEscapeDigit, 4, 8),
        (r#""\xG0""#, LexRefusalKind::InvalidHexEscapeDigit, 3, 4),
        (r#""\x0G""#, LexRefusalKind::InvalidHexEscapeDigit, 4, 5),
        (r#""\x0""#, LexRefusalKind::InvalidHexEscapeDigit, 4, 5),
        (r#""\x"#, LexRefusalKind::UnterminatedHexEscape, 0, 3),
        (r#""\x4"#, LexRefusalKind::UnterminatedHexEscape, 0, 4),
        (r#""\"#, LexRefusalKind::UnterminatedStringEscape, 0, 2),
        // Raw LF and CR inside string literals.
        ("\"abc\ndef\"", LexRefusalKind::OutsideLexicalProfile, 4, 5),
        (
            "\"abc\r\ndef\"",
            LexRefusalKind::OutsideLexicalProfile,
            4,
            5,
        ),
        ("\"😀\rdef\"", LexRefusalKind::OutsideLexicalProfile, 5, 6),
    ];

    let mut scratch = TokenScratch::default();
    for pad in [0usize, 15, 62, 63, 64] {
        let prefix = " ".repeat(pad);
        for &(snippet, expected_kind, rel_start, rel_end) in cases {
            let source = format!("{prefix}{snippet}");
            assert_all_lexer_paths_agree(&source);
            let error = lex_unit_reusing(&source, &mut scratch)
                .expect_err(&format!("expected refusal for {source:?}"));
            assert_eq!(error.kind, expected_kind, "source={source:?}");
            assert_eq!(
                error.span,
                Span::new(pad + rel_start, pad + rel_end),
                "span mismatch for source={source:?}"
            );
            assert!(source.is_char_boundary(error.span.start));
            assert!(source.is_char_boundary(error.span.end));
        }
    }
}

#[test]
fn crlf_vs_lf_vs_bare_cr_produce_identical_semantic_tokens_and_accurate_positions() {
    let lf_source =
        "// café 😀\npublic machine main() -> u64 {\n    let msg = \"漢字\\r\\n😀\";\n    42\n}\n";
    let crlf_source = lf_source.replace('\n', "\r\n");

    assert_all_lexer_paths_agree(lf_source);
    assert_all_lexer_paths_agree(&crlf_source);

    let mut lf_scratch = TokenScratch::default();
    let mut crlf_scratch = TokenScratch::default();
    let lf_stream = lex_unit_reusing(lf_source, &mut lf_scratch).expect("LF lexes");
    let crlf_stream = lex_unit_reusing(&crlf_source, &mut crlf_scratch).expect("CRLF lexes");

    let lf_semantic: Vec<(TokenKind, &str)> = lf_stream
        .iter()
        .enumerate()
        .filter(|(_, token)| !token.is_trivia())
        .map(|(index, token)| (token.kind, lf_stream.spelling(index)))
        .collect();
    let crlf_semantic: Vec<(TokenKind, &str)> = crlf_stream
        .iter()
        .enumerate()
        .filter(|(_, token)| !token.is_trivia())
        .map(|(index, token)| (token.kind, crlf_stream.spelling(index)))
        .collect();
    assert_eq!(lf_semantic, crlf_semantic);

    // Verify SourcePosition line/column on identical tokens in LF vs CRLF.
    for (lf_tok, crlf_tok) in lf_stream
        .iter()
        .filter(|token| !token.is_trivia())
        .zip(crlf_stream.iter().filter(|token| !token.is_trivia()))
    {
        assert_eq!(
            SourcePosition::of(lf_source, lf_tok.span.start),
            SourcePosition::of(&crlf_source, crlf_tok.span.start),
            "line/column diverged between LF and CRLF"
        );
    }

    // Verify line comment before CRLF keeps `\r` and comment kind matches.
    assert_eq!(lf_stream.kind(0), TokenKind::Comment(CommentKind::Line));
    assert_eq!(crlf_stream.kind(0), TokenKind::Comment(CommentKind::Line));
    assert!(crlf_stream.spelling(0).ends_with('\r'));
    assert!(!lf_stream.spelling(0).ends_with('\r'));
}

#[test]
fn backslash_runs_raw_prefixes_and_utf8_comments_straddling_64_byte_simd_boundaries() {
    let cases = [
        // Even and odd backslash runs before closing quote across chunk boundaries.
        r#""\\""#,
        r#""\\\"a""#,
        r#""\\\\""#,
        r#""\\\\\"b""#,
        r#""\\\\\\""#,
        r#""\\\\\\\"c""#,
        r#""\\\\\\\\""#,
        // Raw string prefix rejections straddling 64-byte boundaries.
        r#"r"raw""#,
        r##"r#"raw"#"##,
        r###"r##"raw"##"###,
        // UTF-8 comments at EOF without trailing newline and nested block comments with quotes.
        "// trailing utf8 café 漢字 😀",
        "/* outer /* \"inner\" café 漢字 😀 */ outer */ let a = 1;",
        // Bare CR line endings as syntactic whitespace.
        "let a = 1;\rlet b = \"😀\";\r// tail café",
    ];
    for pad in [58usize, 59, 60, 61, 62, 63, 64, 65] {
        let prefix = " ".repeat(pad);
        for case in cases {
            let source = format!("{prefix}{case}");
            assert_all_lexer_paths_agree(&source);
        }
    }
}

#[test]
fn only_one_initial_utf8_signature_precedes_the_ascii_syntax() {
    assert_all_lexer_paths_agree("\u{feff}");
    assert_all_lexer_paths_agree("\u{feff}\u{feff}");
    let non_ascii_characters = [
        '\u{feff}', // UTF-8 BOM / ZWNBSP
        '\u{00a0}', // NBSP
        '\u{1680}', // Ogham space
        '\u{2000}', // En quad
        '\u{200b}', // Zero-width space
        '\u{2028}', // Line separator
        '\u{2029}', // Paragraph separator
        '\u{202f}', // Narrow NBSP
        '\u{205f}', // Medium math space
        '\u{3000}', // Ideographic space
    ];

    let mut scratch = TokenScratch::default();
    for pad in [0usize, 1, 62, 63, 64] {
        let prefix = " ".repeat(pad);
        for &character in &non_ascii_characters {
            let source = format!("{prefix}{character}machine main() {{}}");
            assert_all_lexer_paths_agree(&source);
            if pad == 0 && character == '\u{feff}' {
                let stream = lex_unit_reusing(&source, &mut scratch).unwrap();
                assert_eq!(stream.span(0), Span::new(3, 10));
                stream.recycle(&mut scratch);
                continue;
            }
            let error = lex_unit_reusing(&source, &mut scratch).expect_err(&format!(
                "expected rejection for {character:?} at pad={pad}"
            ));
            assert_eq!(error.kind, LexRefusalKind::OutsideLexicalProfile);
            assert_eq!(
                error.span,
                Span::new(pad, pad + character.len_utf8()),
                "wrong span for {character:?} at pad={pad}"
            );
        }
    }
}
