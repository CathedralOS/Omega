// Integration tests for Lexical Profile V1 rules: ASCII identifiers, closed whitespace,
// nested block comments, cooked byte strings, hex escapes, numeric metadata, and refusals.

use crate::frontend_fixture::Lexer;
use diagnostics::{LexRefusalKind, RefusalKind};
use tokens::{
    CommentKind, FloatLiteralKind, IntegerLiteralKind, KeywordKind, NumericBase,
    NumericLiteralKind, TokenKind,
};

fn semantic_kinds(source: &str) -> Vec<TokenKind> {
    Lexer::new(source)
        .tokenize()
        .expect("tokenization should succeed")
        .iter()
        .filter(|token| !token.is_trivia())
        .map(|token| token.kind)
        .collect()
}

#[test]
fn tokenizes_retired_invariant_word_as_identifier() {
    assert_eq!(semantic_kinds("invariant"), vec![TokenKind::Identifier]);
}

#[test]
fn accepts_exact_ascii_identifier_grammar() {
    let tokens = Lexer::new("_ alpha Z9 snake_case")
        .tokenize()
        .expect("ASCII identifiers should tokenize");
    assert!(
        tokens
            .iter()
            .filter(|token| !token.is_trivia())
            .all(|token| token.kind == TokenKind::Identifier)
    );
}

#[test]
fn rejects_non_ascii_identifier_spelling() {
    assert_profile_rejection("变量", 0, "变".len());
    assert_profile_rejection("café", 3, 5);
    assert_profile_rejection("μέτρο", 0, "μ".len());
    assert_profile_rejection("1é", 1, 3);
}

#[test]
fn preserves_line_comments_and_whitespace() {
    let tokens = Lexer::new("let // comment\n value")
        .tokenize()
        .expect("tokenization should succeed");

    assert_eq!(tokens.len(), 5);
    assert_eq!(tokens.kind(0), TokenKind::Keyword(KeywordKind::Let));
    assert_eq!(tokens.kind(1), TokenKind::Whitespace);
    assert!(matches!(
        tokens.kind(2),
        TokenKind::Comment(CommentKind::Line)
    ));
    assert_eq!(tokens.kind(3), TokenKind::Whitespace);
    assert_eq!(tokens.kind(4), TokenKind::Identifier);
    assert_eq!(tokens.spelling(4), "value");
}

#[test]
fn accepts_only_the_closed_syntactic_whitespace_set() {
    let tokens = Lexer::new("a \t\r\nb")
        .tokenize()
        .expect("space, tab, CR, and LF should tokenize");
    assert_eq!(tokens.len(), 3);
    assert_eq!(tokens.kind(1), TokenKind::Whitespace);
    assert_eq!(tokens.spelling(1), " \t\r\n");

    for source in [
        "a\u{000b}b",
        "a\u{000c}b",
        "a\u{00a0}b",
        "a\u{2028}b",
        "a\u{3000}b",
    ] {
        let character = source[1..].chars().next().expect("test character");
        assert_profile_rejection(source, 1, 1 + character.len_utf8());
    }
}

#[test]
fn preserves_nested_block_comments() {
    let tokens = Lexer::new("let /* outer /* inner */ still outer */ value")
        .tokenize()
        .expect("tokenization should succeed");

    assert_eq!(tokens.len(), 5);
    assert_eq!(tokens.kind(0), TokenKind::Keyword(KeywordKind::Let));
    assert_eq!(tokens.kind(1), TokenKind::Whitespace);
    assert!(matches!(
        tokens.kind(2),
        TokenKind::Comment(CommentKind::Block)
    ));
    assert_eq!(tokens.kind(3), TokenKind::Whitespace);
    assert_eq!(tokens.kind(4), TokenKind::Identifier);
    assert_eq!(tokens.spelling(4), "value");
}

#[test]
fn preserves_non_ascii_comment_and_literal_body_bytes() {
    let source = "// café 变量\n/* μέτρο */ \"café😀\"";
    let tokens = Lexer::new(source)
        .tokenize()
        .expect("non-ASCII payload bytes should remain legal");

    assert_eq!(tokens.spelling(0).as_bytes(), "// café 变量".as_bytes());
    assert_eq!(tokens.spelling(2).as_bytes(), "/* μέτρο */".as_bytes());
    assert_eq!(tokens.kind(4), TokenKind::StringLiteral);
    assert_eq!(
        tokens.literal_bytes(4).unwrap().as_ref(),
        "café😀".as_bytes()
    );
}

#[test]
fn errors_on_unterminated_block_comment() {
    let error = Lexer::new("let /* comment")
        .tokenize()
        .expect_err("tokenization should fail");

    assert_eq!(error.kind, LexRefusalKind::UnterminatedBlockComment);
    assert_eq!(
        error.into_diagnostic().refusal_kind,
        Some(RefusalKind::Lex(LexRefusalKind::UnterminatedBlockComment))
    );
}

#[test]
fn tokenizes_cooked_byte_strings() {
    let cooked = Lexer::new("\"line\\nvalue\"")
        .tokenize()
        .expect("tokenization should succeed");

    assert_eq!(cooked.kind(0), TokenKind::StringLiteral);
    assert_eq!(cooked.literal_bytes(0).unwrap().as_ref(), b"line\nvalue");
}

#[test]
fn string_decoding_copies_text_runs_between_every_escape_form() {
    let tokens = Lexer::new(r#""" "héllo \"q\" \\ \t\r\0\x4A\x4a ünd""#)
        .tokenize()
        .expect("tokenization should succeed");
    let literals: Vec<_> = tokens
        .iter()
        .enumerate()
        .filter(|(_, token)| token.is_string_literal())
        .map(|(token_index, _)| tokens.literal_bytes(token_index).unwrap().to_vec())
        .collect();

    assert_eq!(
        literals,
        [
            Vec::new(),
            "héllo \"q\" \\ \t\r\0JJ ünd".as_bytes().to_vec()
        ]
    );
}

#[test]
fn hex_escapes_decode_to_exact_bytes() {
    let mut source = String::from("\"");
    for byte in u8::MIN..=u8::MAX {
        source.push_str(&format!("\\x{byte:02x}"));
    }
    source.push('"');

    let tokens = Lexer::new(&source)
        .tokenize()
        .expect("tokenization should succeed");
    let expected: Vec<_> = (u8::MIN..=u8::MAX).collect();

    assert_eq!(tokens.kind(0), TokenKind::StringLiteral);
    assert_eq!(tokens.literal_bytes(0).unwrap().as_ref(), expected);
    assert_eq!(tokens.spelling(0), source);
}

#[test]
fn rejects_retired_codepoint_escapes_and_raw_strings() {
    for source in [r#""\u{1f600}""#, r#""\u""#, r#""\u{}""#] {
        assert_profile_rejection(source, 1, 3);
    }

    assert_profile_rejection("r\"raw\"", 0, 2);
    assert_profile_rejection("r##\"raw\"##", 0, 4);
}

#[test]
fn raw_prefix_fragments_remain_ordinary_ascii_tokens() {
    let tokens = Lexer::new("r#1 r###candidate")
        .tokenize()
        .expect("incomplete raw candidates are not reserved V1 syntax");
    assert_eq!(
        tokens
            .iter()
            .enumerate()
            .filter(|(_, token)| !token.is_trivia())
            .map(|(token_index, _)| tokens.spelling(token_index))
            .collect::<Vec<_>>(),
        ["r", "#", "1", "r", "#", "#", "#", "candidate"]
    );
}

#[test]
fn rejects_raw_newlines_in_quoted_literals() {
    assert_profile_rejection("\"line\nvalue\"", 5, 6);
    assert_profile_rejection("\"line\rvalue\"", 5, 6);
}

#[test]
fn rejects_malformed_hex_escapes() {
    for (source, expected) in [
        (r#""\xG0""#, LexRefusalKind::InvalidHexEscapeDigit),
        (r#""\x0""#, LexRefusalKind::InvalidHexEscapeDigit),
        (r#""\x"#, LexRefusalKind::UnterminatedHexEscape),
        (r#""\"#, LexRefusalKind::UnterminatedStringEscape),
        (r#""\q""#, LexRefusalKind::UnsupportedEscapeSequence),
    ] {
        let error = Lexer::new(source)
            .tokenize()
            .expect_err("tokenization should fail");
        assert_eq!(error.kind, expected, "source: {source:?}");
        assert_eq!(
            error.into_diagnostic().refusal_kind,
            Some(RefusalKind::Lex(expected)),
            "source: {source:?}"
        );
    }
}

#[test]
fn tokenizes_integer_and_float_literals_with_metadata() {
    let kinds = semantic_kinds("42 3.14 1. .5 1e10 0xff 0b1010 1_000");

    assert_eq!(
        kinds,
        vec![
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                base: NumericBase::Decimal,
                empty_digits: false,
                has_suffix: false,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Float(FloatLiteralKind {
                has_exponent: false,
                empty_exponent: false,
                has_suffix: false,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Float(FloatLiteralKind {
                has_exponent: false,
                empty_exponent: false,
                has_suffix: false,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Float(FloatLiteralKind {
                has_exponent: false,
                empty_exponent: false,
                has_suffix: false,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Float(FloatLiteralKind {
                has_exponent: true,
                empty_exponent: false,
                has_suffix: false,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                base: NumericBase::Hexadecimal,
                empty_digits: false,
                has_suffix: false,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                base: NumericBase::Binary,
                empty_digits: false,
                has_suffix: false,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                base: NumericBase::Decimal,
                empty_digits: false,
                has_suffix: false,
            })),
        ]
    );
}

#[test]
fn captures_numeric_suffixes_and_empty_parts() {
    let kinds = semantic_kinds("123abc 1e 0x");

    assert_eq!(
        kinds,
        vec![
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                base: NumericBase::Decimal,
                empty_digits: false,
                has_suffix: true,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Float(FloatLiteralKind {
                has_exponent: true,
                empty_exponent: true,
                has_suffix: false,
            })),
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                base: NumericBase::Hexadecimal,
                empty_digits: true,
                has_suffix: false,
            })),
        ]
    );
}

fn assert_profile_rejection(source: &str, expected_start: usize, expected_end: usize) {
    let error = Lexer::new(source)
        .tokenize()
        .expect_err("spelling outside Lexical Profile V1 should reject");
    assert_eq!(
        error.kind,
        LexRefusalKind::OutsideLexicalProfile,
        "source: {source:?}"
    );
    assert_eq!(error.span.start, expected_start, "source: {source:?}");
    assert_eq!(error.span.end, expected_end, "source: {source:?}");
    assert_eq!(
        error.into_diagnostic().refusal_kind,
        Some(RefusalKind::Lex(LexRefusalKind::OutsideLexicalProfile)),
        "source: {source:?}"
    );
}

use source_lexer as lexing;

#[path = "../../../../../../../../tests/support/lexing.rs"]
mod frontend_fixture;
