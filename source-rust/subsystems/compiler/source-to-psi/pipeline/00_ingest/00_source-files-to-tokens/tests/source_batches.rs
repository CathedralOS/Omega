// Integration tests for retained `Arc<str>` source backing, decoded string payloads after
// dropping caller handles, diagnostic location formatting, and scratch recycling on lex error.

use source_lexer::lex_unit_reusing;
use source_text::SourcePosition;
use std::path::PathBuf;
use std::sync::Arc;
use tokens::{TokenKind, TokenScratch};

#[test]
fn lexing_retains_source_backing_and_decoded_bytes_after_dropping_source_handle() {
    let text: Arc<str> = Arc::from(r#"alpha "\xff""#);
    let mut scratch = TokenScratch::default();
    let mut results = Vec::new();
    for _ in 0..2 {
        let tokens = lex_unit_reusing(&text, &mut scratch)
            .unwrap()
            .retain_source(text.clone());
        results.push(tokens);
    }
    for stream in &results {
        let backing = stream.source_owner().unwrap();
        assert!(Arc::ptr_eq(backing, &text));
    }
    let retained_tokens = results[0].clone();
    drop(results);
    drop(text);
    assert_eq!(retained_tokens.spelling(0), "alpha");
    let literal_index = retained_tokens
        .iter()
        .position(|token| token.kind == TokenKind::StringLiteral)
        .unwrap();
    assert_eq!(
        retained_tokens
            .literal_bytes(literal_index)
            .unwrap()
            .as_ref(),
        &[0xff]
    );
}

#[test]
fn lexing_reports_exact_source_location_on_failure_and_recycles_scratch() {
    let mut scratch = TokenScratch::default();
    let invalid_source = "\n  /*";
    let error = lex_unit_reusing(invalid_source, &mut scratch).unwrap_err();
    let position = SourcePosition::of(invalid_source, error.span.start);
    let diagnostic = error
        .with_location(PathBuf::from("first.omg"), position)
        .into_diagnostic();
    assert_eq!(
        diagnostic.refusal_kind,
        Some(diagnostics::RefusalKind::Lex(
            diagnostics::LexRefusalKind::UnterminatedBlockComment
        ))
    );
    assert_eq!(
        diagnostic.message,
        "first.omg:2:3: unterminated block comment"
    );

    let next_tokens = lex_unit_reusing("alpha", &mut scratch).unwrap();
    assert_eq!(next_tokens.spelling(0), "alpha");
}
