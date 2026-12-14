use crate::token_input::cursor::*;
use std::sync::Arc;

#[test]
fn qualified_head_span_trims_only_the_outer_trivia() {
    let tokens =
        crate::frontend_fixture::lex_retained(Arc::from(" |m|:: /*x*/ item /*y*/ ")).unwrap();
    let source_id = SourceId(7);
    let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    let (head, declaration, rest) = input.take_file_qualified_head().unwrap();
    assert!(rest.is_empty());
    assert_eq!(head.as_str(&syntax), "|m|::item");
    let head_span = SourceSpan::new(source_id, Span::new(1, 17));
    assert_eq!(head.source_span(), head_span);
    assert_eq!(
        declaration.source_span(),
        SourceSpan::new(source_id, Span::new(13, 17))
    );
    let before_trivia = Input { start: 0, ..input };
    assert_eq!(before_trivia.source_span_until(rest), head_span);
}

#[test]
#[should_panic(expected = "a consumed source span requires one semantic token")]
fn unadvanced_cursor_has_no_consumed_span() {
    let tokens = crate::frontend_fixture::lex_retained(Arc::from("item")).unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::new(SourceId(7));
    let input = Input::new(SourceId(7), &tokens, &mut syntax);
    input.source_span_until(input);
}

#[test]
#[should_panic(expected = "a consumed source span requires one semantic token")]
fn trivia_before_the_next_token_has_no_consumed_span() {
    let tokens = crate::frontend_fixture::lex_retained(Arc::from(" /*x*/ item")).unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::new(SourceId(7));
    let input = Input::new(SourceId(7), &tokens, &mut syntax);
    let before_trivia = Input { start: 0, ..input };
    before_trivia.source_span_until(input);
}

#[test]
fn escaping_text_and_literal_bytes_outlive_token_storage() {
    let source: Arc<str> = Arc::from(r#"name 1.5 "\xff""#);
    let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::new(SourceId(77));
    let input = Input::new(SourceId(77), &tokens, &mut syntax);
    let (name, rest) = input.take_identifier().unwrap();
    let (float_literal, rest) = rest.take_float_text().unwrap();
    let decoded_pointer = tokens.literal_bytes(tokens.len() - 1).unwrap().as_ptr();
    let (string_bytes, rest) = rest.take_string_bytes().unwrap();
    assert_eq!(string_bytes.as_ptr(), decoded_pointer);
    assert!(rest.is_empty());
    drop(tokens);
    drop(source);
    assert_eq!(name.as_str(&syntax), "name");
    assert_eq!(name.source_span().source_id, SourceId(77));
    assert_eq!(float_literal.as_str(&syntax), "1.5");
    assert_eq!(string_bytes.as_ref(), &[255]);
}
