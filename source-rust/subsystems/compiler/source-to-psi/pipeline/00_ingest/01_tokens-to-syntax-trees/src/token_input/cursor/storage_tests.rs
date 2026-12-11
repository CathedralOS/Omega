use crate::token_input::cursor::*;
use std::sync::Arc;

#[test]
fn escaping_text_and_literal_bytes_outlive_token_storage() {
    let source: Arc<str> = Arc::from(r#"name 1.5 "\xff""#);
    let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::new(SourceId(77));
    let input = Input::new(SourceId(77), &tokens, &mut syntax);
    let (name, rest) = input.take_identifier().unwrap();
    let (float_literal, rest) = rest.take_float_text().unwrap();
    let decoded_pointer = tokens
        .literal_bytes(tokens.last().unwrap())
        .unwrap()
        .as_ptr();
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
