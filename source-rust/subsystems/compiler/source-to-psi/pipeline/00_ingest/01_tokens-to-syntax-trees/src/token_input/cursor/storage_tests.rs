// Verifies cursor span trimming, consumed-span preconditions, and that parsed names, floats, and byte literals outlive `TokenStream`.

use crate::token_input::cursor::*;

#[test]
fn reference_access_stops_at_the_cursor_end() {
    let tokens =
        crate::frontend_fixture::lex_retained(tokens::SlabStr::from("mutable write")).unwrap();
    let source_id = SourceId(7);
    let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let start = Input::new(source_id, &tokens, &structure, &mut syntax);
    let second = start.restarted_after_first();
    let prefix = start.slice_before(second);

    let (access, rest) = prefix.take_reference_access();
    assert_eq!(access, ReferenceAccess::Mutable);
    assert_eq!(rest.token_position(), second.token_position());
    assert!(rest.is_empty());
    assert!(!rest.at_contextual("write"));
    let (at_end, unchanged) = rest.take_reference_access();
    assert_eq!(at_end, ReferenceAccess::Shared);
    assert_eq!(unchanged.token_position(), rest.token_position());
    assert!(unchanged.is_empty());

    let (next_access, tail) = second.take_reference_access();
    assert_eq!(next_access, ReferenceAccess::WriteOnly);
    assert!(tail.is_empty());
}

#[test]
fn qualified_head_span_trims_only_the_outer_trivia() {
    let tokens = crate::frontend_fixture::lex_retained(tokens::SlabStr::from(
        " |wire|:: /* gap */ item /* tail */ ",
    ))
    .unwrap();
    let source_id = SourceId(7);
    let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = Input::new(source_id, &tokens, &structure, &mut syntax);
    let (head, declaration, rest) = input.take_file_qualified_head().unwrap();
    assert!(rest.is_empty());
    assert_eq!(head.as_str(&syntax), "|wire|::item");
    let head_span = SourceSpan::new(source_id, Span::new(1, 24));
    assert_eq!(head.source_span(), head_span);
    assert_eq!(
        declaration.source_span(),
        SourceSpan::new(source_id, Span::new(20, 24))
    );
    let before_trivia = Input { start: 0, ..input };
    assert_eq!(before_trivia.source_span_until(rest), head_span);
}

#[test]
#[should_panic(expected = "a consumed source span requires one semantic token")]
fn unadvanced_cursor_has_no_consumed_span() {
    let tokens = crate::frontend_fixture::lex_retained(tokens::SlabStr::from("item")).unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::new(SourceId(7));
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = Input::new(SourceId(7), &tokens, &structure, &mut syntax);
    input.source_span_until(input);
}

#[test]
#[should_panic(expected = "a consumed source span requires one semantic token")]
fn trivia_before_the_next_token_has_no_consumed_span() {
    let tokens =
        crate::frontend_fixture::lex_retained(tokens::SlabStr::from(" /*x*/ item")).unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::new(SourceId(7));
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = Input::new(SourceId(7), &tokens, &structure, &mut syntax);
    let before_trivia = Input { start: 0, ..input };
    before_trivia.source_span_until(input);
}

#[test]
fn escaping_text_and_literal_bytes_outlive_token_storage() {
    let source: tokens::SlabStr = tokens::SlabStr::from(r#"name 1.5 "\xff""#);
    let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
    let mut syntax = syntax_trees::SyntaxTrees::new(SourceId(77));
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = Input::new(SourceId(77), &tokens, &structure, &mut syntax);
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

#[test]
fn string_text_borrows_decoded_bytes_and_only_text_requires_utf8() {
    let source = tokens::SlabStr::from(r#""\xC3\xA9" "" "\xff" name"#);
    let tokens = crate::frontend_fixture::lex_retained(source).unwrap();
    let source_id = SourceId(7);
    let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = Input::new(source_id, &tokens, &structure, &mut syntax);
    let (text, rest) = input.take_string().unwrap();
    assert_eq!(text, "é");
    assert_eq!(text.as_ptr(), tokens.literal_slice(0).unwrap().as_ptr());
    let (empty, raw) = rest.take_string().unwrap();
    assert!(empty.is_empty());

    let refusal = raw.take_string().err().unwrap();
    assert_eq!(
        refusal.kind,
        crate::ParseRefusalKind::RawByteStringNotAllowed
    );
    assert_eq!(
        refusal.source_span,
        SourceSpan::new(source_id, Span::new(14, 20))
    );
    let (bytes, name) = raw.take_string_bytes().unwrap();
    assert_eq!(bytes.as_ref(), &[255]);
    let wrong_kind = name.take_string().err().unwrap();
    assert_eq!(wrong_kind.kind, crate::ParseRefusalKind::UnexpectedToken);
    assert_eq!(
        wrong_kind.source_span,
        SourceSpan::new(source_id, Span::new(21, 25))
    );

    let bounded = raw.slice_before(raw);
    let eof = bounded.take_string_bytes().err().unwrap();
    assert_eq!(eof.kind, crate::ParseRefusalKind::UnexpectedEnd);
    assert_eq!(
        eof.source_span,
        SourceSpan::new(source_id, Span::new(25, 25))
    );
}
