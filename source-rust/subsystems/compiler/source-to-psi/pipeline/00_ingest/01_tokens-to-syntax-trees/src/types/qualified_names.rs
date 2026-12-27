// Unit tests for qualified type names, static paths, file-qualifier recording, and domain-entry cast syntax.

use crate::frontend_fixture::Lexer;
use source_text::SourceId;
use syntax_trees::SyntaxTrees;
#[test]
fn boolean_domain_indices_retain_literal_identity_and_span_in_qualifications_and_casts() {
    for spelling in ["true", "false"] {
        for cast in [false, true] {
            let text = if cast {
                format!(
                    "machine convert(value: u64) {{ let tagged: u64 = value as +Tagged<{spelling}>; }}"
                )
            } else {
                format!("data Packet {{ value: u64 in |policy|::Tagged<{spelling}>; }}")
            };
            let source_id = SourceId(17);
            let tokens = Lexer::new(&text)
                .tokenize()
                .expect("tokenize boolean domain index");
            let mut syntax = SyntaxTrees::new(SourceId::default());
            crate::parse_into(&mut syntax, source_id, &tokens).expect("parse boolean domain index");
            let arguments = if cast {
                syntax
                    .expressions
                    .iter_expressions()
                    .find_map(|(_, expression)| {
                        let syntax_trees::expression::ExpressionNode::Cast(cast_handle) =
                            expression
                        else {
                            return None;
                        };
                        Some(
                            syntax
                                .expressions
                                .cast(*cast_handle)
                                .semantic_domain_arguments,
                        )
                    })
                    .expect("indexed cast")
            } else {
                syntax.type_references.domain_constraints()[0].arguments
            };
            let [argument] = syntax.type_references.type_reference_handles(arguments) else {
                panic!("one boolean index");
            };
            let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
                syntax.type_references.type_reference(*argument)
            else {
                panic!("boolean literal retains its authored value expression");
            };
            let syntax_trees::expression::ExpressionNode::Boolean(value) =
                syntax.expressions.expression(*expression)
            else {
                panic!("boolean index remains a Boolean literal");
            };
            assert_eq!(*value, spelling == "true");
            let expected_start = text.find(spelling).expect("authored boolean literal");
            let source_span = syntax.expressions.source_span(*expression);
            assert_eq!(source_span.source_id, source_id);
            assert_eq!(source_span.span.start, expected_start);
            assert_eq!(source_span.span.end, expected_start + spelling.len());
        }
    }
}

#[test]
fn static_names_retain_exact_paths_and_stop_before_expression_arguments() {
    use crate::token_input::cursor::Input;
    use std::sync::Arc;

    for (authored, spelling) in [
        ("Packet::Header", "Packet::Header"),
        ("|wire|::Packet::Header::Tag", "|wire|::Packet::Header::Tag"),
        (
            "| wire | :: Packet /* gap */ :: Header :: Tag",
            "|wire|::Packet::Header::Tag",
        ),
    ] {
        let source: Arc<str> = format!(" {authored} :: /* gap */ <u8>").into();
        let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
        let mut trees = SyntaxTrees::new(SourceId(17));
        let file = crate::FileContext::from_scratch(tokens.source_text(), Default::default());
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let mut input = Input::new(SourceId(17), &tokens, &structure, &mut trees);
        input.file = Some(&file);
        let (name, rest) = super::references::parse_static_name(input).unwrap();
        assert!(rest.at_expression_arguments());
        let location = name.source_span();
        assert_eq!(location.source_id, SourceId(17));
        let original = &source[location.span.start..location.span.end];
        assert_eq!(original, authored);
        assert_eq!(name.as_str(&trees), spelling);
        if authored == spelling {
            assert!(std::ptr::eq(name.as_str(&trees), original));
        }
        file.qualifiers
            .close_declaration(location.span, location.span, None);
        file.qualifiers.finalize(&trees, &Default::default());
        let uses = file.qualifiers.occurrences("wire").collect::<Vec<_>>();
        if authored.starts_with('|') {
            let [usage] = uses.as_slice() else {
                panic!("expected one file qualifier in {authored}");
            };
            assert_eq!(usage.offset, location.span.start);
        } else {
            assert!(uses.is_empty());
        }
    }
}

#[test]
fn incomplete_static_names_leave_no_file_qualifier() {
    use crate::token_input::cursor::Input;

    for source in [
        "|wire|::",
        "| wire | :: Packet /* gap */ ::",
        "|wire|::Packet::Header::;",
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        let source_id = SourceId(17);
        let mut trees = SyntaxTrees::new(source_id);
        let file = crate::FileContext::from_scratch(tokens.source_text(), Default::default());
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let mut input = Input::new(source_id, &tokens, &structure, &mut trees);
        input.file = Some(&file);
        assert!(super::references::parse_static_name(input).is_err());
        let span = source_text::Span::new(0, source.len());
        file.qualifiers.close_declaration(span, span, None);
        assert!(!file.qualifiers.has_uses(), "{source}");
    }
}

#[test]
fn qualified_type_names_reject_missing_path_members() {
    for name in [
        "dungeon::",
        "dungeon::::Damage",
        "dungeon::<u64>",
        r"dungeon\",
        r"dungeon\\Damage",
        r"dungeon::Packet\Header",
    ] {
        let text = format!("data Packet {{ value: {name}; }}");
        crate::tests::parse_error(&text);
    }
}

#[test]
fn a_file_path_can_end_in_a_static_member_or_generic_call() {
    let text = r"use net/wire.omg;
        data Record { field: |wire|::Packet::Header; }
        machine caller() { |wire|::send::<u8>(); }";
    crate::tests::parse_source(text);
}

#[test]
fn value_casts_require_explicit_domain_entries() {
    for target in ["u64 in Wrapping", "u64 in Marker", "u64 in Family<true>"] {
        let source =
            format!("machine convert(value: u64) {{ let tagged: {target} = value as {target}; }}");
        let error = crate::tests::parse_error(&source);
        let span = error.source_span.span;
        assert_eq!(span.start, source.rfind("in ").unwrap());
        assert_eq!(&source[span.start..span.end], "in");
        assert!(
            error.message.contains("`as T in D` has been removed"),
            "{error:?}"
        );
    }
    for source in [
        "machine convert(value: u64) { let tagged: u64 in Marker = value as +Marker; }",
        "machine widen(value: u8) { let widened: u64 in Wrapping = value as u64 +Wrapping; }",
        "machine view_packet(packet: @u64) { let view: @u8 in Marker = packet as @u8 in Marker; }",
    ] {
        crate::tests::parse_source(source);
    }
}

#[test]
fn file_qualifiers_can_start_types_and_operands_after_an_operator() {
    let text = "machine read(input: @|wire|::Packet) -> u8 { input.flags | |wire|::MASK }";
    let syntax = crate::tests::parse_source(text);
    let contains_mask = syntax.expressions.iter_expressions().any(|(_, node)| {
        let syntax_trees::expression::ExpressionNode::Name { members, .. } = node else {
            return false;
        };
        syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .any(|name| name.as_str(&syntax) == "|wire|::MASK")
    });
    assert!(contains_mask);

    let invalid = text.replace("flags | |wire|", "flags||wire|");
    crate::tests::parse_error(&invalid);
}
