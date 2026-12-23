// Unit tests for checkpoint rollback, arena contiguity, and disambiguation in `expressions/postfix.rs`.

use crate::expressions::postfix::*;

#[test]
fn long_evidence_lane_shares_path_storage() {
    let source = format!(";{})", "witness,".repeat(129));
    let tokens = crate::frontend_fixture::Lexer::new(&source)
        .tokenize()
        .unwrap();
    let source_id = source_text::SourceId(7);
    let mut syntax = SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    let before = syntax
        .expressions
        .append_identifier_path_member(Identifier::generated("before"));
    let ((evidence, _), rest) = finish_argument_lanes(&mut syntax, input).unwrap();
    let after = syntax
        .expressions
        .append_identifier_path_member(Identifier::generated("after"));
    assert!(rest.is_empty());
    assert_eq!(evidence.start().arena_index(), before.arena_index() + 1);
    let terms = syntax.expressions.evidence_arguments(evidence);
    assert_eq!(terms.len(), 129);
    assert!(terms.iter().all(|term| term.as_str(&syntax) == "witness"));
    assert_eq!(after.arena_index(), before.arena_index() + 130);
}

#[test]
fn evidence_terms_require_a_complete_argument_lane() {
    for (source, expected) in [
        (")", &[][..]),
        (";proof)", &["proof"]),
        (";proof,)", &["proof"]),
        (";proof,verified,)", &["proof", "verified"]),
        (
            ";proof, /* gap */ verified, ready)",
            &["proof", "verified", "ready"],
        ),
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax);
        let ((terms, closing), rest) = finish_argument_lanes(&mut syntax, input).unwrap();
        assert!(rest.is_empty());
        assert_eq!(terms.start().is_valid(), !expected.is_empty());
        assert_eq!(&source[closing.span.start..closing.span.end], ")");
        assert!(
            syntax
                .expressions
                .evidence_arguments(terms)
                .iter()
                .map(|term| term.as_str(&syntax))
                .eq(expected.iter().copied())
        );
    }
    for source in [";)", ";proof,", ";proof,verified", ";proof,,verified)"] {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax);
        let before = syntax
            .expressions
            .append_identifier_path_member(Identifier::generated("before"));
        assert!(
            finish_argument_lanes(&mut syntax, input).is_err(),
            "{source}"
        );
        let after = syntax
            .expressions
            .append_identifier_path_member(Identifier::generated("after"));
        assert_eq!(after.arena_index(), before.arena_index() + 1, "{source}");
        let names = syntax
            .expressions
            .identifier_path_members(HandleSpan::from_parts(before, 2));
        assert_eq!(names[0].as_str(&syntax), "before");
        assert_eq!(names[1].as_str(&syntax), "after");
    }
}

#[test]
fn call_receivers_and_test_facet_owners_share_the_callee_path() {
    for (source, prefix_count, projection) in [
        ("run()", 0, false),
        ("owner::run()", 1, false),
        ("owner::nested::run()", 2, false),
        ("owner::tests::group()", 2, false),
        ("owner::tests::service::<Checks>()", 2, false),
        ("owner::tests::group::<Checks::run>()", 1, true),
        ("suite::owner::tests::group::<Checks::run>()", 2, true),
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax);
        let (expression, rest) =
            crate::expressions::parse::parse_expression_handle(&mut syntax, input).unwrap();
        assert!(rest.is_empty(), "{source}");
        let expressions = &syntax.expressions;
        let call = expressions.call(expression);
        let path = |handle| {
            let ExpressionNode::Name {
                members,
                application: None,
            } = expressions.expression(handle)
            else {
                panic!("expected plain name in {source}");
            };
            *members
        };
        let full = path(call.callee);
        let target = expressions.identifier_path_members(full).last().unwrap();
        assert_eq!(target.as_str(&syntax), call.target.as_str(&syntax));
        assert_eq!(target.source_span(), call.target.source_span());
        assert_eq!(call.target_is_static, !projection);
        if prefix_count == 0 {
            assert!(!call.receiver.is_valid());
            continue;
        }
        let owner = if projection {
            // Only the callee, owner, member projection and call are live.
            assert_eq!(expressions.iter_expressions().count(), 4, "{source}");
            let ExpressionNode::Member(member_handle) = expressions.expression(call.receiver)
            else {
                panic!("expected tests projection");
            };
            let member = expressions.member(*member_handle);
            assert_eq!(member.member.as_str(&syntax), "tests");
            assert_eq!(
                expressions.source_span(call.receiver),
                member.member.source_span()
            );
            member.receiver
        } else {
            call.receiver
        };
        assert_eq!(path(owner).start(), full.start());
        assert_eq!(path(owner).count(), prefix_count);
    }
}

#[test]
fn static_call_keeps_boolean_values_distinct_from_names() {
    let tokens = crate::frontend_fixture::Lexer::new("::<true,false,Flag>()")
        .tokenize()
        .unwrap();
    let source_id = source_text::SourceId(7);
    let mut syntax = SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    let (call, opening) = try_parse_static_machine_arguments(&mut syntax, input)
        .unwrap()
        .expect("static call");
    assert!(opening.at_punctuation(PunctuationKind::LeftParen));
    let [enabled, disabled, flag] = call.arguments.as_ref() else {
        panic!("expected two Boolean values and a name");
    };
    for (argument, expected) in [(enabled, true), (disabled, false)] {
        let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) = syntax
            .type_references
            .type_reference(argument.type_reference)
        else {
            panic!("expected a constant expression for {expected}");
        };
        assert!(matches!(
            syntax.expressions.expression(*expression),
            ExpressionNode::Boolean(value) if *value == expected
        ));
    }
    assert_eq!(flag.path[0].as_str(&syntax), "Flag");
}

#[test]
fn static_call_and_symbol_keep_the_same_arguments_and_continuation() {
    let tokens = crate::frontend_fixture::Lexer::new("::<'scope, Tool, 2,> /* gap */ ()")
        .tokenize()
        .unwrap();
    let source_id = source_text::SourceId(7);
    let mut syntax = SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    let (call, opening) = try_parse_static_machine_arguments(&mut syntax, input)
        .unwrap()
        .expect("explicit call arguments");
    assert!(opening.at_punctuation(PunctuationKind::LeftParen));
    assert_eq!(call.lifetimes.len(), 1);
    assert_eq!(call.lifetimes[0].as_str(&syntax), "scope");
    assert_eq!(call.arguments.len(), 2);
    assert_eq!(call.arguments[0].path[0].as_str(&syntax), "Tool");
    assert!(call.arguments[1].const_literal.is_some());

    let less = input
        .take_punctuation(PunctuationKind::ColonColon, "::")
        .unwrap();
    let (symbol, rest) = try_parse_static_symbol_application(&mut syntax, less)
        .unwrap()
        .expect("static symbol application");
    assert!(!symbol.member.is_valid());
    assert_eq!(symbol.lifetime_arguments.len(), call.lifetimes.len());
    assert_eq!(symbol.arguments.len(), call.arguments.len());
    assert_eq!(rest.len(), opening.len());
}

#[test]
fn nested_lifetime_only_lists_leave_the_next_operand_to_the_parent() {
    for source in [
        "::<'request, 'response, Buffer<'storage>, Footer>()",
        "::<'request, 'response, Buffer<'storage,>, Footer>()",
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax);
        let (call, opening) = try_parse_static_machine_arguments(&mut syntax, input)
            .unwrap()
            .expect("static call");
        assert!(opening.at_punctuation(PunctuationKind::LeftParen));
        let [request, response] = call.lifetimes.as_ref() else {
            panic!("expected two call lifetimes in {source}");
        };
        assert_eq!(request.as_str(&syntax), "request");
        assert_eq!(response.as_str(&syntax), "response");
        let [buffer, footer] = call.arguments.as_ref() else {
            panic!("expected two operands in {source}");
        };
        assert_eq!(buffer.path[0].as_str(&syntax), "Buffer");
        assert_eq!(footer.path[0].as_str(&syntax), "Footer");
        let application = buffer.application.as_ref().expect("buffer application");
        assert!(application.arguments.is_empty());
        let [storage] = application.lifetime_arguments.as_ref() else {
            panic!("expected one buffer lifetime in {source}");
        };
        assert_eq!(storage.as_str(&syntax), "storage");
    }
}

#[test]
fn final_static_operand_follows_its_siblings_without_absorbing_nested_arguments() {
    for source in [
        "::<Header,Buffer<Entry>,Footer>()",
        "::<Header,Buffer<Entry>,Footer,>()",
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax);
        let (call, opening) = try_parse_static_machine_arguments(&mut syntax, input)
            .unwrap()
            .expect("static call");
        assert!(opening.at_punctuation(PunctuationKind::LeftParen));
        let [header, buffer, footer] = call.arguments.as_ref() else {
            panic!("expected three outer operands in {source}");
        };
        assert_eq!(header.path[0].as_str(&syntax), "Header");
        assert_eq!(buffer.path[0].as_str(&syntax), "Buffer");
        assert_eq!(footer.path[0].as_str(&syntax), "Footer");
        let application = buffer.application.as_ref().expect("buffer application");
        let [element] = application.arguments.as_ref() else {
            panic!("expected only the element in {source}");
        };
        assert_eq!(element.path[0].as_str(&syntax), "Entry");
    }
}

#[test]
fn single_static_arguments_preserve_lifetimes_and_nested_owners() {
    for source in [
        "::<'scope, Entry>()",
        "::<'scope, Entry,>()",
        "::<'scope, Buffer<Entry,>>()",
        "::<'scope, Buffer<Entry,>,>()",
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax);
        let (call, opening) = try_parse_static_machine_arguments(&mut syntax, input)
            .unwrap()
            .expect("one static operand");
        let [lifetime] = call.lifetimes.as_ref() else {
            panic!("expected one lifetime in {source}");
        };
        assert_eq!(lifetime.as_str(&syntax), "scope");
        assert!(opening.at_punctuation(PunctuationKind::LeftParen));
        let [owner] = call.arguments.as_ref() else {
            panic!("expected one static operand in {source}");
        };
        let entry = if source.contains("Buffer") {
            assert_eq!(owner.path[0].as_str(&syntax), "Buffer");
            let application = owner.application.as_ref().expect("buffer application");
            assert!(application.lifetime_arguments.is_empty());
            let [element] = application.arguments.as_ref() else {
                panic!("expected one element type in {source}");
            };
            element
        } else {
            owner
        };
        assert_eq!(entry.path[0].as_str(&syntax), "Entry");
        assert!(entry.application.is_none());
    }
}

#[test]
fn standalone_static_integers_need_no_expression_or_type_rows() {
    for source in [
        "::<42 /* gap */,0xffu32>()",
        "::<42,0xffu32,>()",
        "::<42,0xffu32 /* gap */>()",
    ] {
        let source_id = source_text::SourceId(7);
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax)
            .deepen()
            .unwrap();
        let initial_type_count = syntax.type_references.type_reference_count();
        let (call, rest) = try_parse_static_machine_arguments(&mut syntax, input)
            .unwrap()
            .unwrap();
        assert_eq!(rest.depth(), input.depth());
        assert!(rest.at_punctuation(PunctuationKind::LeftParen));
        assert_eq!(call.arguments.len(), 2);
        for (argument, expected_value, has_landing) in [
            (&call.arguments[0], 42, false),
            (&call.arguments[1], 255, true),
        ] {
            let literal = argument.const_literal.as_ref().unwrap();
            assert_eq!(literal.value_i64(), Some(expected_value));
            assert_eq!(literal.landing().is_some(), has_landing);
            assert!(!argument.type_reference.is_valid());
            assert!(argument.path.is_empty());
        }
        assert_eq!(syntax.expressions.iter_expressions().count(), 0);
        assert_eq!(
            syntax.type_references.type_reference_count(),
            initial_type_count
        );
    }
}

#[test]
fn static_addition_keeps_both_operands_and_the_operator() {
    check_static_addition(
        "machine prepare_buffer() { reserve_bytes::<42 + 1>() }",
        &[],
        42,
        1,
    );
    check_static_addition(
        "machine prepare_buffer() { reserve_bytes::<0xffu32 /* gap */ + 1u32>() }",
        &[],
        255,
        1,
    );
}

#[test]
fn static_integer_values_rewind_the_expression_probe() {
    check_static_addition(
        "machine prepare_buffer() { reserve_bytes::<(42), -7, (1 + 2)>() }",
        &[42, -7],
        1,
        2,
    );
}

fn check_static_addition(source: &str, inline_values: &[i64], left: i64, right: i64) {
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .unwrap();
    // The callee, two operands, addition and call are the only expression rows.
    assert_eq!(parsed.expressions.iter_expressions().count(), 5);
    assert_eq!(parsed.type_references.type_reference_count(), 1);
    let (argument, literals) = call.machine_arguments.split_last().unwrap();
    assert_eq!(literals.len(), inline_values.len());
    for (literal, &expected) in literals.iter().zip(inline_values) {
        assert_eq!(
            literal.const_literal.as_ref().unwrap().value_i64(),
            Some(expected)
        );
        assert!(!literal.type_reference.is_valid());
        assert!(literal.path.is_empty());
    }
    assert!(argument.const_literal.is_none());
    let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) = parsed
        .type_references
        .type_reference(argument.type_reference)
    else {
        panic!("expected a constant expression");
    };
    let ExpressionNode::Binary(addition) = parsed.expressions.expression(*expression) else {
        panic!("expected the entire addition");
    };
    assert_eq!(
        addition.operator,
        syntax_trees::expression::BinaryOperator::Add
    );
    for (operand, expected_value) in [(addition.left, left), (addition.right, right)] {
        let ExpressionNode::Integer(literal) = parsed.expressions.expression(operand) else {
            panic!("expected an integer operand");
        };
        assert_eq!(literal.value_i64(), Some(expected_value));
    }
}

#[test]
fn rejected_member_arguments_identify_the_unconsumed_separator() {
    let owner_separator = "machine select_field() { Layout".len();
    let member_separator = "machine select_field() { Layout::<2>::Field".len();
    for (source, expected_start) in [
        (
            "machine select_field() { Layout::<2>::Field::<width +> }",
            member_separator,
        ),
        (
            "machine select_field() { Layout::<2>::Field::<width +>() }",
            owner_separator,
        ),
        (
            "machine select_field() { Layout::<2>::Field::<@> }",
            owner_separator,
        ),
        (
            "machine select_field() { Layout::<2>::Field::<[> }",
            member_separator,
        ),
    ] {
        let span = crate::tests::parse_error(source).source_span.span;
        assert_eq!(span.start, expected_start, "{source}");
        assert_eq!(&source[span.start..span.end], "::", "{source}");
    }
}

#[test]
fn uninvoked_names_keep_their_arguments_and_source_spans() {
    let source = "machine process_batch() { register(Storage::encode::<'source, Entry, 2>, validate::<'index>) }";
    let parsed = crate::tests::parse_source(source);
    let expressions = &parsed.expressions;
    let mut names = expressions.iter_expressions().filter_map(|(handle, node)| {
        let ExpressionNode::Name {
            members,
            application: Some(application),
        } = node
        else {
            return None;
        };
        let span = expressions.source_span(handle).span;
        Some((
            &source[span.start..span.end],
            expressions.identifier_path_members(*members),
            application,
        ))
    });
    let (text, members, application) = names.next().expect("qualified name");
    assert_eq!(text, "Storage::encode::<'source, Entry, 2>");
    assert_eq!(members.len(), 2);
    assert_eq!(members[1].as_str(&parsed), "encode");
    assert_eq!(application.lifetime_arguments[0].as_str(&parsed), "source");
    assert_eq!(application.arguments.len(), 2);
    assert!(application.arguments[1].const_literal.is_some());
    let (text, _, application) = names.next().expect("lifetime-only name");
    assert_eq!(text, "validate::<'index>");
    assert_eq!(application.lifetime_arguments[0].as_str(&parsed), "index");
    assert!(application.arguments.is_empty());
    assert!(names.next().is_none());

    let parsed = crate::tests::parse_source(
        "machine process_batch() { match encode::<Entry> { _ -> record } }",
    );
    assert!(parsed.expressions.iter_expressions().any(|(_, node)| {
        matches!(
            node,
            ExpressionNode::Name {
                application: Some(_),
                ..
            }
        )
    }));
}

#[test]
fn rejected_static_path_does_not_record_a_file_use() {
    let source = "| wire |::Frame::Header::";
    let tokens = crate::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap();
    let source_id = source_text::SourceId(7);
    let mut syntax = SyntaxTrees::new(source_id);
    let file = crate::FileContext::default();
    let mut input = Input::new(source_id, &tokens, &mut syntax);
    input.file = Some(&file);
    let mut published = 0;
    let result = crate::token_input::cursor::parse_path_handle_span(input, |member| {
        published += 1;
        syntax.expressions.append_identifier_path_member(member)
    });
    assert!(result.is_err());
    assert_eq!(published, 0);
    assert!(
        parse_static_name_selection(&mut syntax, input)
            .unwrap()
            .is_none()
    );
    assert!(
        file.qualifiers
            .take_occurrences(&syntax, &Default::default())
            .is_empty()
    );
}

#[test]
fn field_names_commit_only_complete_qualifiers_and_leave_member_calls_intact() {
    for source in [
        "| wire |::Frame",
        "| wire |::Frame::",
        "| wire |::Frame::<Entry>",
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let file = crate::FileContext::default();
        let mut input = Input::new(source_id, &tokens, &mut syntax);
        input.file = Some(&file);
        assert!(input.take_field_name(FieldSite::Member).is_err());
        assert!(input.take_field_name(FieldSite::Literal).is_err());
        assert!(
            file.qualifiers
                .take_occurrences(&syntax, &Default::default())
                .is_empty()
        );
    }

    let tokens = crate::frontend_fixture::Lexer::new("encode::<Entry>")
        .tokenize()
        .unwrap();
    let source_id = source_text::SourceId(7);
    let mut syntax = SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    let (qualifier, member, rest) = input.take_field_name(FieldSite::Member).unwrap();
    assert!(qualifier.is_none());
    assert_eq!(member.as_str(&syntax), "encode");
    assert!(rest.at_expression_arguments());
    assert!(input.take_field_name(FieldSite::Literal).is_err());
}

#[test]
fn application_lookahead_leaves_qualified_names_to_the_parser() {
    for (source, selected) in [
        ("| catalog | :: Storage :: load", false),
        ("| catalog | :: Storage :: load::<Entry>()", false),
        ("| catalog | :: Storage :: load::<Entry>::field", true),
        ("| catalog | :: Storage :: load::<Entry", false),
        ("| catalog | :: Storage ::", false),
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let file = crate::FileContext::default();
        let mut input = Input::new(source_id, &tokens, &mut syntax);
        input.file = Some(&file);
        assert_eq!(
            input.after_uninvoked_application().is_some(),
            selected,
            "{source}"
        );
        assert!(
            file.qualifiers
                .take_occurrences(&syntax, &Default::default())
                .is_empty()
        );
    }
}

#[test]
fn static_arithmetic_keeps_the_selected_name_as_an_operand() {
    use syntax_trees::expression::BinaryOperator;
    use syntax_trees::types::TypeReferenceNode;

    for (source, operator, argument_index) in [
        (
            "machine prepare_buffer() { allocate::<Header, Layout::<Entry>::size /* gap */ + 1, Trailer>() }",
            BinaryOperator::Add,
            1,
        ),
        (
            "machine prepare_buffer() { allocate::<encoded_size::<Entry> * 2>() }",
            BinaryOperator::Multiply,
            0,
        ),
    ] {
        let syntax = crate::tests::parse_source(source);
        let expressions = &syntax.expressions;
        let call = expressions
            .iter_expressions()
            .find_map(|(_, node)| match node {
                ExpressionNode::Call(call) => Some(call),
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => None,
            })
            .expect("allocation call");
        let argument = &call.machine_arguments[argument_index];
        let TypeReferenceNode::ConstExpression(expression) = syntax
            .type_references
            .type_reference(argument.type_reference)
        else {
            panic!("expected a constant expression in {source}");
        };
        let ExpressionNode::Binary(binary) = expressions.expression(*expression) else {
            panic!("expected a binary expression in {source}");
        };
        assert_eq!(binary.operator, operator);
        assert!(matches!(
            expressions.expression(binary.right),
            ExpressionNode::Integer(_)
        ));
        let ExpressionNode::Name {
            application: Some(application),
            ..
        } = expressions.expression(binary.left)
        else {
            panic!("expected an applied name in {source}");
        };
        assert_eq!(application.arguments[0].path[0].as_str(&syntax), "Entry");
        if operator == BinaryOperator::Add {
            let member = expressions.static_member(application.member).unwrap();
            assert_eq!(member.path[0].as_str(&syntax), "size");
            assert_eq!(call.machine_arguments.len(), 3);
            assert_eq!(call.machine_arguments[2].path[0].as_str(&syntax), "Trailer");
        } else {
            assert!(!application.member.is_valid());
        }
    }
}

#[test]
fn static_operands_keep_called_members_on_their_receiver() {
    use syntax_trees::types::TypeReferenceNode;

    let source = "machine prepare_buffer() { allocate::<Header, Layout::<Entry> /* gap */ ::size::<Width>(), Trailer>() }";
    let syntax = crate::tests::parse_source(source);
    let expressions = &syntax.expressions;
    let mut calls = expressions
        .iter_expressions()
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Call(call) => Some((handle, call)),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        });
    let (size_expression, size) = calls.next().expect("size call");
    assert!(size.target_is_static && !size.callee.is_valid());
    assert_eq!(size.target.as_str(&syntax), "size");
    assert_eq!(size.machine_arguments.len(), 1);
    assert_eq!(size.machine_arguments[0].path[0].as_str(&syntax), "Width");
    let ExpressionNode::TypeExpression(receiver) = expressions.expression(size.receiver) else {
        panic!("expected a type receiver");
    };
    assert!(matches!(
        syntax.type_references.type_reference(*receiver),
        TypeReferenceNode::Generic { .. }
    ));
    let (_, allocate) = calls.next().expect("allocate call");
    let [header, length, trailer] = allocate.machine_arguments.as_ref() else {
        panic!("expected three allocation arguments");
    };
    assert_eq!(header.path[0].as_str(&syntax), "Header");
    assert_eq!(trailer.path[0].as_str(&syntax), "Trailer");
    let TypeReferenceNode::ConstExpression(expression) =
        syntax.type_references.type_reference(length.type_reference)
    else {
        panic!("expected a constant expression");
    };
    assert_eq!(*expression, size_expression);
    assert!(calls.next().is_none());

    let selection = crate::tests::parse_source(
        "machine prepare_buffer() { allocate::<Layout::<Entry>::size::<Width>>() }",
    );
    assert_eq!(selection.type_references.type_reference_count(), 0);
    let layout = selection
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) => call.machine_arguments[0].application.as_ref(),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("uninvoked layout selection");
    let member = selection.expressions.static_member(layout.member).unwrap();
    assert_eq!(member.path[0].as_str(&selection), "size");

    let nested = crate::tests::parse_source(
        "machine prepare_buffer() { allocate::<encoded_size::<Layout::<Entry>::size()>()>() }",
    );
    assert_eq!(nested.type_references.type_reference_count(), 4);
    assert_eq!(
        nested
            .expressions
            .iter_expressions()
            .filter(|(_, node)| matches!(node, ExpressionNode::Call(_)))
            .count(),
        3
    );
}

#[test]
fn static_paths_use_the_storage_of_their_final_operand() {
    use syntax_trees::types::TypeReferenceNode;

    let source = "use wire.omg; machine write_frame() { encode::<|wire|::Frame::Packet /* gap */ in Ready, |wire|::Width + 1, witness.key, Header>() }";
    let syntax = crate::tests::parse_source(source);
    let call = syntax
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("encode call");
    let [packet, width, evidence, header] = call.machine_arguments.as_ref() else {
        panic!("expected four static operands");
    };
    assert!(packet.path.is_empty() && width.path.is_empty() && evidence.path.is_empty());
    let references = &syntax.type_references;
    let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = references.type_reference(packet.type_reference)
    else {
        panic!("expected a constrained packet type");
    };
    let TypeReferenceNode::Named(name) = references.type_reference(*base_type) else {
        panic!("expected a packet name");
    };
    assert_eq!(name.as_str(&syntax), "|wire|::Frame::Packet");
    let [domain] = references.constraints(*constraints) else {
        panic!("expected one packet domain");
    };
    assert_eq!(domain.name.as_str(&syntax), "Ready");
    let TypeReferenceNode::ConstExpression(expression) =
        references.type_reference(width.type_reference)
    else {
        panic!("expected a width expression");
    };
    assert!(matches!(
        syntax.expressions.expression(*expression),
        ExpressionNode::Binary(_)
    ));
    let projection = evidence.evidence_projection.as_ref().unwrap();
    assert_eq!(projection.term.as_str(&syntax), "witness");
    assert_eq!(projection.member.as_str(&syntax), "key");
    assert_eq!(header.path[0].as_str(&syntax), "Header");
}

#[test]
fn static_paths_keep_qualified_heads_and_individual_members() {
    let source = "machine process_batch() { Owner::<| catalog | :: Storage :: queue :: reader :: load>::field :: value } use catalog.omg;";
    let parsed = crate::tests::parse_source(source);
    let expressions = &parsed.expressions;
    let (handle, owner) = expressions
        .iter_expressions()
        .find_map(|(handle, node)| {
            let ExpressionNode::Name {
                application: Some(application),
                ..
            } = node
            else {
                return None;
            };
            Some((handle, application))
        })
        .unwrap();
    let span = expressions.source_span(handle).span;
    assert_eq!(
        &source[span.start..span.end],
        "Owner::<| catalog | :: Storage :: queue :: reader :: load>::field :: value"
    );
    let argument = &owner.arguments[0].path;
    assert_eq!(argument.len(), 4);
    assert_eq!(argument[0].as_str(&parsed), "|catalog|::Storage");
    assert_eq!(
        argument[0].source_span().span.start,
        source.find('|').unwrap()
    );
    assert_eq!(argument[1].as_str(&parsed), "queue");
    assert_eq!(argument[2].as_str(&parsed), "reader");
    assert_eq!(argument[3].as_str(&parsed), "load");
    let leaf = expressions.static_member(owner.member).unwrap();
    assert_eq!(leaf.path.len(), 2);
    assert_eq!(leaf.path[0].as_str(&parsed), "field");
    assert_eq!(leaf.path[1].as_str(&parsed), "value");
}

#[test]
fn selected_members_keep_each_application_on_its_own_path() {
    let source = "machine process_batch() { consume(Storage::Owner::<'source, Entry>::Group::<'index, Key>::field::value, Buffer::<u32>::used) }";
    let parsed = crate::tests::parse_source(source);
    let expressions = &parsed.expressions;
    let mut selections = expressions.iter_expressions().filter_map(|(handle, node)| {
        let ExpressionNode::Name {
            application: Some(application),
            ..
        } = node
        else {
            return None;
        };
        let span = expressions.source_span(handle).span;
        Some((&source[span.start..span.end], application))
    });
    let (text, owner) = selections.next().unwrap();
    assert_eq!(
        text,
        "Storage::Owner::<'source, Entry>::Group::<'index, Key>::field::value"
    );
    assert_eq!(owner.lifetime_arguments[0].as_str(&parsed), "source");
    assert_eq!(owner.arguments[0].path[0].as_str(&parsed), "Entry");
    let group = expressions.static_member(owner.member).unwrap();
    assert_eq!(group.path[0].as_str(&parsed), "Group");
    let application = group.application.as_ref().unwrap();
    assert_eq!(application.lifetime_arguments[0].as_str(&parsed), "index");
    assert_eq!(application.arguments[0].path[0].as_str(&parsed), "Key");
    let leaf = expressions.static_member(application.member).unwrap();
    assert_eq!(leaf.path.len(), 2);
    assert_eq!(leaf.path[0].as_str(&parsed), "field");
    assert_eq!(leaf.path[1].as_str(&parsed), "value");
    assert!(leaf.application.is_none());

    let (text, buffer) = selections.next().unwrap();
    assert_eq!(text, "Buffer::<u32>::used");
    let used = expressions.static_member(buffer.member).unwrap();
    assert_eq!(used.path[0].as_str(&parsed), "used");
    assert!(used.application.is_none());
    assert!(selections.next().is_none());
    crate::tests::parse_error("machine process_batch() { Owner::<Entry>::Group::<Key>:: }");
}

#[test]
fn applied_array_length_keeps_its_expression() {
    use syntax_trees::item::Item;
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    let parsed = crate::tests::parse_source("data Row = [u8; Size::<Entry>];");
    let Item::TypeAlias(alias) = parsed.root_items().next().unwrap() else {
        panic!("array alias");
    };
    let types = &parsed.type_references;
    let TypeReferenceNode::FixedArray {
        length: FixedArrayLength::Expression(length),
        ..
    } = types.type_reference(alias.expansion)
    else {
        panic!("expression length");
    };
    let TypeReferenceNode::ConstExpression(expression) = types.type_reference(*length) else {
        panic!("constant expression");
    };
    assert!(parsed.expressions.applied_name(*expression).is_some());
}

#[test]
fn uninvoked_names_cannot_be_called_or_used_as_compound_targets() {
    let source = "machine process_batch() { (encode::<Entry>)() }";
    let error = crate::tests::parse_error(source);
    assert_eq!(
        error.kind,
        diagnostics::ParseRefusalKind::NonCallableDescription
    );
    let span = error.source_span.span;
    assert_eq!(&source[span.start..span.end], "(encode::<Entry>)()");
    crate::tests::parse_error("machine process_batch() { encode::<Entry> += 1; }");
}

#[test]
fn uninvoked_symbols_still_validate_lifetime_order() {
    let tokens = crate::frontend_fixture::Lexer::new("<Entry, 'late>")
        .tokenize()
        .unwrap();
    let source_id = source_text::SourceId(7);
    let mut syntax = SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    assert!(try_parse_static_symbol_application(&mut syntax, input).is_err());
}

#[test]
fn uninvoked_arguments_need_a_live_name_after_rewind() {
    let source_id = source_text::SourceId(7);
    let tokens = crate::frontend_fixture::Lexer::new("encode::<Entry>")
        .tokenize()
        .unwrap();
    let mut syntax = SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    let checkpoint = syntax.append_checkpoint();
    let (name, rest) =
        crate::expressions::parse::parse_expression_handle(&mut syntax, input).unwrap();
    assert!(rest.is_empty());
    assert!(syntax.expressions.applied_name(name).is_some());

    syntax.rewind_appended(checkpoint);
    assert!(syntax.expressions.applied_name(name).is_none());
    let (_, separator) = input.take_identifier().unwrap();
    assert!(
        try_parse_static_machine_arguments(&mut syntax, separator)
            .unwrap()
            .is_none()
    );
    assert_eq!(syntax.expressions.iter_expressions().count(), 0);
}

#[test]
fn rejected_nested_static_attempts_leave_the_published_prefix_intact() {
    for spelling in [
        "::<Outer<Entry>()",
        "::<Outer<Entry>; next>()",
        "::<Outer<Entry>)>()",
        "::<Outer<Entry>>",
        "::<'request 'response>()",
        "::<'request Entry>()",
        "::<'request, Buffer<'storage Entry>, Footer>()",
        "::<Entry, 'late>()",
        "::<Header,Buffer<Entry>,Footer + >()",
        "::<Outer<[u8; Count]>, value + >()",
        "::<Outer<Inner<3>>, value + >()",
        "::<Header, Buffer<Base + 1>, 4 + >()",
        "::<Header, Layout::<Entry>::size::<Width, 'late>(), Trailer>()",
        "::<Header, Layout::<Entry>::size + >()",
        "::<42, 0xffu0>()",
        "::<42,0xffu0 /* gap */>()",
        "::<42,0xffu0 + 1>()",
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(spelling)
            .tokenize()
            .unwrap();

        let mut syntax = SyntaxTrees::new(source_text::SourceId(7));
        let prefix = syntax.expressions.insert(ExpressionNode::Boolean(true));
        let input = Input::new(source_text::SourceId(7), &tokens, &mut syntax);
        let initial_type_count = syntax.type_references.type_reference_count();
        assert!(
            try_parse_static_machine_arguments(&mut syntax, input)
                .unwrap()
                .is_none()
        );
        assert_eq!(syntax.expressions.iter_expressions().count(), 1);
        assert_eq!(
            syntax.type_references.type_reference_count(),
            initial_type_count
        );
        assert!(matches!(
            syntax.expressions.expression(prefix),
            ExpressionNode::Boolean(true)
        ));
    }
}
