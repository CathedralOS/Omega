use crate::expressions::postfix::*;

#[test]
fn call_receivers_and_test_facet_owners_share_the_callee_path() {
    for (source, prefix_count, projection) in [
        ("run()", 0, false),
        ("owner::run()", 1, false),
        ("owner::nested::run()", 2, false),
        ("owner::tests::group()", 2, false),
        ("owner::tests::service::<Checks>()", 2, false),
        ("owner::tests::group::<Checks::run>()", 1, true),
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
            let ExpressionNode::Member(member) = expressions.expression(call.receiver) else {
                panic!("expected tests projection");
            };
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
fn standalone_static_integers_need_no_expression_or_type_rows() {
    let source_id = source_text::SourceId(7);
    let tokens = crate::frontend_fixture::Lexer::new("::<42 /* gap */,0xffu32>()")
        .tokenize()
        .unwrap();
    let mut syntax = SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    let initial_type_count = syntax.type_references.type_reference_count();
    let (call, rest) = try_parse_static_machine_arguments(&mut syntax, input)
        .unwrap()
        .unwrap();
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

#[test]
fn static_addition_keeps_both_operands_and_the_operator() {
    let source = "machine prepare_buffer() { reserve_bytes::<42 + 1>() }";
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call),
            _ => None,
        })
        .unwrap();
    let argument = &call.machine_arguments[0];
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
    for (operand, expected_value) in [(addition.left, 42), (addition.right, 1)] {
        let ExpressionNode::Integer(literal) = parsed.expressions.expression(operand) else {
            panic!("expected an integer operand");
        };
        assert_eq!(literal.value_i64(), Some(expected_value));
    }
}

#[test]
fn uninvoked_names_keep_their_arguments_and_source_spans() {
    let source = "machine f() { use_it(A::g::<'a, T, 2>, h::<'b>) }";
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
    assert_eq!(text, "A::g::<'a, T, 2>");
    assert_eq!(members.len(), 2);
    assert_eq!(members[1].as_str(&parsed), "g");
    assert_eq!(application.lifetime_arguments[0].as_str(&parsed), "a");
    assert_eq!(application.arguments.len(), 2);
    assert!(application.arguments[1].const_literal.is_some());
    let (text, _, application) = names.next().expect("lifetime-only name");
    assert_eq!(text, "h::<'b>");
    assert_eq!(application.lifetime_arguments[0].as_str(&parsed), "b");
    assert!(application.arguments.is_empty());
    assert!(names.next().is_none());

    let parsed = crate::tests::parse_source("machine f() { match g::<T> { _ -> x } }");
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
fn application_lookahead_leaves_qualified_names_to_the_parser() {
    for (source, selected) in [
        ("| lib | :: A :: go", false),
        ("| lib | :: A :: go::<T>()", false),
        ("| lib | :: A :: go::<T>::field", true),
        ("| lib | :: A :: go::<T", false),
        ("| lib | :: A ::", false),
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
fn static_paths_keep_qualified_heads_and_individual_members() {
    let source = "machine f() { Owner::<| lib | :: A :: go>::field :: value } use lib.omg;";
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
    assert_eq!((span.start, span.end), (14, 57));
    let argument = &owner.arguments[0].path;
    assert_eq!(argument.len(), 2);
    assert_eq!(argument[0].as_str(&parsed), "|lib|::A");
    assert_eq!(argument[0].source_span().span.start, 22);
    assert_eq!(argument[1].as_str(&parsed), "go");
    let leaf = expressions.static_member(owner.member).unwrap();
    assert_eq!(leaf.path.len(), 2);
    assert_eq!(leaf.path[0].as_str(&parsed), "field");
    assert_eq!(leaf.path[1].as_str(&parsed), "value");
}

#[test]
fn selected_members_keep_each_application_on_its_own_path() {
    let source = "machine f() { consume(A::Owner::<'a, T>::Group::<'b, U>::field::value, Buffer::<u32>::used) }";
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
    assert_eq!(text, "A::Owner::<'a, T>::Group::<'b, U>::field::value");
    assert_eq!(owner.lifetime_arguments[0].as_str(&parsed), "a");
    assert_eq!(owner.arguments[0].path[0].as_str(&parsed), "T");
    let group = expressions.static_member(owner.member).unwrap();
    assert_eq!(group.path[0].as_str(&parsed), "Group");
    let application = group.application.as_ref().unwrap();
    assert_eq!(application.lifetime_arguments[0].as_str(&parsed), "b");
    assert_eq!(application.arguments[0].path[0].as_str(&parsed), "U");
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
    crate::tests::parse_error("machine f() { Owner::<T>::Group::<U>:: }");
}

#[test]
fn applied_array_length_keeps_its_expression() {
    use syntax_trees::item::Item;
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    let parsed = crate::tests::parse_source("data Row = [u8; Size::<T>];");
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
    let error = crate::tests::parse_error("machine f() { (g::<T>)() }");
    assert_eq!(
        error.kind,
        diagnostics::ParseRefusalKind::NonCallableDescription
    );
    assert_eq!(
        (error.source_span.span.start, error.source_span.span.end),
        (14, 24)
    );
    crate::tests::parse_error("machine f() { g::<T> += 1; }");
}

#[test]
fn uninvoked_symbols_still_validate_lifetime_order() {
    let tokens = crate::frontend_fixture::Lexer::new("<T, 'late>")
        .tokenize()
        .unwrap();
    let source_id = source_text::SourceId(7);
    let mut syntax = SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut syntax);
    assert!(try_parse_static_symbol_application(&mut syntax, input).is_err());
}

#[test]
fn rejected_nested_static_attempts_leave_the_published_prefix_intact() {
    for spelling in [
        "::<Outer<T>()",
        "::<Outer<T>; next>()",
        "::<Outer<T>)>()",
        "::<Outer<T>>",
        "::<T, 'late>()",
        "::<Outer<[u8; Count]>, value + >()",
        "::<Outer<Inner<3>>, value + >()",
        "::<42, 0xffu0>()",
    ] {
        let tokens = crate::frontend_fixture::Lexer::new(spelling)
            .tokenize()
            .unwrap();

        let mut syntax = SyntaxTrees::new(source_text::SourceId(7));
        let prefix = syntax.expressions.insert(ExpressionNode::Boolean(true));
        let input = Input::new(source_text::SourceId(7), &tokens, &mut syntax);
        let types = syntax.type_references.type_reference_count();
        assert!(
            try_parse_static_machine_arguments(&mut syntax, input)
                .unwrap()
                .is_none()
        );
        assert_eq!(syntax.expressions.iter_expressions().count(), 1);
        assert_eq!(syntax.type_references.type_reference_count(), types);
        assert!(matches!(
            syntax.expressions.expression(prefix),
            ExpressionNode::Boolean(true)
        ));
    }
}
