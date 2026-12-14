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
