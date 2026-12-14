use crate::frontend_fixture::Lexer;
use crate::token_input::cursor::Input;
use syntax_trees::expression::ExpressionNode;

#[test]
fn constructor_paths_keep_authored_field_evaluation_order_and_full_span() {
    for name in [
        "Value",
        "settings :: Value",
        "dep :: settings :: Value :: Some",
    ] {
        let source = format!("{name} {{ second: observe_second(), first: observe_first() }}");
        let source_id = source_text::SourceId::default();
        let tokens = Lexer::new(&source).tokenize().expect("tokens");
        let mut trees = syntax_trees::SyntaxTrees::new(source_id);

        let input = Input::new(source_id, &tokens, &mut trees);
        let (expression, rest) =
            crate::expressions::parse::parse_expression_handle(&mut trees, input)
                .expect("qualified constructor");
        assert!(rest.is_empty());
        let ExpressionNode::StructLiteral(literal) = trees.expressions.expression(expression)
        else {
            panic!("constructor must remain an ordinary structural literal");
        };
        assert_eq!(
            literal.constructor_name.as_str(&trees),
            name.replace(' ', "")
        );
        let span = literal.constructor_name.source_span().span;
        assert_eq!(&source[span.start..span.end], name);
        let fields = trees.expressions.struct_fields(literal.fields);
        assert_eq!(fields.len(), 2);
        for (field, expected) in fields.iter().zip(["second", "first"]) {
            assert_eq!(field.name.as_str(&trees), expected);
            let ExpressionNode::Call(call) = trees.expressions.expression(field.value) else {
                panic!("authored field call must be retained");
            };
            assert_eq!(call.target.as_str(&trees), format!("observe_{expected}"));
        }
    }
}

#[test]
fn an_applied_constructor_keeps_the_arguments_on_each_named_owner() {
    use syntax_trees::types::TypeReferenceNode;

    let source = "const V: T = Envelope::<u32>::Body::<bool>::Value { value: true };";
    let parsed = crate::tests::parse_source(source);
    let literal = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| {
            if let ExpressionNode::StructLiteral(literal) = node {
                Some(literal)
            } else {
                None
            }
        })
        .unwrap();
    assert_eq!(
        literal.constructor_name.as_str(&parsed),
        "Envelope::Body::Value"
    );
    let span = literal.constructor_name.source_span().span;
    assert_eq!(
        &source[span.start..span.end],
        "Envelope::<u32>::Body::<bool>::Value"
    );
    let TypeReferenceNode::ConstructorCarrier(path) = parsed
        .type_references
        .type_reference(literal.application_type)
    else {
        panic!("an applied literal retains its entire scoped selection");
    };
    let mut segment = path.as_ref();
    for (name, argument) in [("Envelope", "u32"), ("Body", "bool")] {
        assert_eq!(segment.path[0].as_str(&parsed), name);
        let application = segment.application.as_ref().unwrap();
        assert_eq!(application.arguments[0].path[0].as_str(&parsed), argument);
        segment = parsed
            .expressions
            .static_member(application.member)
            .unwrap();
    }
    assert_eq!(segment.path[0].as_str(&parsed), "Value");
    assert!(segment.application.is_none());
}

#[test]
fn an_applied_pattern_retains_each_selected_member_and_the_full_span() {
    use syntax_trees::expression::MatchPattern;
    use syntax_trees::types::TypeReferenceNode;

    let source = "machine inspect(input: T) -> u8 {
        match input { Envelope::<u32>::Body::<bool>::Value { item } -> item, _ -> 0 }
    }";
    let parsed = crate::tests::parse_source(source);
    let table = &parsed.expressions;
    let dispatch = table
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) => Some(dispatch),
            _ => None,
        })
        .expect("match expression");
    let arm = &table.match_arms(dispatch.arms)[0];
    let [MatchPattern::Destructure(pattern)] = table.match_patterns(arm.patterns) else {
        panic!("expected a record pattern");
    };
    let ExpressionNode::Name {
        members,
        application: None,
    } = table.expression(pattern.head)
    else {
        panic!("the pattern head holds the selected identifiers");
    };
    assert!(
        table
            .identifier_path_members(*members)
            .iter()
            .map(|member| member.as_str(&parsed))
            .eq(["Envelope", "Body", "Value"])
    );
    let TypeReferenceNode::ConstructorCarrier(selection) = parsed
        .type_references
        .type_reference(pattern.application_type)
    else {
        panic!("expected the applied pattern carrier");
    };
    let name = selection.selected_name(&parsed).unwrap();
    assert_eq!(name.as_str(&parsed), "Envelope::Body::Value");
    let span = name.source_span().span;
    assert_eq!(
        &source[span.start..span.end],
        "Envelope::<u32>::Body::<bool>::Value"
    );
}
