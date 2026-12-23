// Tests struct literal constructor paths, nested field qualifiers and `..` omissions, and applied generic constructors and patterns.

use crate::frontend_fixture::Lexer;
use crate::token_input::cursor::Input;
use std::sync::Arc;
use syntax_trees::expression::ExpressionNode;

#[test]
fn constructor_paths_keep_authored_field_evaluation_order_and_full_span() {
    for name in [
        "Value",
        "settings::Value",
        "|dep|::Value",
        "|dep|::settings::Value",
        "| dep | :: settings :: Value",
        "settings :: Value",
        "dep :: settings :: Value :: Some",
    ] {
        let source: Arc<str> =
            format!("{name} {{ second: observe_second(), first: observe_first() }}").into();
        let source_id = source_text::SourceId::default();
        let tokens = crate::frontend_fixture::lex_retained(source.clone()).expect("tokens");
        let mut trees = syntax_trees::SyntaxTrees::new(source_id);

        let input = Input::new(source_id, &tokens, &mut trees);
        let (expression, rest) =
            crate::expressions::parse::parse_expression_handle(&mut trees, input)
                .expect("qualified constructor");
        assert!(rest.is_empty());
        let ExpressionNode::StructLiteral(literal_handle) =
            trees.expressions.expression(expression)
        else {
            panic!("constructor must remain an ordinary structural literal");
        };
        let literal = trees.expressions.struct_literal(*literal_handle);
        assert_eq!(
            literal.constructor_name.as_str(&trees),
            name.replace(' ', "")
        );
        let span = literal.constructor_name.source_span().span;
        assert_eq!(&source[span.start..span.end], name);
        if !name.contains(' ') {
            assert!(
                std::ptr::eq(
                    literal.constructor_name.as_str(&trees),
                    &source[span.start..span.end]
                ),
                "{name}"
            );
        }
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
fn nested_literals_keep_fields_qualifiers_and_omissions_local() {
    let source = "Outer { before: first(), child: Inner::<u32> { Owner::item: read(), .., }, empty: Empty {}, |dep|::Owner::after: last() } /* gap */";
    let source_id = source_text::SourceId(23);
    let tokens = Lexer::new(source).tokenize().expect("tokens");
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut trees);
    let (root, rest) = crate::expressions::parse::parse_expression_handle(&mut trees, input)
        .expect("nested constructors");
    assert!(rest.is_empty());
    let expressions = &trees.expressions;
    let literal = |handle| {
        let ExpressionNode::StructLiteral(literal_handle) = expressions.expression(handle) else {
            panic!("expected struct literal");
        };
        expressions.struct_literal(*literal_handle)
    };
    let text = |handle| {
        let source_span = expressions.source_span(handle);
        assert_eq!(source_span.source_id, source_id);
        &source[source_span.span.start..source_span.span.end]
    };
    let outer = literal(root);
    assert!(!outer.zero_omitted_fields);
    assert_eq!(text(root), source.trim_end_matches(" /* gap */"));
    let [before, child, empty, after] = expressions.struct_fields(outer.fields) else {
        panic!("expected four outer fields");
    };
    assert_eq!(text(before.value), "first()");
    assert_eq!(text(after.value), "last()");
    assert_eq!(after.name.as_str(&trees), "after");
    assert_eq!(
        after.qualifier.as_ref().unwrap().as_str(&trees),
        "|dep|::Owner"
    );
    assert!(child.qualifier.is_none());
    assert_eq!(
        text(child.value),
        "Inner::<u32> { Owner::item: read(), .., }"
    );
    let inner = literal(child.value);
    assert!(inner.zero_omitted_fields);
    assert!(inner.application_type.is_valid());
    let [item] = expressions.struct_fields(inner.fields) else {
        panic!("expected one inner field");
    };
    assert_eq!(item.qualifier.as_ref().unwrap().as_str(&trees), "Owner");
    assert_eq!(item.name.as_str(&trees), "item");
    assert_eq!(text(item.value), "read()");
    let empty = literal(empty.value);
    assert!(!empty.zero_omitted_fields);
    assert!(empty.fields.is_empty() && !empty.fields.start().is_valid());
}

#[test]
fn an_applied_constructor_keeps_the_arguments_on_each_named_owner() {
    use syntax_trees::types::TypeReferenceNode;

    let source = "const V: T = Envelope::<u32>::Body::<bool8>::Value { value: true };";
    let parsed = crate::tests::parse_source(source);
    let literal = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| {
            if let ExpressionNode::StructLiteral(literal_handle) = node {
                Some(parsed.expressions.struct_literal(*literal_handle))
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
        "Envelope::<u32>::Body::<bool8>::Value"
    );
    let TypeReferenceNode::ConstructorCarrier(path) = parsed
        .type_references
        .type_reference(literal.application_type)
    else {
        panic!("an applied literal retains its entire scoped selection");
    };
    let mut segment = path.as_ref();
    for (name, argument) in [("Envelope", "u32"), ("Body", "bool8")] {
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
        match input { Envelope::<u32>::Body::<bool8>::Value { item } -> item, _ -> 0 }
    }";
    let parsed = crate::tests::parse_source(source);
    let table = &parsed.expressions;
    let dispatch = table
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) => Some(dispatch),
            ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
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
        "Envelope::<u32>::Body::<bool8>::Value"
    );
}
