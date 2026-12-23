// Integration tests for page adoption of constant-extent probes, arena pre-sizing, and syntax node size ceilings.

use numeric_literals::IntegerLiteral;
use source_text::SourceId;
use syntax_trees::{SyntaxTrees, expression::ExpressionNode};

#[test]
fn adopting_a_page_preserves_its_constant_extent_roots() {
    let mut forest = SyntaxTrees::new(SourceId(1));
    let mut page = SyntaxTrees::new_with_generation(SourceId(2), 2);
    let expression = page
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    page.roots.constant_extent_probes.push((expression, true));
    forest.adopt_page(page);
    assert_eq!(forest.roots.constant_extent_probes, [(expression, true)]);
    assert!(matches!(
        forest.expressions.expression(expression),
        ExpressionNode::Integer(literal) if literal.value_i64() == Some(1)
    ));
    let mut copied = SyntaxTrees::new(SourceId(1));
    copied.extend_from(&forest);
    let &[(copied_expression, is_public)] = copied.roots.constant_extent_probes.as_slice() else {
        panic!("copied forest should retain one constant extent probe");
    };
    assert!(is_public);
    assert!(matches!(
        copied.expressions.expression(copied_expression),
        ExpressionNode::Integer(literal) if literal.value_i64() == Some(1)
    ));
    assert!(matches!(
        forest.expressions.expression(expression),
        ExpressionNode::Integer(_)
    ));
}

#[test]
fn reserving_from_source_bytes_preserves_counts_and_page_adoption() {
    let mut empty = SyntaxTrees::new_with_generation(SourceId(1), 1);
    empty.reserve_for_source_bytes(0);
    assert_eq!(empty.syntax_node_count(), 0);
    assert_eq!(empty.page_count(), 1);

    let mut page = SyntaxTrees::new_with_generation(SourceId(2), 2);
    page.reserve_for_source_bytes(32 * 1024);
    assert_eq!(page.syntax_node_count(), 0);
    let expr = page
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(42)));
    assert_eq!(expr.generation(), 2);
    assert_eq!(page.syntax_node_count(), 1);

    empty.adopt_page(page);
    assert_eq!(empty.syntax_node_count(), 1);
    assert_eq!(empty.page_count(), 2);
    assert!(matches!(
        empty.expressions.expression(expr),
        ExpressionNode::Integer(literal) if literal.value_i64() == Some(42)
    ));
}

#[test]
fn syntax_tree_nodes_stay_compact() {
    use std::mem::{needs_drop, size_of};
    assert!(
        size_of::<ExpressionNode>() <= 32,
        "syntax::ExpressionNode grew to {} bytes",
        size_of::<ExpressionNode>()
    );
    assert!(
        size_of::<syntax_trees::statement::StatementNode>() <= 24,
        "syntax::StatementNode grew to {} bytes",
        size_of::<syntax_trees::statement::StatementNode>()
    );
    assert!(
        !needs_drop::<syntax_trees::statement::StatementNode>(),
        "syntax::StatementNode must stay Copy with zero Drop glue"
    );
    assert!(
        size_of::<syntax_trees::types::TypeReferenceNode>() <= 88,
        "syntax::TypeReferenceNode grew to {} bytes",
        size_of::<syntax_trees::types::TypeReferenceNode>()
    );
    assert!(
        size_of::<syntax_trees::item::DataDefinition>() <= 168,
        "syntax::DataDefinition grew to {} bytes",
        size_of::<syntax_trees::item::DataDefinition>()
    );
    assert!(
        size_of::<syntax_trees::item::DomainDefinition>() <= 136,
        "syntax::DomainDefinition grew to {} bytes",
        size_of::<syntax_trees::item::DomainDefinition>()
    );
    assert!(
        size_of::<syntax_trees::item::TypeParameter>() <= 128,
        "syntax::TypeParameter grew to {} bytes",
        size_of::<syntax_trees::item::TypeParameter>()
    );
}
