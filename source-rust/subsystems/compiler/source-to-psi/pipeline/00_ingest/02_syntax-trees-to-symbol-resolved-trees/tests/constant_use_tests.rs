#[test]
fn repeated_constant_uses_name_one_declaration_and_keep_their_own_source_selections() {
    use super::resolve_side_table;
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::Item;

    let source = "data Block [copy] { before: u64; bytes: [u8; 3]; after: u64; }
        const FILL: Block = Block { before: 17u64, bytes: [1u8, 2u8, 3u8], after: 91u64 };
        machine main() { let first: Block = FILL; let second: Block = FILL; }";
    let program = resolve_side_table(source);
    assert!(
        program.is_ok(),
        "repeated constant uses should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    let const_item = program
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find(|&handle| matches!(program.ast.root_item(handle), Item::Const(_)))
        .expect("const FILL item");
    let Item::Const(const_def) = program.ast.root_item(const_item) else {
        unreachable!();
    };
    assert!(matches!(
        program.ast.expressions.expression(const_def.initializer),
        ExpressionNode::StructLiteral(_)
    ));
    let const_symbol = program.item_symbol(const_item).expect("const FILL symbol");

    let mut matched_handles = Vec::new();
    for (start, name) in source.match_indices("FILL").skip(1) {
        let handle = program
            .dense_index
            .expressions
            .handles()
            .find_map(
                |(_, handle)| match program.ast.expressions.expression(handle) {
                    ExpressionNode::Name { members, .. } => {
                        let idents = program.ast.expressions.identifier_path_members(*members);
                        let span = idents.first()?.source_span().span;
                        (span.start == start && span.end == start + name.len()).then_some(handle)
                    }
                    _ => None,
                },
            )
            .expect("FILL expression occurrence");
        assert_eq!(program.expression_symbol(handle), Some(const_symbol));
        matched_handles.push(handle);
    }
    assert_eq!(matched_handles.len(), 2);
    assert_ne!(matched_handles[0], matched_handles[1]);
}

#[test]
fn a_nested_use_of_a_type_scoped_constant_retains_its_carrier() {
    use super::resolve_side_table;
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::Item;

    let source = "data Paint [copy] { value: u32; }
        const Paint::TOP: Paint = Paint { value: 9 };
        machine make() -> Paint { selected() machine selected() -> Paint { Paint::TOP } }";
    let program = resolve_side_table(source);
    assert!(
        program.is_ok(),
        "nested use of type-scoped constant should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    let const_item = program
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find(|&handle| matches!(program.ast.root_item(handle), Item::Const(_)))
        .expect("const Paint::TOP item");
    let const_symbol = program
        .item_symbol(const_item)
        .expect("const Paint::TOP symbol");
    let start = source.rfind("Paint::TOP").unwrap();
    let handle = program
        .dense_index
        .expressions
        .handles()
        .find_map(
            |(_, handle)| match program.ast.expressions.expression(handle) {
                ExpressionNode::Name { members, .. } => {
                    let idents = program.ast.expressions.identifier_path_members(*members);
                    let first_span = idents.first()?.source_span().span;
                    (first_span.start == start && idents.len() == 2).then_some(handle)
                }
                _ => None,
            },
        )
        .expect("selected type-scoped constant");
    assert_eq!(program.expression_symbol(handle), Some(const_symbol));
}
