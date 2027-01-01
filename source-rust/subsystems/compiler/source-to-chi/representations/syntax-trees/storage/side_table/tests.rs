// Unit tests for `SyntaxTableCounts`, `DenseSyntaxIndex` bijection across generation gaps, `DenseSideTable`, and `DenseSentinelTable`.

use crate::expression::{ExpressionHandle, ExpressionNode};
use crate::identifier::Identifier;
use crate::item::{Item, ItemHandle, UseItem};
use crate::statement::{StatementHandle, StatementNode};
use crate::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::{DenseSentinelTable, DenseSideTable, DenseSyntaxIndex, SyntaxTableCounts, SyntaxTrees};
use arena::Handle;
use numeric_literals::IntegerLiteral;
use source_text::SourceId;

fn build_multi_page_forest() -> (
    SyntaxTrees,
    Vec<ItemHandle>,
    Vec<ExpressionHandle>,
    Vec<StatementHandle>,
    Vec<TypeReferenceHandle>,
) {
    let mut forest = SyntaxTrees::new_with_generation(SourceId(1), 1);
    let mut item_handles = Vec::new();
    let mut expression_handles = Vec::new();
    let mut statement_handles = Vec::new();
    let mut type_reference_handles = Vec::new();

    // Page 1: items, expressions, statements, NO type references (tests leading empty page).
    item_handles.push(forest.push_root_item(Item::Use(UseItem::default())));
    item_handles.push(forest.push_root_item(Item::Use(UseItem::default())));
    let first_expression = forest
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(10)));
    let second_expression = forest.expressions.insert(ExpressionNode::Boolean(true));
    expression_handles.push(first_expression);
    expression_handles.push(second_expression);
    statement_handles.push(
        forest
            .statements
            .insert(StatementNode::Expression(first_expression)),
    );

    // Page 2: expressions and type references, NO items or statements (tests interior gap).
    forest.begin_page(2);
    let third_expression = forest
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(20)));
    expression_handles.push(third_expression);
    type_reference_handles.push(forest.type_references.insert_unit());
    type_reference_handles.push(
        forest
            .type_references
            .insert_named(Identifier::generated("Counter")),
    );

    // Page 4 (skipping generation 3 completely): all four arenas populated.
    let mut adopted_unit = SyntaxTrees::new_with_generation(SourceId(2), 4);
    item_handles.push(adopted_unit.push_root_item(Item::Use(UseItem::default())));
    let fourth_expression = adopted_unit
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(40)));
    let fifth_expression = adopted_unit
        .expressions
        .insert(ExpressionNode::Boolean(false));
    expression_handles.push(fourth_expression);
    expression_handles.push(fifth_expression);
    statement_handles.push(
        adopted_unit
            .statements
            .insert(StatementNode::Expression(fourth_expression)),
    );
    statement_handles.push(
        adopted_unit
            .statements
            .insert(StatementNode::Expression(fifth_expression)),
    );
    type_reference_handles.push(
        adopted_unit
            .type_references
            .insert(TypeReferenceNode::Named(Identifier::generated("Result"))),
    );

    forest.adopt_page(adopted_unit);
    (
        forest,
        item_handles,
        expression_handles,
        statement_handles,
        type_reference_handles,
    )
}

#[test]
fn table_counts_match_empty_and_multi_page_forests() {
    let empty_forest = SyntaxTrees::new(SourceId(0));
    let empty_counts = empty_forest.table_counts();
    assert_eq!(empty_counts, SyntaxTableCounts::default());
    assert_eq!(empty_counts.total_count(), 0);
    assert_eq!(empty_forest.tables.table_counts(), empty_counts);
    assert_eq!(empty_forest.syntax_node_count(), 0);

    let (forest, item_handles, expression_handles, statement_handles, type_reference_handles) =
        build_multi_page_forest();
    let counts = forest.table_counts();
    assert_eq!(
        counts,
        SyntaxTableCounts {
            item_count: item_handles.len(),
            expression_count: expression_handles.len(),
            statement_count: statement_handles.len(),
            type_reference_count: type_reference_handles.len(),
        }
    );
    assert_eq!(forest.tables.table_counts(), counts);
    assert_eq!(forest.syntax_node_count(), counts.total_count());
    assert_eq!(counts.total_count(), 3 + 5 + 3 + 3);
}

#[test]
fn dense_index_is_bijective_across_multi_page_forest_with_gaps() {
    let (forest, item_handles, expression_handles, statement_handles, type_reference_handles) =
        build_multi_page_forest();
    let dense = forest.dense_index();
    assert_eq!(dense, DenseSyntaxIndex::from_tables(&forest.tables));
    assert_eq!(dense.table_counts(), forest.table_counts());

    // Verify bijection for all four arenas: every handle maps uniquely to 0..count
    // and handle_at is the exact inverse.
    for (expected_index, &handle) in item_handles.iter().enumerate() {
        assert_eq!(dense.item_index(handle), Some(expected_index));
        assert_eq!(dense.item_slot(handle), Some(expected_index as u32));
        assert!(dense.items.contains(handle));
        assert_eq!(dense.items.handle_at(expected_index), Some(handle));
    }
    for (expected_index, &handle) in expression_handles.iter().enumerate() {
        assert_eq!(dense.expression_index(handle), Some(expected_index));
        assert_eq!(dense.expression_slot(handle), Some(expected_index as u32));
        assert!(dense.expressions.contains(handle));
        assert_eq!(dense.expressions.handle_at(expected_index), Some(handle));
    }
    for (expected_index, &handle) in statement_handles.iter().enumerate() {
        assert_eq!(dense.statement_index(handle), Some(expected_index));
        assert_eq!(dense.statement_slot(handle), Some(expected_index as u32));
        assert!(dense.statements.contains(handle));
        assert_eq!(dense.statements.handle_at(expected_index), Some(handle));
    }
    for (expected_index, &handle) in type_reference_handles.iter().enumerate() {
        assert_eq!(dense.type_reference_index(handle), Some(expected_index));
        assert_eq!(
            dense.type_reference_slot(handle),
            Some(expected_index as u32)
        );
        assert!(dense.type_references.contains(handle));
        assert_eq!(
            dense.type_references.handle_at(expected_index),
            Some(handle)
        );
    }

    // Verify handles() iterator matches expected bijection order.
    let iterated_expressions: Vec<(usize, ExpressionHandle)> =
        dense.expressions.handles().collect();
    let expected_expressions: Vec<(usize, ExpressionHandle)> =
        expression_handles.iter().copied().enumerate().collect();
    assert_eq!(iterated_expressions, expected_expressions);

    let iterated_type_refs: Vec<(usize, TypeReferenceHandle)> =
        dense.type_references.handles().collect();
    let expected_type_refs: Vec<(usize, TypeReferenceHandle)> =
        type_reference_handles.iter().copied().enumerate().collect();
    assert_eq!(iterated_type_refs, expected_type_refs);
}

#[test]
fn dense_index_rejects_invalid_out_of_bounds_and_unindexed_generations() {
    let (forest, _, _, _, _) = build_multi_page_forest();
    let dense = forest.dense_index();

    // Invalid (zero) handle is rejected.
    assert_eq!(dense.item_index(ItemHandle::invalid()), None);
    assert_eq!(dense.expression_index(ExpressionHandle::invalid()), None);
    assert_eq!(dense.statement_index(StatementHandle::invalid()), None);
    assert_eq!(
        dense.type_reference_index(TypeReferenceHandle::invalid()),
        None
    );

    // Generation before first_generation (type_references starts at gen 2).
    assert_eq!(dense.type_reference_index(Handle::from_parts(1, 1)), None);

    // Absent interior generation (gen 3 was never populated in any arena; gen 2 has no items).
    assert_eq!(dense.item_index(Handle::from_parts(1, 2)), None);
    assert_eq!(dense.item_index(Handle::from_parts(1, 3)), None);
    assert_eq!(dense.expression_index(Handle::from_parts(1, 3)), None);
    assert_eq!(dense.statement_index(Handle::from_parts(1, 2)), None);
    assert_eq!(dense.statement_index(Handle::from_parts(1, 3)), None);
    assert_eq!(dense.type_reference_index(Handle::from_parts(1, 3)), None);

    // Generation past the highest populated page.
    assert_eq!(dense.expression_index(Handle::from_parts(1, 5)), None);

    // Slot past the end of a populated page (page 1 has 2 expressions, page 2 has 1).
    assert_eq!(dense.expression_index(Handle::from_parts(3, 1)), None);
    assert_eq!(dense.expression_index(Handle::from_parts(2, 2)), None);
    assert_eq!(dense.expression_index(Handle::from_parts(3, 4)), None);

    // Reverse lookup past total_count returns None.
    assert_eq!(dense.items.handle_at(dense.items.len()), None);
    assert_eq!(dense.expressions.handle_at(dense.expressions.len()), None);
    assert_eq!(dense.statements.handle_at(dense.statements.len()), None);
    assert_eq!(
        dense.type_references.handle_at(dense.type_references.len()),
        None
    );

    // Empty index rejects all handles and indices.
    let empty_dense = SyntaxTrees::new(SourceId(0)).dense_index();
    assert!(empty_dense.items.is_empty());
    assert_eq!(empty_dense.item_index(Handle::from_parts(1, 1)), None);
    assert_eq!(empty_dense.items.handle_at(0), None);
}

#[test]
fn dense_side_table_stores_and_reads_values_by_handle_and_slot() {
    let (forest, _, expression_handles, _, _) = build_multi_page_forest();
    let dense = forest.dense_index();

    let mut side_table: DenseSideTable<Option<u64>> =
        DenseSideTable::from_index_default(&dense.expressions);
    assert_eq!(side_table.len(), expression_handles.len());
    assert!(!side_table.is_empty());

    for (slot_index, &handle) in expression_handles.iter().enumerate() {
        assert_eq!(side_table.get(&dense.expressions, handle), Some(&None));
        let payload = (slot_index as u64 + 1) * 100;
        assert!(side_table.set(&dense.expressions, handle, Some(payload)));
    }

    for (slot_index, &handle) in expression_handles.iter().enumerate() {
        let expected = Some((slot_index as u64 + 1) * 100);
        assert_eq!(side_table.get(&dense.expressions, handle), Some(&expected));
        assert_eq!(side_table.get_slot(slot_index), Some(&expected));
    }

    // Mutate in place via get_mut.
    if let Some(entry) = side_table.get_mut(&dense.expressions, expression_handles[2]) {
        *entry = Some(999);
    }
    assert_eq!(
        side_table.get(&dense.expressions, expression_handles[2]),
        Some(&Some(999))
    );

    // Out-of-bounds / invalid handles fail cleanly without panicking.
    assert!(!side_table.set(&dense.expressions, ExpressionHandle::invalid(), Some(1)));
    assert_eq!(
        side_table.get(&dense.expressions, ExpressionHandle::invalid()),
        None
    );
    assert!(!side_table.set_slot(expression_handles.len(), Some(1)));
    assert_eq!(side_table.get_slot(expression_handles.len()), None);
}

#[test]
fn dense_sentinel_table_enforces_zero_as_none_and_encoded_indices() {
    let (forest, _, _, statement_handles, type_reference_handles) = build_multi_page_forest();
    let dense = forest.dense_index();

    let mut sentinel = DenseSentinelTable::from_index(&dense.statements);
    assert_eq!(sentinel.len(), statement_handles.len());
    assert!(
        sentinel
            .as_slice()
            .iter()
            .all(|&entry| entry == DenseSentinelTable::NONE)
    );

    // All slots start absent.
    for &handle in &statement_handles {
        assert!(!sentinel.is_present(&dense.statements, handle));
        assert_eq!(sentinel.get_raw(&dense.statements, handle), None);
        assert_eq!(sentinel.get_encoded_index(&dense.statements, handle), None);
    }

    // Encoded index 0 is stored as raw 1 (distinct from NONE = 0).
    assert!(sentinel.set_encoded_index(&dense.statements, statement_handles[0], 0));
    assert!(sentinel.is_present(&dense.statements, statement_handles[0]));
    assert_eq!(
        sentinel.get_raw(&dense.statements, statement_handles[0]),
        Some(1)
    );
    assert_eq!(
        sentinel.get_encoded_index(&dense.statements, statement_handles[0]),
        Some(0)
    );

    // Raw nonzero tag round-trips and clears back to NONE.
    assert!(sentinel.set_raw(&dense.statements, statement_handles[2], 42));
    assert_eq!(
        sentinel.get_raw(&dense.statements, statement_handles[2]),
        Some(42)
    );
    assert!(sentinel.clear(&dense.statements, statement_handles[2]));
    assert!(!sentinel.is_present(&dense.statements, statement_handles[2]));
    assert_eq!(
        sentinel.get_raw(&dense.statements, statement_handles[2]),
        None
    );

    // Unindexed handles return false/None cleanly.
    assert!(!sentinel.set_raw(&dense.statements, StatementHandle::invalid(), 7));
    assert_eq!(
        sentinel.get_raw(&dense.statements, StatementHandle::invalid()),
        None
    );

    // Pre-sizing directly from SyntaxTableCounts works identically.
    let counts = forest.table_counts();
    let mut type_sentinel = DenseSentinelTable::new(counts.type_reference_count);
    for (index, &handle) in type_reference_handles.iter().enumerate() {
        assert!(type_sentinel.set_encoded_index(&dense.type_references, handle, index as u32));
    }
    for (index, &handle) in type_reference_handles.iter().enumerate() {
        assert_eq!(
            type_sentinel.get_encoded_index(&dense.type_references, handle),
            Some(index as u32)
        );
    }
}

#[test]
#[should_panic(expected = "DenseSentinelTable::set_raw_slot requires a nonzero value")]
fn dense_sentinel_table_rejects_zero_in_set_raw() {
    let mut sentinel = DenseSentinelTable::new(2);
    sentinel.set_raw_slot(0, DenseSentinelTable::NONE);
}
