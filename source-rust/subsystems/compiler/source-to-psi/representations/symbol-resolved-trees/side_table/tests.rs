use super::{
    CallRoute, CallRouteKind, FileAliasEntry, MachineOverloadEntry, ResolveRefusal,
    ResolveRefusalKind, ResolvedSideTable, ResolvedSyntaxProgram, SymbolId,
};
use arena::Handle;
use numeric_literals::IntegerLiteral;
use source_text::{SourceId, SourceSpan, Span};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{Item, ItemHandle, UseItem};
use syntax_trees::statement::{StatementHandle, StatementNode};
use syntax_trees::types::TypeReferenceHandle;

fn build_multi_page_syntax_trees() -> (
    SyntaxTrees,
    Vec<ItemHandle>,
    Vec<ExpressionHandle>,
    Vec<StatementHandle>,
    Vec<TypeReferenceHandle>,
) {
    let mut forest = SyntaxTrees::new_with_generation(SourceId(10), 1);
    let mut items = Vec::new();
    let mut expressions = Vec::new();
    let mut statements = Vec::new();
    let mut type_references = Vec::new();

    // Page 1: items, expressions, statements.
    items.push(forest.push_root_item(Item::Use(UseItem::default())));
    let expr_one = forest
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let expr_two = forest.expressions.insert(ExpressionNode::Boolean(true));
    expressions.push(expr_one);
    expressions.push(expr_two);
    statements.push(
        forest
            .statements
            .insert(StatementNode::Expression(expr_one)),
    );

    // Page 3 (with gap at generation 2): all four arenas populated.
    let mut adopted = SyntaxTrees::new_with_generation(SourceId(20), 3);
    items.push(adopted.push_root_item(Item::Use(UseItem::default())));
    let expr_three = adopted
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(3)));
    let expr_four = adopted.expressions.insert(ExpressionNode::Boolean(false));
    expressions.push(expr_three);
    expressions.push(expr_four);
    statements.push(
        adopted
            .statements
            .insert(StatementNode::Expression(expr_three)),
    );
    type_references.push(adopted.type_references.insert_unit());
    type_references.push(
        adopted
            .type_references
            .insert_named(Identifier::generated("Packet")),
    );

    forest.adopt_page(adopted);
    (forest, items, expressions, statements, type_references)
}

#[test]
fn resolved_syntax_program_moves_syntax_trees_zero_copy_and_presizes_tables() {
    let (forest, items, expressions, statements, type_references) = build_multi_page_syntax_trees();
    let expected_counts = forest.table_counts();
    let program = ResolvedSyntaxProgram::from_syntax_trees(forest);

    assert!(program.is_ok());
    assert_eq!(program.ast.table_counts(), expected_counts);
    assert_eq!(program.dense_index.table_counts(), expected_counts);
    assert_eq!(program.side_table.item_syms.len(), items.len());
    assert_eq!(program.side_table.expr_syms.len(), expressions.len());
    assert_eq!(program.side_table.local_syms.len(), statements.len());
    assert_eq!(program.side_table.type_syms.len(), type_references.len());

    // All dense sentinel slots start at 0 = NONE (unbound).
    for &item in &items {
        assert_eq!(program.item_symbol(item), None);
    }
    for &expression in &expressions {
        assert_eq!(program.expression_symbol(expression), None);
    }
    for &statement in &statements {
        assert_eq!(program.local_symbol(statement), None);
    }
    for &type_reference in &type_references {
        assert_eq!(program.type_symbol(type_reference), None);
    }
}

#[test]
fn dense_symbol_bindings_roundtrip_across_multi_page_handles_and_reject_invalid() {
    let (forest, items, expressions, statements, type_references) = build_multi_page_syntax_trees();
    let mut program = ResolvedSyntaxProgram::from_syntax_trees(forest);

    assert_eq!(SymbolId::new(SymbolId::NONE), None);
    assert_eq!(SymbolId::ROOT.raw(), 1);
    assert_eq!(SymbolId::ROOT.zero_based_index(), 0);
    assert_eq!(SymbolId::from_zero_based(4).raw(), 5);

    for (offset, &item) in items.iter().enumerate() {
        let symbol = SymbolId::from_zero_based(10 + offset);
        assert!(program.bind_item_symbol(item, symbol));
        assert_eq!(program.item_symbol(item), Some(symbol));
    }
    for (offset, &expression) in expressions.iter().enumerate() {
        let symbol = SymbolId::from_zero_based(20 + offset);
        assert!(program.bind_expression_symbol(expression, symbol));
        assert_eq!(program.expression_symbol(expression), Some(symbol));
    }
    for (offset, &statement) in statements.iter().enumerate() {
        let symbol = SymbolId::from_zero_based(30 + offset);
        assert!(program.bind_local_symbol(statement, symbol));
        assert_eq!(program.local_symbol(statement), Some(symbol));
    }
    for (offset, &type_reference) in type_references.iter().enumerate() {
        let symbol = SymbolId::from_zero_based(40 + offset);
        assert!(program.bind_type_symbol(type_reference, symbol));
        assert_eq!(program.type_symbol(type_reference), Some(symbol));
    }

    // Invalid and unindexed-generation handles fail closed without mutating storage.
    let foreign_expr: ExpressionHandle = Handle::from_parts(1, 2);
    assert!(!program.bind_expression_symbol(ExpressionHandle::invalid(), SymbolId::ROOT));
    assert!(!program.bind_expression_symbol(foreign_expr, SymbolId::ROOT));
    assert_eq!(program.expression_symbol(ExpressionHandle::invalid()), None);
    assert_eq!(program.expression_symbol(foreign_expr), None);
    assert!(!program.bind_item_symbol(ItemHandle::invalid(), SymbolId::ROOT));
    assert!(!program.bind_type_symbol(TypeReferenceHandle::invalid(), SymbolId::ROOT));
    assert!(!program.bind_local_symbol(StatementHandle::invalid(), SymbolId::ROOT));
}

#[test]
fn sparse_sorted_tables_support_out_of_order_inserts_updates_and_binary_search() {
    let (forest, _, expressions, _, _) = build_multi_page_syntax_trees();
    let mut program = ResolvedSyntaxProgram::from_syntax_trees(forest);

    // Insert call routes out of dense slot order (page 3 before page 1).
    let product_route = CallRoute {
        kind: CallRouteKind::Product,
        operation: 7,
    };
    let public_route = CallRoute {
        kind: CallRouteKind::PublicOnly,
        operation: 0,
    };
    let root_route = CallRoute {
        kind: CallRouteKind::RootDescription,
        operation: 3,
    };
    assert!(product_route.is_selection());
    assert!(!public_route.is_selection());
    assert!(root_route.is_selection());

    assert!(program.record_call_route(expressions[3], product_route));
    assert!(program.record_call_route(expressions[0], public_route));
    assert!(program.record_call_route(expressions[2], root_route));
    // Update an existing slot in place.
    let updated_route = CallRoute {
        kind: CallRouteKind::RootPath,
        operation: 9,
    };
    assert!(program.record_call_route(expressions[2], updated_route));
    assert_eq!(program.side_table.call_routes.len(), 3);

    assert_eq!(
        program.call_route_for_expression(expressions[0]),
        Some(public_route)
    );
    assert_eq!(program.call_route_for_expression(expressions[1]), None);
    assert_eq!(
        program.call_route_for_expression(expressions[2]),
        Some(updated_route)
    );
    assert_eq!(
        program.call_route_for_expression(expressions[3]),
        Some(product_route)
    );
    assert!(!program.record_call_route(ExpressionHandle::invalid(), public_route));

    // File aliases inserted out of order stay sorted by (importer_source, alias_name).
    let alias_b = FileAliasEntry {
        importer_source: SourceId(20),
        alias_name: 5,
        target_scope: SymbolId::from_zero_based(100),
        same_instance: false,
    };
    let alias_a = FileAliasEntry {
        importer_source: SourceId(10),
        alias_name: 9,
        target_scope: SymbolId::from_zero_based(101),
        same_instance: true,
    };
    let alias_c = FileAliasEntry {
        importer_source: SourceId(10),
        alias_name: 2,
        target_scope: SymbolId::from_zero_based(102),
        same_instance: false,
    };
    program.side_table.record_file_alias(alias_b);
    program.side_table.record_file_alias(alias_a);
    program.side_table.record_file_alias(alias_c);

    assert_eq!(
        program.side_table.file_alias(SourceId(10), 2),
        Some(alias_c)
    );
    assert_eq!(
        program.side_table.file_alias(SourceId(10), 9),
        Some(alias_a)
    );
    assert_eq!(
        program.side_table.file_alias(SourceId(20), 5),
        Some(alias_b)
    );
    assert_eq!(program.side_table.file_alias(SourceId(20), 2), None);

    // Machine overloads inserted out of order stay sorted by machine_symbol.
    let second_machine = SymbolId::from_zero_based(50);
    let first_machine = SymbolId::from_zero_based(12);
    let overload_group = SymbolId::from_zero_based(5);
    let entry_second = MachineOverloadEntry {
        machine_symbol: second_machine,
        free: true,
        group: overload_group,
        first_parameter_slot: 8,
    };
    let entry_first = MachineOverloadEntry {
        machine_symbol: first_machine,
        free: true,
        group: overload_group,
        first_parameter_slot: 2,
    };
    program.side_table.record_machine_overload(entry_second);
    program.side_table.record_machine_overload(entry_first);

    assert!(program.side_table.is_overloaded_machine(first_machine));
    assert!(program.side_table.is_overloaded_machine(second_machine));
    assert!(!program.side_table.is_overloaded_machine(SymbolId::ROOT));
    assert_eq!(
        program.side_table.machine_overload(first_machine),
        Some(entry_first)
    );
    assert_eq!(
        program.side_table.machine_overload(second_machine),
        Some(entry_second)
    );
}

#[test]
fn resolve_refusals_transition_side_table_out_of_ok_state() {
    let mut table = ResolvedSideTable::default();
    assert!(table.is_ok());
    assert!(table.refusals().is_empty());

    let refusal = ResolveRefusal {
        kind: ResolveRefusalKind::DuplicateDeclaration,
        span: SourceSpan::new(SourceId(10), Span::new(4, 12)),
        existing_symbol: Some(SymbolId::ROOT),
        related_symbol: Some(SymbolId::from_zero_based(7)),
    };
    table.record_refusal(refusal);
    assert!(!table.is_ok());
    assert_eq!(table.refusals(), &[refusal]);
}

#[test]
fn sparse_flat_indices_handle_rehashes_updates_decode_and_external_mutation() {
    let mut forest = SyntaxTrees::new_with_generation(SourceId(10), 1);
    let mut exprs = Vec::new();
    for i in 0..96i64 {
        exprs.push(
            forest
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(i))),
        );
    }
    let mut program = ResolvedSyntaxProgram::from_syntax_trees(forest);

    // Out-of-order inserts across multiple power-of-two rehashes for all three sparse tables.
    for step in (0..96usize).rev() {
        let route = CallRoute {
            kind: if step % 2 == 0 {
                CallRouteKind::PublicOnly
            } else {
                CallRouteKind::Product
            },
            operation: (step % 251) as u8,
        };
        assert!(program.record_call_route(exprs[step], route));

        let alias = FileAliasEntry {
            importer_source: SourceId((step % 5) + 1),
            alias_name: (step as u32) * 3 + 1,
            target_scope: SymbolId::from_zero_based(step + 10),
            same_instance: step % 2 == 0,
        };
        program.side_table.record_file_alias(alias);

        let machine_sym = SymbolId::from_zero_based(step * 4 + 2);
        program
            .side_table
            .record_machine_overload(MachineOverloadEntry {
                machine_symbol: machine_sym,
                free: step % 3 == 0,
                group: SymbolId::from_zero_based((step % 7) + 1),
                first_parameter_slot: step as u32,
            });
    }

    assert_eq!(program.side_table.call_routes.len(), 96);
    assert_eq!(program.side_table.file_aliases.len(), 96);
    assert_eq!(program.side_table.machine_overloads.len(), 96);

    // In-place updates preserve table lengths and overwrite values.
    let updated_route = CallRoute {
        kind: CallRouteKind::RootPath,
        operation: 255,
    };
    let updated_alias = FileAliasEntry {
        importer_source: SourceId((42 % 5) + 1),
        alias_name: 42 * 3 + 1,
        target_scope: SymbolId::from_zero_based(999),
        same_instance: false,
    };
    let updated_overload = MachineOverloadEntry {
        machine_symbol: SymbolId::from_zero_based(42 * 4 + 2),
        free: false,
        group: SymbolId::from_zero_based(500),
        first_parameter_slot: 777,
    };
    assert!(program.record_call_route(exprs[42], updated_route));
    program.side_table.record_file_alias(updated_alias);
    program.side_table.record_machine_overload(updated_overload);
    assert_eq!(program.side_table.call_routes.len(), 96);
    assert_eq!(program.side_table.file_aliases.len(), 96);
    assert_eq!(program.side_table.machine_overloads.len(), 96);

    for (step, &expr) in exprs.iter().enumerate() {
        if step == 42 {
            assert_eq!(program.call_route_for_expression(expr), Some(updated_route));
            assert_eq!(
                program
                    .side_table
                    .file_alias(SourceId((step % 5) + 1), (step as u32) * 3 + 1),
                Some(updated_alias)
            );
            assert_eq!(
                program
                    .side_table
                    .machine_overload(SymbolId::from_zero_based(step * 4 + 2)),
                Some(updated_overload)
            );
        } else {
            assert_eq!(
                program.call_route_for_expression(expr).map(|r| r.operation),
                Some((step % 251) as u8)
            );
            assert_eq!(
                program
                    .side_table
                    .file_alias(SourceId((step % 5) + 1), (step as u32) * 3 + 1)
                    .map(|a| a.target_scope),
                Some(SymbolId::from_zero_based(step + 10))
            );
            assert_eq!(
                program
                    .side_table
                    .machine_overload(SymbolId::from_zero_based(step * 4 + 2))
                    .map(|m| m.first_parameter_slot),
                Some(step as u32)
            );
        }
    }
    assert_eq!(program.side_table.file_alias(SourceId(99), 1), None);
    assert_eq!(
        program
            .side_table
            .machine_overload(SymbolId::from_zero_based(999_999)),
        None
    );

    // Record-storage roundtrip leaves skipped indices empty; reads fall back and writes heal.
    let limits = record_storage::RecordLimits::default();
    let encoded =
        record_storage::encode(&program.side_table, limits).expect("side table should encode");
    let mut decoded: ResolvedSideTable =
        record_storage::decode(&encoded, limits).expect("side table should decode");
    assert_eq!(decoded, program.side_table);
    assert_eq!(
        decoded.call_route_for_expression(&program.dense_index, exprs[42]),
        Some(updated_route)
    );
    assert_eq!(
        decoded.file_alias(updated_alias.importer_source, updated_alias.alias_name),
        Some(updated_alias)
    );
    assert_eq!(
        decoded.machine_overload(updated_overload.machine_symbol),
        Some(updated_overload)
    );

    // Direct external push falls back cleanly and self-heals on next record_*.
    let manual_alias = FileAliasEntry {
        importer_source: SourceId(77),
        alias_name: 88,
        target_scope: SymbolId::from_zero_based(1234),
        same_instance: true,
    };
    decoded.file_aliases.push(manual_alias);
    assert_eq!(decoded.file_alias(SourceId(77), 88), Some(manual_alias));
    let healed_alias = FileAliasEntry {
        importer_source: SourceId(77),
        alias_name: 89,
        target_scope: SymbolId::from_zero_based(1235),
        same_instance: false,
    };
    decoded.record_file_alias(healed_alias);
    assert_eq!(decoded.file_alias(SourceId(77), 88), Some(manual_alias));
    assert_eq!(decoded.file_alias(SourceId(77), 89), Some(healed_alias));
    assert_eq!(
        decoded.file_alias(updated_alias.importer_source, updated_alias.alias_name),
        Some(updated_alias)
    );
}
