// Unit tests for `ResolvedSideTable` dense sentinel bindings, sparse index
// rehashing and decoding, product path resolution, and refusal state transitions.

use super::{
    BuildCall, CallRoute, CallRouteKind, FileAliasEntry, MachineOverloadEntry, ResolveRefusal,
    ResolveRefusalKind, ResolvedSideTable, ResolvedSyntaxProgram, SymbolId,
};
use arena::Handle;
use language_core::build_operations::BuildOperation;
use numeric_literals::IntegerLiteral;
use source_text::{SourceId, SourceSpan, Span};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{Item, ItemHandle, UseItem};
use syntax_trees::statement::{StatementHandle, StatementNode};
use syntax_trees::types::TypeReferenceHandle;

#[test]
fn build_call_export_mathematics_maps_to_mathematics_export_operation() {
    assert_eq!(
        BuildCall::from_member("export_mathematics"),
        Some(BuildCall::ExportMathematics)
    );
    assert_eq!(
        BuildCall::ExportMathematics.selection(),
        Some(BuildOperation::MathematicsExport)
    );
    assert_eq!(BuildCall::from_member("export_mathematics_extra"), None);
}

#[test]
fn product_operands_preserve_importer_and_reject_shadowing_aliases() {
    let mut table = ResolvedSideTable::default();
    for (importer, target) in [(1, 2), (3, 4)] {
        table
            .product_aliases
            .push((SourceId(importer), "clock".into(), SourceId(target)));
    }
    let path = "|clock|::Clock::now";
    let (owner, method) = table
        .product_path(SourceId(1), path)
        .unwrap()
        .member()
        .unwrap();
    assert_eq!(method, "now");
    assert!(owner.names(SourceId(2), "Clock"));
    assert!(!owner.names(SourceId(4), "Clock"));
    assert!(!owner.names(SourceId(2), "FakeClock"));
    assert!(table.product_path(SourceId(9), path).is_none());
    table
        .product_aliases
        .push((SourceId(1), "clock".into(), SourceId(4)));
    assert!(table.product_path(SourceId(1), path).is_none());
}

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
    let expression_one = forest
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let expression_two = forest.expressions.insert(ExpressionNode::Boolean(true));
    expressions.push(expression_one);
    expressions.push(expression_two);
    statements.push(
        forest
            .statements
            .insert(StatementNode::Expression(expression_one)),
    );

    // Page 3 (with gap at generation 2): all four arenas populated.
    let mut adopted = SyntaxTrees::new_with_generation(SourceId(20), 3);
    items.push(adopted.push_root_item(Item::Use(UseItem::default())));
    let expression_three = adopted
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(3)));
    let expression_four = adopted.expressions.insert(ExpressionNode::Boolean(false));
    expressions.push(expression_three);
    expressions.push(expression_four);
    statements.push(
        adopted
            .statements
            .insert(StatementNode::Expression(expression_three)),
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
    let foreign_expression: ExpressionHandle = Handle::from_parts(1, 2);
    assert!(!program.bind_expression_symbol(ExpressionHandle::invalid(), SymbolId::ROOT));
    assert!(!program.bind_expression_symbol(foreign_expression, SymbolId::ROOT));
    assert_eq!(program.expression_symbol(ExpressionHandle::invalid()), None);
    assert_eq!(program.expression_symbol(foreign_expression), None);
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
fn forwarded_conformance_requires_both_resolved_symbols() {
    use super::StaticDescriptor;

    let mut table = ResolvedSideTable::default();
    let implementation = SymbolId::from_zero_based(7);
    let required = SymbolId::from_zero_based(8);
    let other = SymbolId::from_zero_based(9);
    let span = |file| SourceSpan::new(SourceId(file), Span::new(4, 12));
    assert!(table.bind_static_descriptor(span(1), StaticDescriptor::Data(implementation)));
    assert!(table.bind_static_descriptor(span(2), StaticDescriptor::Machine(implementation)));
    assert!(table.bind_static_descriptor(
        span(3),
        StaticDescriptor::Conformance {
            symbol: implementation,
            implemented_trait: None,
        },
    ));
    assert!(!table.has_static_conformance(implementation, required));
    assert!(table.bind_static_descriptor(
        span(4),
        StaticDescriptor::Conformance {
            symbol: implementation,
            implemented_trait: Some(required),
        },
    ));
    assert!(table.has_static_conformance(implementation, required));
    assert!(!table.has_static_conformance(implementation, other));
    assert!(!table.has_static_conformance(other, required));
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
        type_lookup: None,
    };
    table.record_refusal(refusal);
    assert!(!table.is_ok());
    assert_eq!(table.refusals(), &[refusal]);
}

#[test]
fn sparse_resolved_indices_rehash_overwrite_and_rebuild_on_decode() {
    let mut table = ResolvedSideTable::default();
    let group = SymbolId::from_zero_based(999);
    for idx in (1..=120u32).rev() {
        let src = SourceId((idx as usize) * 100);
        table.record_file_alias(FileAliasEntry {
            importer_source: src,
            alias_name: idx,
            target_scope: SymbolId::from_zero_based(idx as usize),
            same_instance: idx % 2 == 0,
        });
        let symbol = SymbolId::from_zero_based(idx as usize);
        table.record_machine_overload(MachineOverloadEntry {
            machine_symbol: symbol,
            free: true,
            group,
            first_parameter_slot: idx,
        });
    }
    assert_eq!(table.file_aliases.len(), 120);
    assert_eq!(table.machine_overloads.len(), 120);

    // Overwrite existing entries without growing backing vectors.
    let updated_alias = FileAliasEntry {
        importer_source: SourceId(4200),
        alias_name: 42,
        target_scope: SymbolId::from_zero_based(777),
        same_instance: true,
    };
    table.record_file_alias(updated_alias);
    let sym42 = SymbolId::from_zero_based(42);
    let updated_overload = MachineOverloadEntry {
        machine_symbol: sym42,
        free: false,
        group,
        first_parameter_slot: 888,
    };
    table.record_machine_overload(updated_overload);
    assert_eq!(table.file_aliases.len(), 120);
    assert_eq!(table.machine_overloads.len(), 120);
    assert_eq!(table.file_alias(SourceId(4200), 42), Some(updated_alias));
    assert_eq!(table.file_alias(SourceId(4200), 43), None);
    assert_eq!(table.machine_overload(sym42), Some(updated_overload));

    let span = SourceSpan {
        source_id: SourceId(7),
        span: Span { start: 1, end: 3 },
    };
    table.bind_parameter_symbol(span, sym42);
    table.bind_parameter_symbol(span, group);
    let bytes = record_storage::encode(&table, Default::default()).unwrap();
    let mut decoded: ResolvedSideTable =
        record_storage::decode(&bytes, Default::default()).unwrap();
    assert_eq!(decoded, table);
    assert_eq!(decoded.file_alias(SourceId(4200), 42), Some(updated_alias));
    assert_eq!(decoded.machine_overload(sym42), Some(updated_overload));
    assert_eq!(decoded.parameter_symbol(span), Some(sym42));
    assert_eq!(
        decoded.find_parameter_symbol_matching(span, |symbol| symbol == group),
        Some(group)
    );
    decoded.record_file_alias(updated_alias);
    assert_eq!(decoded.file_aliases.len(), 120);
    decoded.file_aliases.buckets.clear();
    decoded.parameter_symbols.buckets.clear();
    assert_eq!(decoded.file_alias(SourceId(4200), 42), None);
    assert_eq!(decoded.find_parameter_symbol_matching(span, |_| true), None);
}

#[test]
fn decoded_call_routes_rebuild_positions_and_refuse_duplicate_slots() {
    use super::{CallRouteEntry, CallRoutes};
    use record_storage::{decode, encode};
    let entry = CallRouteEntry {
        expression_slot: 17,
        route: CallRoute::default(),
    };
    let bytes = encode(&vec![entry], Default::default()).unwrap();
    let routes: CallRoutes = decode(&bytes, Default::default()).unwrap();
    assert_eq!(routes.lookup(17), Some(&entry));
    assert_eq!(routes.lookup(0), None);
    let bytes = encode(&vec![entry, entry], Default::default()).unwrap();
    assert!(decode::<CallRoutes>(&bytes, Default::default()).is_err());
}

#[test]
fn symbol_root_items_reverse_index_distinguishes_unique_ambiguous_and_use_items() {
    use super::RootItemLookup;
    let mut ast = SyntaxTrees::new(SourceId(1));
    let _ = ast.push_root_item(Item::Use(UseItem::default()));
    let _ = ast.push_root_item(Item::Machine(syntax_trees::item::Machine::default()));
    let _ = ast.push_root_item(Item::Machine(syntax_trees::item::Machine::default()));
    let mut program = ResolvedSyntaxProgram::from_syntax_trees(ast);
    let items: Vec<_> = program.ast.root_item_handles().to_vec();
    assert_eq!(items.len(), 3);
    let use_sym = SymbolId::new(10).unwrap();
    let alpha_sym = SymbolId::new(11).unwrap();
    let shared_sym = SymbolId::new(12).unwrap();

    // `Item::Use` shares a module scope symbol and must not pollute declaration lookup.
    assert!(program.bind_item_symbol(items[0], use_sym));
    assert!(program.bind_item_symbol(items[1], alpha_sym));
    assert!(program.bind_item_symbol(items[2], shared_sym));
    program
        .side_table
        .rebuild_symbol_root_items(&program.ast, &program.dense_index);

    assert_eq!(
        program
            .side_table
            .lookup_root_item_for_symbol(&program.ast, use_sym),
        RootItemLookup::Absent
    );
    assert!(!program.has_root_item_for_symbol(use_sym));
    assert_eq!(program.unique_item_for_symbol(alpha_sym), Some(items[1]));
    assert!(program.has_root_item_for_symbol(alpha_sym));
    assert_eq!(program.unique_item_for_symbol(shared_sym), Some(items[2]));

    // Rebinding both machines to one symbol must fail closed as Ambiguous.
    assert!(program.bind_item_symbol(items[1], shared_sym));
    program
        .side_table
        .rebuild_symbol_root_items(&program.ast, &program.dense_index);
    assert_eq!(
        program
            .side_table
            .lookup_root_item_for_symbol(&program.ast, shared_sym),
        RootItemLookup::Ambiguous
    );
    assert_eq!(program.unique_item_for_symbol(shared_sym), None);
    assert!(program.has_root_item_for_symbol(shared_sym));

    // Conformance member location returns both owner symbol and member ordinal.
    let conf_owner = SymbolId::new(20).unwrap();
    let conf_member = SymbolId::new(21).unwrap();
    program
        .side_table
        .bind_conformance_member(conf_owner, 3, conf_member);
    assert_eq!(
        program.side_table.conformance_member_location(conf_member),
        Some((conf_owner, 3))
    );
    assert_eq!(
        program.side_table.conformance_member_location(alpha_sym),
        None
    );
}
