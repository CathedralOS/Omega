use super::{ScopedOccurrences, SymbolHandle, TypeReferenceHandle, TypeReferenceNode};

#[test]
fn owners_keep_first_visit_order_refuse_repeats_and_match_the_exact_handle() {
    let first = SymbolHandle::from_parts(1, 1);
    let second = SymbolHandle::from_parts(2, 1);
    let third = SymbolHandle::from_parts(3, 1);
    let shared = TypeReferenceHandle::from_parts(4, 1);
    let reused_slot = TypeReferenceHandle::from_parts(4, 2);
    let other = TypeReferenceHandle::from_parts(9, 1);
    let mut seen = ScopedOccurrences::<TypeReferenceNode>::default();
    assert!(seen.insert(second, shared));
    assert!(seen.insert(first, shared));
    assert!(seen.insert(third, reused_slot));
    assert!(seen.insert(first, other));
    assert!(!seen.insert(second, shared));
    assert!(!seen.insert(first, other));
    assert!(seen.insert(third, shared));
    assert_eq!(
        seen.owners(shared).collect::<Vec<_>>(),
        [second, first, third]
    );
    assert_eq!(seen.owners(reused_slot).collect::<Vec<_>>(), [third]);
    assert_eq!(seen.owners(other).collect::<Vec<_>>(), [first]);
    let unseen = TypeReferenceHandle::from_parts(40, 1);
    assert_eq!(seen.owners(unseen).count(), 0);
}

#[test]
fn incremental_propagation_matches_fresh_walk_across_attached_edges() {
    use super::{DeclarationSelection, ExpressionNode, TypedTrees, collect_program_operand_owners};
    use crate::source_state::{
        data::{DataDefinition, DataField, DataMember},
        machine::Machine,
        state::State,
        statement::StatementNode,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("holder")),
            (SymbolKind::Machine, SymbolNameRef::Static("bystander")),
            (SymbolKind::Data, SymbolNameRef::Static("Boxed")),
        ],
    );
    let (holder, bystander, data_symbol) = (
        declarations.handle_at(0),
        declarations.handle_at(1),
        declarations.handle_at(2),
    );
    let holder_state = symbols
        .insert_children(
            holder,
            [(SymbolKind::State, SymbolNameRef::Static("entry"))],
        )
        .handle_at(0);
    let bystander_state = symbols
        .insert_children(
            bystander,
            [(SymbolKind::State, SymbolNameRef::Static("entry"))],
        )
        .handle_at(0);
    let field_symbol = symbols
        .insert_children(
            data_symbol,
            [(SymbolKind::Field, SymbolNameRef::Static("size"))],
        )
        .handle_at(0);

    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let literal = program
        .expression_table
        .insert(ExpressionNode::String(b"ab".to_vec().into()));
    let mut holder_machine = Machine {
        symbol: holder,
        ..Default::default()
    };
    let mut entry = State {
        symbol: holder_state,
        ..Default::default()
    };
    program.statement_table.push_statement(
        &mut entry.statement_nodes,
        StatementNode::Expression(literal),
    );
    program.push_machine_state(&mut holder_machine, entry);
    program.push_machine(holder_machine);

    let mut other_machine = Machine {
        symbol: bystander,
        ..Default::default()
    };
    program.push_machine_state(
        &mut other_machine,
        State {
            symbol: bystander_state,
            ..Default::default()
        },
    );
    program.push_machine(other_machine);

    let mut owners = collect_program_operand_owners(&program);
    assert_eq!(
        owners.expression_owners(literal).collect::<Vec<_>>(),
        [holder]
    );

    // Replace the string literal with an array literal carrying a constructed generic type.
    let elem = program.expression_table.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(97),
    ));
    let elems = program.expression_table.insert_expression_handles([elem]);
    *program.expression_table.expression_mut(literal) = ExpressionNode::ArrayLiteral(elems);
    let generic_args = program
        .type_reference_table
        .insert_type_reference_handles([]);
    let applied_type = program
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: data_symbol,
            base_name: crate::source_state::name::Identifier::generated("Boxed"),
            arguments: generic_args,
            lifetime_arguments: Vec::new(),
        });
    program
        .expression_table
        .set_constructed_value_type_reference(literal, applied_type);
    owners.propagate_expressions(&program, [literal]);

    // Attach a DataApplication view whose field embeds a new const expression.
    let first_data = program.tables.data_definitions.len();
    let first_domain = program.applied_domain_applications.iter().len();
    let field_const_expr = program.expression_table.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(2),
    ));
    let field_type = program
        .type_reference_table
        .insert(TypeReferenceNode::ConstExpression(field_const_expr));
    let members = program
        .tables
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: field_symbol,
            name: crate::source_state::name::Identifier::generated("size"),
            type_reference: field_type,
            ..Default::default()
        })]);
    program.retain_data_application_definition(
        applied_type,
        DataDefinition {
            symbol: data_symbol,
            generic_instance: Some(applied_type),
            members,
            ..Default::default()
        },
        true,
    );
    owners.propagate_new_applications(
        &program,
        &DeclarationSelection::all(),
        first_data,
        first_domain,
    );

    let fresh = collect_program_operand_owners(&program);
    for expr in [literal, elem, field_const_expr] {
        assert_eq!(
            owners.expression_owners(expr).collect::<Vec<_>>(),
            fresh.expression_owners(expr).collect::<Vec<_>>(),
            "expression {expr:?} owners must match fresh walk",
        );
    }
    for ty in [applied_type, field_type] {
        assert_eq!(
            owners.type_owners(ty).collect::<Vec<_>>(),
            fresh.type_owners(ty).collect::<Vec<_>>(),
            "type {ty:?} owners must match fresh walk",
        );
    }
    assert_eq!(owners.expression_owners(elem).collect::<Vec<_>>(), [holder]);
    assert_eq!(
        owners
            .expression_owners(field_const_expr)
            .collect::<Vec<_>>(),
        [holder]
    );
}
