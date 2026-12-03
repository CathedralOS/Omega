use super::*;

#[derive(Default)]
struct Symbols(Vec<SymbolHandle>);
impl Extend<SymbolHandle> for Symbols {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.0.extend(symbols);
    }
}
impl TypedReferences for Symbols {
    fn type_reference(&mut self, _: TypeReferenceHandle) -> bool {
        // This control isolates the cast's nominal entry. The carrier
        // has its separate, unchanged type-dependency traversal.
        false
    }
}

#[test]
fn absent_cast_domains_are_not_dependencies_but_malformed_nominal_inputs_remain_owed() {
    use crate::source_state::expression::TableCastExpression;
    let mut builder = crate::source_symbols::SymbolTableBuilder::default();
    let root = builder.insert_root(
        symbols::SymbolKind::Root,
        symbols::SymbolNameRef::Static("root"),
    );
    let roots = builder.insert_children(
        root,
        crate::source_symbols::builtin_type_symbols()
            .into_iter()
            .chain([(
                symbols::SymbolKind::Domain,
                symbols::SymbolNameRef::Static("Tagged"),
            )]),
    );
    let scalar = roots.handle_at(symbols::BuiltinTypeAtom::U64.ordinal() as u32);
    let nominal = roots.handle_at(symbols::BuiltinTypeAtom::ALL.len() as u32);
    let mut program = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let value = program.expression_table.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(1),
    ));
    let carrier = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: scalar,
            name: crate::source_state::name::Identifier::generated("u64"),
        });
    let mut cast = TableCastExpression {
        value,
        target_type: carrier,
        operand_type: Default::default(),
        recast_storage_type: Default::default(),
        result_type: carrier,
        target_label: Default::default(),
        domain: numerics::arithmetic::ArithmeticDomain::Wrapping,
        semantic_domain: Default::default(),
        semantic_domain_arguments: Default::default(),
        semantic_domain_symbol: SymbolHandle::invalid(),
        semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
        form: language_core::cast_form::CastForm::Value,
    };
    let expression = program.expression_table.insert(ExpressionNode::Cast(cast));
    let observed = |program: &TypedTrees| {
        let mut symbols = Symbols::default();
        visit_expression(program, &mut symbols, expression);
        symbols.0
    };
    assert!(observed(&program).is_empty());
    cast.domain = numerics::arithmetic::ArithmeticDomain::Exact;
    *program.expression_table.expression_mut(expression) = ExpressionNode::Cast(cast);
    assert!(observed(&program).is_empty());
    for symbol in [nominal, SymbolHandle::from_parts(0, 1)] {
        cast.semantic_domain_symbol = symbol;
        *program.expression_table.expression_mut(expression) = ExpressionNode::Cast(cast);
        assert_eq!(observed(&program), vec![symbol]);
    }
    cast.semantic_domain_symbol = SymbolHandle::invalid();
    cast.semantic_domain_arguments = program
        .type_reference_table
        .insert_type_reference_handles([carrier]);
    *program.expression_table.expression_mut(expression) = ExpressionNode::Cast(cast);
    assert_eq!(observed(&program), vec![SymbolHandle::invalid()]);
}
