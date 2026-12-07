use super::*;
use crate::source_state::callable_values::RuntimeCallBinding;
use crate::source_state::expression::{ExpressionNode, TableCallExpression};
use crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError;
use crate::source_state::type_identity::package_policy_reading_tests::fixture::Fixture;
use crate::source_state::types::TypeReferenceNode;

#[test]
fn callable_labels_keep_selection_identity_and_refuse_unresolved_children() {
    let mut fixture = Fixture::new();
    let expression = fixture.machine_value();
    let ExpressionNode::MachineValue(value) = fixture
        .program
        .expression_table
        .expression(expression)
        .clone()
    else {
        panic!("fixture must retain a machine selection");
    };
    let expected = fixture
        .program
        .runtime_machine_value_identity(&value, &[])
        .unwrap();
    assert_eq!(
        fixture
            .program
            .try_render_proof_expression(expression, ProofSubstitutions::None,),
        Ok(expected)
    );
    let amount = fixture.integer(9);
    assert_eq!(
        fixture
            .program
            .try_render_proof_expression(amount, ProofSubstitutions::None,),
        Ok(fixture.program.expression_table.display_name(amount))
    );

    let TypeReferenceNode::Callable { contract } = *fixture
        .program
        .type_reference_table
        .type_reference(value.type_reference)
    else {
        panic!("fixture must retain its exact callable contract");
    };
    let mut unresolved = value;
    unresolved.selected.symbol = SymbolHandle::invalid();
    let unresolved = fixture.expression(ExpressionNode::MachineValue(unresolved));
    let call = fixture.expression(ExpressionNode::Call(Box::new(TableCallExpression {
        runtime_call: Some(RuntimeCallBinding {
            callee: unresolved,
            contract,
        }),
        ..Default::default()
    })));
    let error = RuntimeCallableIdentityError::UnresolvedSymbol;
    assert_eq!(
        fixture
            .program
            .try_render_proof_expression(call, ProofSubstitutions::None,),
        Err(error)
    );
    let arguments = fixture
        .program
        .expression_table
        .insert_expression_handles([call]);
    let application = PropositionApplication {
        proposition: SymbolHandle::invalid(),
        name: Identifier::generated("invalid_selection"),
        binder_arguments: Box::new([]),
        arguments,
    };
    let supplied_arguments = ["caller supplied label".to_owned()];
    for labels in [
        None,
        Some(PropositionLabels {
            binder_labels: &[],
            argument_labels: &supplied_arguments,
        }),
    ] {
        assert_eq!(
            fixture
                .program
                .try_normalize_proposition_application(&application, labels,),
            Err(error)
        );
        assert_eq!(
            fixture
                .program
                .try_normalize_nominal_proposition_application(&application, labels,),
            Err(error)
        );
    }
    assert!(
        fixture
            .program
            .normalize_proposition_application(&application, None)
            .is_none()
    );
}

#[test]
fn type_reference_mentions_any_handles_overflow_shadowing_and_large_queries() {
    use crate::source_state::TypedTrees;
    use crate::source_state::callable_values::RuntimeCallableContract;
    use crate::source_state::data::TypeParameter;
    use crate::source_state::signature::StateSignature;

    let mut symbols = crate::source_symbols::SymbolTableBuilder::new();
    let root = symbols.insert_root(
        symbols::SymbolKind::Root,
        symbols::SymbolNameRef::Static("root"),
    );
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..TypedTrees::default()
    };
    let created = program.symbols.insert_generated_children(
        root,
        [
            (symbols::SymbolKind::TypeParameter, "A"),
            (symbols::SymbolKind::TypeParameter, "B"),
            (symbols::SymbolKind::TypeParameter, "Other"),
        ],
    );
    let sym_a = created.handle_at(0);
    let sym_b = created.handle_at(1);
    let sym_other = created.handle_at(2);

    // Build a deep chain of > SMALL_VISITED_LIMIT slices wrapping Named(sym_a).
    let mut deep = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: sym_a,
            name: Identifier::generated("A"),
        });
    for _ in 0..20 {
        deep = program
            .type_reference_table
            .insert(TypeReferenceNode::Slice { element_type: deep });
    }

    assert!(!program.type_reference_mentions_any(deep, &[]));
    assert!(program.type_reference_mentions_any(deep, &[sym_a]));
    assert!(program.type_reference_mentions_any(deep, &[sym_other, sym_a, sym_a]));
    assert!(!program.type_reference_mentions_any(deep, &[sym_b, sym_other]));

    // Build a callable contract whose own type parameter shadows `sym_a` in its return type.
    let binder = program
        .tables
        .data_type_parameters
        .insert_many([TypeParameter {
            symbol: sym_a,
            name: Identifier::generated("A"),
            ..Default::default()
        }]);
    let shadowed_contract = program
        .runtime_callable_contracts
        .insert(RuntimeCallableContract {
            signature: StateSignature {
                type_parameters: binder,
                return_type: deep,
                ..Default::default()
            },
            ..Default::default()
        });
    let shadowed_callable = program
        .type_reference_table
        .insert(TypeReferenceNode::Callable {
            contract: shadowed_contract,
        });
    assert!(!program.type_reference_mentions_any(shadowed_callable, &[sym_a]));

    // Generic<Other, shadowed_callable, deep>: sym_a is shadowed inside the first argument
    // but free in the second argument after leaving the callable's lexical scope.
    let args = program
        .type_reference_table
        .insert_type_reference_handles([shadowed_callable, deep]);
    let combined = program
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: sym_other,
            base_name: Identifier::generated("Other"),
            lifetime_arguments: Vec::new(),
            arguments: args,
        });
    assert!(program.type_reference_mentions_any(combined, &[sym_a]));

    // Exercise the > 64 symbols fallback (`LargeFreeInputMentions`).
    let extra_names: Vec<String> = (0..70).map(|i| format!("Extra{i}")).collect();
    let extras = program.symbols.insert_generated_children(
        sym_other,
        extra_names
            .iter()
            .map(|name| (symbols::SymbolKind::TypeParameter, name.as_str())),
    );
    let mut large_absent: Vec<SymbolHandle> = extras.handles().collect();
    assert!(!program.type_reference_mentions_any(shadowed_callable, &large_absent));
    large_absent.push(sym_a);
    assert!(!program.type_reference_mentions_any(shadowed_callable, &large_absent));
    assert!(program.type_reference_mentions_any(combined, &large_absent));
}
