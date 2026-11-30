use crate::declaration_selection::{
    AuthoredDeclarationSelectionKind as Kind, AuthoredDeclarationSelectionLateBinding as Late,
    AuthoredDeclarationSelectionTarget as Target,
};
use crate::source_resolved::expression::{BinaryOperator, ExpressionNode};

#[test]
fn scalar_transition_comparisons_retain_the_pattern_source_question() {
    let text =
        "machine choose(value: u64 in Trapping) -> u8 { transition value { 0 -> (7), _ -> (0) } }";
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add("patterns/scalar.omg".into(), text.into())
        .source_id;
    let tokens = crate::resolution::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let syntax =
        crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    let program = crate::resolution::resolve(crate::resolution::ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .unwrap();
    let expressions = &program.tables.bodies.expressions;
    let comparisons = program
        .machines
        .iter()
        .flat_map(|machine| program.machine_state_handles(machine.states))
        .flat_map(|state| {
            program.construction_statements(
                program.machine_state(*state).construction_statement_span(),
            )
        })
        .filter_map(|statement| {
            use crate::source_resolved::statement::{Statement, TransitionGuard};
            let Statement::Transition(transition) = statement else {
                return None;
            };
            let TransitionGuard::When(handle) = transition.guard else {
                return None;
            };
            let ExpressionNode::Binary(binary) = expressions.expression(handle) else {
                return None;
            };
            (binary.operator == BinaryOperator::Equal).then_some((handle, binary))
        })
        .collect::<Vec<_>>();
    assert!(!comparisons.is_empty(), "the scalar arm compares its value");
    for (handle, binary) in comparisons {
        let span = expressions.source_span(handle);
        assert_eq!(span, expressions.source_span(binary.right));
        assert_eq!(&text[span.span.start..span.span.end], "0");
        assert!(expressions.authored_expression_exposure(handle).is_some());
        let occurrences = expressions
            .authored_selection_occurrences(handle)
            .collect::<Vec<_>>();
        let [occurrence] = occurrences.as_slice() else {
            panic!("each scalar comparison has one ordinary operator question: {occurrences:?}")
        };
        let selected = program
            .authored_declaration_selections()
            .get(*occurrence)
            .unwrap();
        assert_eq!(selected.kind(), Kind::Operator);
        assert_eq!(selected.source_span(), span);
        assert_eq!(selected.target(), Target::LateBound(Late::CheckedOperator));
    }
}
