use crate::source_resolved::expression::{ExpressionNode, MatchPattern, TableMatchExpression};
use std::sync::Arc;

fn resolved(text: &str) -> crate::source_resolved::SymbolResolvedTrees {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add_with_metadata(
            "cases/main.omg".into(),
            text.to_owned(),
            "cases".into(),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    crate::resolver::resolve_complete(crate::ResolutionRequest {
        syntax,
        sources: Some(Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .unwrap()
}

fn dispatch(program: &crate::source_resolved::SymbolResolvedTrees) -> TableMatchExpression {
    program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| {
            if let ExpressionNode::Match(dispatch) = node {
                Some(*dispatch)
            } else {
                None
            }
        })
        .expect("one real source match")
}

#[test]
fn bare_cases_keep_the_same_exact_subject_capture_as_empty_braces() {
    let source = "data Choice [copy] { case Left; case Right; }\n\
        machine choose(value: Choice) -> u32 {\n\
            match value { Choice::Left -> 1, Choice::Right -> 2 }\n\
        }";
    for braces in [false, true] {
        let source = if braces {
            source
                .replace("Choice::Left ->", "Choice::Left {} ->")
                .replace("Choice::Right ->", "Choice::Right {} ->")
        } else {
            source.to_owned()
        };
        let program = resolved(&source);
        let matched = dispatch(&program);
        let table = &program.tables.bodies.expressions;
        let &[capture] = table.match_captures(matched) else {
            panic!("one subject")
        };
        assert!(table.match_subject(capture).subject.is_valid());
        for arm in table.match_arms(matched.arms) {
            let [MatchPattern::Destructure(pattern)] = table.match_patterns(arm.patterns) else {
                panic!("case pattern")
            };
            assert!(pattern.fields.is_empty() && !pattern.has_rest);
            assert!(matches!(
                table.expression(pattern.condition),
                ExpressionNode::Boolean(true)
            ));
            let head = table.name_path_node(pattern.head).unwrap();
            assert_eq!(
                program.symbols.get(head.symbol).kind,
                symbols::SymbolKind::Variant
            );
            assert_eq!(
                program
                    .symbols
                    .name(program.symbols.get(head.symbol).parent),
                "Choice"
            );
        }
    }
}

#[test]
fn a_same_named_foreign_case_keeps_its_actual_owner() {
    let program = resolved(
        "data Choice [copy] { case Left; case Right; }\n\
        data Other [copy] { case Left; }\n\
        machine choose(value: Choice) -> u32 {\n\
            match value { Other::Left -> 1, _ -> 2 }\n\
        }",
    );
    let table = &program.tables.bodies.expressions;
    let matched = dispatch(&program);
    let [MatchPattern::Destructure(pattern)] =
        table.match_patterns(table.match_arms(matched.arms)[0].patterns)
    else {
        panic!("selected foreign case")
    };
    let selected = table.name_path_node(pattern.head).unwrap().symbol;
    assert_eq!(
        program.symbols.name(program.symbols.get(selected).parent),
        "Other",
        "normalization must not substitute the subject's same-spelled case"
    );
}

#[test]
fn payload_cases_and_value_calls_are_not_empty_case_patterns() {
    for source in [
        "data Choice [copy] { case Payload(value: u32); }\n\
            machine choose(value: Choice) -> u32 { match value { Choice::Payload -> 1, _ -> 2 } }",
        "data Choice [copy] { case Left; }\n\
            machine candidate() -> Choice { Choice::Left {} }\n\
            machine choose(value: Choice) -> u32 { match value { candidate() -> 1, _ -> 2 } }",
    ] {
        let program = resolved(source);
        let table = &program.tables.bodies.expressions;
        let matched = dispatch(&program);
        assert_eq!(table.match_captures(matched).len(), 1);
        assert!(
            matches!(
                table.match_patterns(table.match_arms(matched.arms)[0].patterns),
                [MatchPattern::Value(_)]
            ),
            "a payload or value computation cannot become an empty case observation"
        );
    }
}

#[test]
fn transparent_alias_cases_select_the_underlying_carrier_case() {
    let source = "data Choice<T [copy]> [copy] { case Some(value: T); case Empty; }\n\
        data Chosen<T [copy]> = Choice<T>;\n\
        machine choose(value: Chosen<u64>) -> u64 {\n\
            match value { Chosen::Some { value as inner } -> inner, Chosen::Empty -> 17u64 }\n\
        }\n\
        machine make() -> Chosen<u64> { Chosen::Empty }\n\
        machine fill() -> Chosen<u64> { Chosen::Some { value: 4u64 } }";
    let program = resolved(source);
    let table = &program.tables.bodies.expressions;
    let choice = program
        .data_definitions
        .iter()
        .find(|definition| definition.name.as_str() == "Choice")
        .expect("carrier")
        .symbol;
    let matched = dispatch(&program);
    for arm in table.match_arms(matched.arms) {
        let [MatchPattern::Destructure(pattern)] = table.match_patterns(arm.patterns) else {
            panic!("case pattern")
        };
        let head = table.name_path_node(pattern.head).unwrap();
        assert_eq!(
            program.symbols.get(head.symbol).kind,
            symbols::SymbolKind::Variant
        );
        assert_eq!(program.symbols.get(head.symbol).parent, choice);
    }
    let literals = table
        .iter_expressions()
        .filter_map(|(_, node)| match node {
            ExpressionNode::StructLiteral(literal) => Some(literal.clone()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert!(literals.len() >= 2, "{literals:?}");
    assert!(
        literals.iter().any(|literal| literal
            .case_name
            .as_ref()
            .is_some_and(|case| case.as_str() == "Empty")),
        "the payload-free value constructs the carrier case"
    );
    for (_, node) in table.iter_expressions() {
        if let ExpressionNode::Membership(membership) = node {
            assert_eq!(membership.case_type_symbol, choice, "{membership:?}");
        }
    }
    for (handle, node) in table.iter_expressions() {
        if matches!(node, ExpressionNode::Name(_)) {
            assert_ne!(
                table.unresolved_name(handle),
                crate::source_symbols::UnresolvedName::NoVisibleDeclaration
            );
        }
    }
    for literal in literals {
        assert_eq!(literal.type_symbol, choice);
        assert!(literal.case_symbol.is_some_and(|case| case.is_valid()));
    }
}
