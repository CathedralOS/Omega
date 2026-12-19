// Tests name-expression source custody, atomic-shaped member calls, transition acknowledgements and tail targets, build-operation selections, propositions, and trait relation families.

use crate::frontend_fixture::Lexer;
use crate::parse_syntax_trees;
use language_core::BindingRelevance;
use source_text::Span;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::statement::StatementHandle;
use syntax_trees::statement::StatementNode;
use syntax_trees::statement::TransitionGuardNode;

#[test]
fn name_expression_source_custody_retains_complete_authored_paths() {
    for expression in ["VALUE", "settings::VALUE", "settings :: nested :: VALUE"] {
        let source =
            format!("machine read() -> u64 {{ let selected: u64 = {expression}; selected }}");
        let tokens = Lexer::new(&source).tokenize().unwrap();
        let source_id = source_text::SourceId(17);
        let parsed = crate::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let statements = first_machine_statements(&parsed);
        let StatementNode::LocalData(local) = parsed.statements.statement(statements[0]) else {
            panic!("local initializer")
        };
        assert!(matches!(
            parsed.expressions.expression(local.initial_value),
            ExpressionNode::Name { .. }
        ));
        let start = source.find(expression).expect("authored name expression");
        assert_eq!(
            parsed.expressions.source_span(local.initial_value),
            source_text::SourceSpan::new(source_id, Span::new(start, start + expression.len()))
        );
    }
}

#[test]
fn name_expression_source_custody_survives_nested_constant_leaves() {
    let source = "const SELECTED: Point = Point { value: VALUE, nested: Pair { value: settings::VALUE } }; const ALIAS: u64 = settings::VALUE;";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let source_id = source_text::SourceId(23);
    let parsed = crate::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
    let names = parsed
        .expressions
        .iter_expressions()
        .filter_map(|(handle, expression)| {
            matches!(expression, ExpressionNode::Name { .. })
                .then_some(parsed.expressions.source_span(handle))
        })
        .collect::<Vec<_>>();
    let expected = [
        "value: VALUE",
        "value: settings::VALUE",
        "= settings::VALUE",
    ]
    .map(|occurrence| {
        let name = occurrence.split_once(' ').expect("name after prefix").1;
        let start = source.find(occurrence).expect("authored constant leaf") + occurrence.len()
            - name.len();
        source_text::SourceSpan::new(source_id, Span::new(start, start + name.len()))
    });
    assert_eq!(names, expected);
}

#[test]
fn local_bindings_parse_their_type_and_initializer_once() {
    let parsed =
        crate::tests::parse_source("machine sample() { let value: Buffer<count(4)> = make(9); }");
    assert_eq!(parsed.type_references.const_expression_nodes().len(), 1);
    for name in ["count", "make"] {
        assert_eq!(
            parsed
                .expressions
                .iter_expressions()
                .filter(|(_, expression)| {
                    matches!(expression, ExpressionNode::Call(call) if call.target.as_str(&parsed) == name)
                })
                .count(),
            1,
            "one authored call to {name} must produce one expression",
        );
    }
}

#[test]
fn member_calls_preserve_their_written_initializer_and_binding_properties() {
    for operation in [
        "fetch_add(operand(), NoOrdering)",
        "fetch_sub(operand(), NoOrdering)",
        "fetch_xor(operand(), NoOrdering)",
        "fetch_or(operand(), NoOrdering)",
        "fetch_and(operand(), NoOrdering)",
        "swap(operand(), NoOrdering)",
        "compare_exchange(0, operand(), NoOrdering, NoOrdering)",
    ] {
        for (binding, mutable, relevance) in [
            ("let prior", false, BindingRelevance::Relevant),
            ("mutable prior", true, BindingRelevance::Relevant),
            ("let prior [erased]", false, BindingRelevance::Erased),
        ] {
            let source =
                format!("machine update(cell: u64) {{ {binding}: u64 = cell.{operation}; }}");
            let parsed = crate::tests::parse_source(&source);
            let statements = first_machine_statements(&parsed);
            let [local] = statements else {
                panic!("one authored binding: {source}")
            };
            let StatementNode::LocalData(local) = parsed.statements.statement(*local) else {
                panic!("result binding")
            };
            assert_eq!(local.is_mutable, mutable);
            assert_eq!(local.relevance, relevance);
            assert!(matches!(
                parsed.expressions.expression(local.initial_value),
                ExpressionNode::Call(_)
            ));
            assert_eq!(parsed.expressions.iter_expressions().filter(|(_, expression)| {
                matches!(expression, ExpressionNode::Call(call) if call.target.as_str(&parsed) == "operand")
            }).count(), 1, "{source}");
        }
    }
}

#[test]
fn unmatched_atomic_shapes_publish_only_the_ordinary_binding() {
    for expression in [
        "make().fetch_add(1, NoOrdering)",
        "make().swap(1, NoOrdering)",
        "make().compare_exchange(0, 1, NoOrdering, NoOrdering)",
        "fetch_add(1, NoOrdering)",
        "cell.unrelated(1, NoOrdering)",
    ] {
        let source = format!("machine sample() {{ let value: u64 = {expression}; }}");
        let parsed = crate::tests::parse_source(&source);
        assert_eq!(first_machine_statements(&parsed).len(), 1, "{source}");
        assert!(
            !parsed
                .expressions
                .iter_expressions()
                .any(|(_, expression)| matches!(expression, ExpressionNode::Atomic(_))),
            "{source}"
        );
    }
}

#[test]
fn malformed_binding_reports_its_initializer_error() {
    let error = crate::tests::parse_error("machine sample() { let value: u64 = ; }");
    assert!(error.message.contains("expression"), "{}", error.message);
}

#[test]
fn trait_defaults_keep_the_authored_member_call() {
    let parsed = crate::tests::parse_source(
        "trait Updates { machine update(cell: u64) { let prior: u64 = cell.swap(1, NoOrdering); } }",
    );
    let definition = crate::tests::root_trait(&parsed, "trait");
    let signature = parsed
        .items
        .state_signature(parsed.items.state_signatures(definition.machines)[0]);
    let statements = parsed
        .items
        .statements(signature.default_body.unwrap().statements);
    assert_eq!(statements.len(), 1);
    assert!(matches!(
        parsed.statements.statement(statements[0]),
        StatementNode::LocalData(_)
    ));
}

fn first_machine_statements(parsed: &syntax_trees::SyntaxTrees) -> &[StatementHandle] {
    let machine = crate::tests::root_machine(parsed, "machine");
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    parsed.items.statements(state.statements)
}

#[test]
fn transition_arm_values_keep_operators_after_names() {
    for target in ["input + 1", "next(input) + 1", "record.value * 2"] {
        let source = format!("machine run(input: u32) -> u32 {{ transition {{ _ -> {target} }} }}");
        let parsed = crate::tests::parse_source(&source);
        let arm = &crate::tests::dispatch(&parsed, first_machine_statements(&parsed)[0]).arms[0];
        let syntax_trees::statement::TransitionTargetNode::Value(expression) =
            parsed.statements.transition_target(arm.target)
        else {
            panic!("expected a value for {target}");
        };
        assert!(matches!(
            parsed.expressions.expression(*expression),
            ExpressionNode::Binary(_)
        ));
    }
}

#[test]
fn terminal_acknowledgements_preserve_named_and_parenthesized_call_forms() {
    use language_core::OperationalModality::{May, Must, Never};
    for (target, named, suspend, block) in [
        ("blocks next(input; proof)", true, Never, Must),
        ("blocks? next(input; proof)", true, Never, May),
        ("suspends blocks next(input; proof)", true, Must, Must),
        (
            "suspends? /* gap */ blocks? next(input; proof)",
            true,
            May,
            May,
        ),
        ("suspends? blocks next(input; proof)", true, May, Must),
        ("suspends blocks? next(input; proof)", true, Must, May),
        ("blocks? Main::next(input; proof)", false, Never, May),
        ("suspends? Main::next(input; proof)", false, May, Never),
        ("blocks? |helper|::next(input; proof)", false, Never, May),
        ("(blocks next(input; proof))", false, Never, Must),
        ("blocks (next)(input; proof)", false, Never, Must),
        ("blocks(input; proof)", true, Never, Never),
        ("suspends(input; proof)", true, Never, Never),
        ("blocks pick().next(input; proof)", false, Never, Must),
    ] {
        let source = format!("machine run(input: u32) -> u32 {{ transition {{ _ -> {target} }} }}");
        let parsed = crate::tests::parse_source(&source);
        let machine = crate::tests::root_machine_unwrap(&parsed);
        let state = parsed
            .items
            .state(parsed.items.state_handles(machine.states)[0]);
        let transition =
            &crate::tests::dispatch(&parsed, parsed.items.statements(state.statements)[0]).arms[0];
        use syntax_trees::statement::TransitionTargetNode;
        let expression = match parsed.statements.transition_target(transition.target) {
            TransitionTargetNode::Named(expression) if named => *expression,
            TransitionTargetNode::Value(expression) if !named => *expression,
            TransitionTargetNode::Named(_)
            | TransitionTargetNode::Value(_)
            | TransitionTargetNode::Terminal => {
                panic!("acknowledgement changed target form: {target}")
            }
        };
        let call = parsed.expressions.call(expression);
        let acknowledgement = call.operational_acknowledgement;
        assert_eq!(acknowledgement.suspend_modality, suspend, "{target}");
        assert_eq!(acknowledgement.block_modality, block, "{target}");
        assert_eq!(
            parsed
                .expressions
                .evidence_arguments(call.evidence_arguments)[0]
                .as_str(&parsed),
            "proof"
        );
    }
}

#[test]
fn transition_acknowledgements_report_the_second_marker() {
    for (markers, message) in [
        ("blocks? suspends", "call modifiers must be written"),
        ("suspends suspends?", "duplicate `suspends`"),
        ("blocks blocks?", "duplicate `blocks`"),
    ] {
        let source = format!("machine run() {{ transition {{ _ -> {markers} next() }} }}");
        let error = crate::tests::parse_error(&source);
        assert!(error.message.contains(message), "{error:?}");
        let span = error.source_span.span;
        assert_eq!(
            span.start,
            source.find(markers).unwrap() + markers.find(' ').unwrap() + 1
        );
    }
}

#[test]
fn tail_targets_preserve_other_receiver_calls_without_reclassifying_state_coordinates() {
    for (target, named) in [
        ("next", true),
        // A qualifier can name a file module, trait, conformance or
        // implementation parameter, which only a value call resolves.
        ("Main::next", false),
        ("|helper|::next", false),
        ("|helper|::Main::next", false),
        ("other.next", false),
        ("main.child.next", false),
        ("other.child.next", false),
    ] {
        let source = format!(
            "machine Main::next(main: @Main, input: u64) -> u64 {{ transition {{ _ -> {target}(input; proof) }} }}"
        );
        let parsed = crate::tests::parse_source(&source);
        let machine = crate::tests::root_machine_unwrap(&parsed);
        let state = parsed
            .items
            .state(parsed.items.state_handles(machine.states)[0]);
        let transition =
            &crate::tests::dispatch(&parsed, parsed.items.statements(state.statements)[0]).arms[0];
        let target_node = parsed.statements.transition_target(transition.target);
        if named {
            let syntax_trees::statement::TransitionTargetNode::Named(expression) = target_node
            else {
                panic!("bare successor target changed: {target}");
            };
            assert_eq!(
                parsed
                    .expressions
                    .evidence_arguments(parsed.expressions.call(*expression).evidence_arguments)[0]
                    .as_str(&parsed),
                "proof"
            );
        } else {
            let syntax_trees::statement::TransitionTargetNode::Value(expression) = target_node
            else {
                panic!("receiver call became a state transfer: {target}");
            };
            let ExpressionNode::Call(call) = parsed.expressions.expression(*expression) else {
                panic!("receiver call lost: {target}");
            };
            if target == "|helper|::next" {
                assert!(!call.receiver.is_valid());
                assert_eq!(call.target.as_str(&parsed), "|helper|::next");
            } else {
                assert!(call.receiver.is_valid());
                assert_eq!(call.target.as_str(&parsed), "next");
            }
            assert_eq!(call.arguments.count(), 1);
            assert_eq!(
                parsed
                    .expressions
                    .evidence_arguments(call.evidence_arguments)[0]
                    .as_str(&parsed),
                "proof"
            );
            if target == "other.next" {
                let ExpressionNode::Name {
                    members: receiver,
                    application: None,
                } = parsed.expressions.expression(call.receiver)
                else {
                    panic!("direct receiver identity lost");
                };
                assert_eq!(
                    parsed
                        .expressions
                        .identifier_path_members(receiver.to_owned())[0]
                        .as_str(&parsed),
                    "other"
                );
            }
        }
    }
}

#[test]
fn opposite_boolean_subject_arms_retain_their_authored_patterns_and_shared_subject() {
    for first in [true, false] {
        let source = format!(
            "machine value() -> u8 {{ transition probe() {{ {first} -> 1u8, {} -> 2u8 }} }}",
            !first
        );
        let parsed = crate::tests::parse_source(&source);
        let mut copied = syntax_trees::SyntaxTrees::new_with_generation(parsed.source_id, 90);
        copied.extend_from(&parsed);
        assert_eq!(copied.root_item_count(), parsed.root_item_count());
        let copied_statements = first_machine_statements(&copied);
        assert_eq!(copied_statements.len(), 1);
        assert_eq!(
            crate::tests::dispatch(&copied, copied_statements[0])
                .arms
                .len(),
            2
        );
        let statements = first_machine_statements(&parsed);
        assert_eq!(statements.len(), 1);
        let dispatch = crate::tests::dispatch(&parsed, statements[0]);
        let &[subject] = parsed.statements.expression_handles(dispatch.subjects) else {
            panic!("one authored subject")
        };
        assert!(matches!(
            parsed.expressions.expression(subject),
            ExpressionNode::Call(_)
        ));
        assert_eq!(dispatch.arms.len(), 2);
        for (arm, expected) in dispatch.arms.iter().zip([first, !first]) {
            let [pattern] = arm.patterns.as_ref() else {
                panic!("each arm retains its Boolean pattern")
            };
            assert!(!pattern.capture.is_valid());
            let syntax_trees::expression::MatchPattern::Value(value) = pattern.pattern else {
                panic!("authored value pattern")
            };
            assert!(
                matches!(parsed.expressions.expression(value),ExpressionNode::Boolean(value) if *value == expected)
            );
        }
    }
}

#[test]
fn tuple_components_own_their_static_arguments_and_delimiters() {
    use syntax_trees::expression::MatchPattern;

    let parsed = crate::tests::parse_source(
        "machine pick(pair: @Duo<u64, bool>, flag: bool) {
            transition (pair, flag) {
                (Duo::<u64, bool> { first, second as _ }, true,) if first == 1u64 -> {},
                (false, true) if flag -> {},
                _ -> {},
            }
        }",
    );
    let statements = first_machine_statements(&parsed);
    let dispatch = crate::tests::dispatch(&parsed, statements[0]);
    let [record, enabled] = dispatch.arms[0].patterns.as_ref() else {
        panic!("the comma inside the applied record belongs to its head")
    };
    assert!(
        matches!(record.pattern, MatchPattern::Destructure(pattern) if pattern.application_type.is_valid())
    );
    assert!(matches!(enabled.pattern, MatchPattern::Value(_)));
    assert_eq!(dispatch.arms[1].patterns.len(), 2);
    assert!(
        dispatch.arms[..2]
            .iter()
            .all(|arm| matches!(arm.guard, TransitionGuardNode::When(_)))
    );
}

#[test]
fn copying_a_dispatch_keeps_nested_subject_rows_separate() {
    let parsed = crate::tests::parse_source(
        "machine select() {
            transition (first(), match ready() {
                true -> { transition nested() { _ -> {} } },
                _ -> second()
            }, last()) {
                (a, b, c) if b -> {},
                (d, e, f) -> {}
            }
        }",
    );
    let mut copied = syntax_trees::SyntaxTrees::new_with_generation(parsed.source_id, 90);
    copied.extend_from(&parsed);
    let outer = crate::tests::dispatch(&copied, first_machine_statements(&copied)[0]);
    let subjects = copied.statements.expression_handles(outer.subjects);
    let &[first, middle, last] = subjects else {
        panic!("three outer subjects")
    };
    for (index, &subject) in subjects.iter().enumerate() {
        let capture = outer.arms[0].patterns[index].capture;
        assert_eq!(outer.arms[1].patterns[index].capture, capture);
        assert_eq!(copied.expressions.match_subject(capture).subject, subject);
    }
    let TransitionGuardNode::When(guard) = outer.arms[0].guard else {
        panic!("outer guard")
    };
    let ExpressionNode::SavedSubject(saved) = copied.expressions.expression(guard) else {
        panic!("guard reads the middle subject")
    };
    assert_eq!(saved.capture, outer.arms[0].patterns[1].capture);
    let ExpressionNode::Match(dispatch) = copied.expressions.expression(middle) else {
        panic!("match in the middle subject")
    };
    let value = copied.expressions.match_arms(dispatch.arms)[0].value;
    let ExpressionNode::Block(block) = copied.expressions.expression(value) else {
        panic!("block with nested transition")
    };
    let inner = crate::tests::dispatch(
        &copied,
        copied.statements.block_statements(block.statements)[0],
    );
    let &[nested] = copied.statements.expression_handles(inner.subjects) else {
        panic!("one nested subject")
    };
    for (handle, name) in [(first, "first"), (nested, "nested"), (last, "last")] {
        assert_eq!(copied.expressions.call(handle).target.as_str(&copied), name);
    }
}

#[test]
fn copying_a_dispatch_preserves_wildcard_positions_and_structural_bindings() {
    let source = "data Pair { v: u32; } machine inspect(first: Pair, second: bool) -> u32 {
        transition (first, second) { (Pair { v }, _) if v > 0u32 -> {}, (_, false) -> 7u32 }
    }";
    let parsed = crate::tests::parse_source(source);
    let mut copied = syntax_trees::SyntaxTrees::new_with_generation(parsed.source_id, 90);
    copied.extend_from(&parsed);
    let find = |item: &syntax_trees::item::Item| item.as_machine().cloned();
    let machine = copied.root_items().find_map(find).unwrap();
    let state = copied
        .items
        .state(copied.items.state_handles(machine.states)[0]);
    let dispatch = crate::tests::dispatch(&copied, copied.items.statements(state.statements)[0]);
    let subjects = copied.statements.expression_handles(dispatch.subjects);
    let first = &dispatch.arms[0].patterns;
    let last = &dispatch.arms[1].patterns;
    use syntax_trees::expression::MatchPattern;
    assert!(matches!(first[0].pattern, MatchPattern::Destructure(_)));
    assert_eq!(
        copied.expressions.match_subject(first[0].capture).subject,
        subjects[0]
    );
    let syntax_trees::statement::TransitionGuardNode::When(guard) = dispatch.arms[0].guard else {
        panic!("tuple guard")
    };
    let ExpressionNode::Binary(comparison) = copied.expressions.expression(guard) else {
        panic!("comparison")
    };
    let ExpressionNode::Member(field) = copied.expressions.expression(comparison.left) else {
        panic!("bound field")
    };
    let ExpressionNode::SavedSubject(saved) = copied.expressions.expression(field.receiver) else {
        panic!("captured subject")
    };
    assert_eq!(saved.capture, first[0].capture);
    assert!(matches!(first[1].pattern, MatchPattern::Wildcard));
    assert!(matches!(last[0].pattern, MatchPattern::Wildcard));
    let MatchPattern::Value(value) = last[1].pattern else {
        panic!("second column tests false")
    };
    assert!(matches!(
        copied.expressions.expression(value),
        ExpressionNode::Boolean(false)
    ));
}

#[test]
fn unrelated_or_nonpair_boolean_guards_keep_their_tests() {
    for body in [
        "transition { probe() -> 1u8, !probe() -> 2u8 }",
        "transition probe() { true -> 1u8, true -> 2u8 }",
        "transition probe() { true -> 1u8, true -> 2u8, false -> 3u8 }",
        "transition probe() { true -> 1u8 } transition probe() { false -> 2u8 }",
    ] {
        let source = format!("machine value() -> u8 {{ {body} }}");
        let parsed = crate::tests::parse_source(&source);
        let machine = crate::tests::root_machine_unwrap(&parsed);
        let state = parsed
            .items
            .state(parsed.items.state_handles(machine.states)[0]);
        let statements = parsed.items.statements(state.statements);
        assert_eq!(
            statements.len(),
            body.matches("transition").count(),
            "each authored block has its own boundary"
        );
        let mut arms = 0;
        for statement in statements {
            for arm in &crate::tests::dispatch(&parsed, *statement).arms {
                arms += 1;
                assert!(
                    matches!(arm.guard, TransitionGuardNode::When(_))
                        || arm.patterns.iter().any(|slot| !matches!(
                            slot.pattern,
                            syntax_trees::expression::MatchPattern::Wildcard
                        )),
                    "{body}"
                );
            }
        }
        assert!(arms >= 2, "{body}");
    }
}

#[test]
fn boolean_transition_targets_are_literals_without_parentheses() {
    for (spelling, expected) in [
        ("false", false),
        ("true", true),
        ("(false)", false),
        ("(true)", true),
    ] {
        let source = format!("machine value() -> bool {{ transition {{ _ -> {spelling} }} }}");
        let parsed = crate::tests::parse_source(&source);
        let machine = crate::tests::root_machine_unwrap(&parsed);
        let state = parsed
            .items
            .state(parsed.items.state_handles(machine.states)[0]);
        let statement = parsed.items.statements(state.statements)[0];
        let transition = &crate::tests::dispatch(&parsed, statement).arms[0];
        let syntax_trees::statement::TransitionTargetNode::Value(expression) =
            parsed.statements.transition_target(transition.target)
        else {
            panic!("literal value target");
        };
        assert!(
            matches!(parsed.expressions.expression(*expression), ExpressionNode::Boolean(value) if *value == expected)
        );
    }
}

#[test]
fn source_target_declarations_are_retired() {
    let error = crate::tests::parse_error("target linux_x86_64 { }");
    crate::tests::expect_error(&error, "`target` declarations were removed");
}

#[test]
fn atomic_spellings_are_ordinary_member_calls_through_parsing() {
    for member in [
        "load",
        "store",
        "fetch_add",
        "swap",
        "compare_exchange",
        "compare_exchange_once",
    ] {
        let input = format!(
            "data Operation = machine(key: u64, value: u64) -> u64 reaches none; data Registry {{ {member}: Operation; }} machine call(registry: Registry) -> u64 {{ (registry.{member})(1u64, 42u64) }}"
        );
        let trees = crate::tests::parse_source(&input);
        assert!(trees.expressions.iter_expressions().any(|(_, node)| matches!(node, ExpressionNode::Call(call) if call.target.as_str(&trees) == member && call.arguments.count() == 2)));
    }
}

#[test]
fn old_remains_an_ordinary_parameter_and_local_identifier() {
    let parsed = crate::tests::parse_source(
        "machine migrate(old: u64) -> u64 { let old_copy: u64 = old; old_copy }",
    );
    let machine = crate::tests::root_machine(&parsed, "migration machine");
    let state = parsed.items.state(
        parsed
            .items
            .state_handles(machine.states)
            .first()
            .copied()
            .expect("generated entry state"),
    );
    let [parameter] = parsed.items.state_parameters(state.parameters) else {
        panic!("one ordinary parameter")
    };
    assert_eq!(
        parsed
            .items
            .state_parameter(*parameter)
            .name
            .as_str(&parsed),
        "old"
    );
    assert!(
        parsed
            .items
            .statements(state.statements)
            .iter()
            .any(|statement| matches!(
                parsed.statements.statement(*statement),
                StatementNode::LocalData(local) if local.name.as_str(&parsed) == "old_copy"
            ))
    );
}

#[test]
fn machine_qualifiers_belong_only_to_complete_paths() {
    use crate::declarations::machines::{BodyLanguage, parse_machine};
    use crate::token_input::cursor::Input;

    for (source, expected_name) in [
        ("|wire|::Frame::Header::() {}", None),
        (
            "|wire| /* file */ :: Frame :: Header :: encode() {}",
            Some("|wire|::Frame::Header::encode"),
        ),
        ("|wire| /* file */ :: encode() {}", Some("|wire|::encode")),
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        let source_id = source_text::SourceId(17);
        let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
        let file = crate::FileContext::default();
        let mut input = Input::new(source_id, &tokens, &mut syntax);
        input.file = Some(&file);
        let result = parse_machine(&mut syntax, input, BodyLanguage::Omega);
        let span = Span::new(0, source.len());
        file.qualifiers.close_declaration(span, span, None);
        let uses = file
            .qualifiers
            .take_occurrences(&syntax, &Default::default());
        if let Some(expected_name) = expected_name {
            let (machine, rest) = result.unwrap();
            assert!(rest.is_empty());
            assert_eq!(machine.name.as_str(&syntax), expected_name);
            let [("wire", usage)] = uses.as_slice() else {
                panic!("expected one qualifier in {source}");
            };
            assert_eq!(usage.offset, 0);
        } else {
            assert!(result.is_err());
            assert!(uses.is_empty());
        }
    }
}

#[test]
fn attached_machine_keeps_owner_and_entry_spans_separate() {
    for (owner, separator, expected_owner) in [
        ("Box", "::", "Box"),
        ("Type::Domain", "::", "Type::Domain"),
        (
            "|lib|::Type::Domain",
            " /* gap */ :: ",
            "|lib|::Type::Domain",
        ),
        (
            "|lib| :: Type /* gap */ :: Domain :: Nested",
            "::",
            "|lib|::Type::Domain::Nested",
        ),
    ] {
        let path = format!("{owner}{separator}run");
        let source: std::sync::Arc<str> = format!("machine {path} () {{}}").into();
        let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
        let parsed = parse_syntax_trees(&tokens).unwrap();
        let machine = crate::tests::root_machine(&parsed, "attached machine");
        let attached = machine.attached_data.as_ref().expect("attached data");
        let entry = &parsed
            .items
            .state(parsed.items.state_handles(machine.states)[0])
            .name;
        let expected_name = format!("{expected_owner}::run");
        for (identifier, authored, spelling) in [
            (&machine.name, path.as_str(), expected_name.as_str()),
            (attached, owner, expected_owner),
            (entry, "run", "run"),
        ] {
            let span = identifier.source_span().span;
            let original = &source[span.start..span.end];
            assert_eq!(original, authored);
            assert_eq!(identifier.as_str(&parsed), spelling);
            if authored == spelling {
                assert!(std::ptr::eq(identifier.as_str(&parsed), original));
            }
        }
    }
}

#[test]
fn entry_remains_an_ordinary_machine_name_with_a_generated_internal_entry() {
    let parsed = crate::tests::parse_source("machine entry() {}");
    let machine = crate::tests::root_machine(&parsed, "ordinary entry machine");
    assert_eq!(machine.name.as_str(&parsed), "entry");
    assert!(machine.attached_data.is_none());
    let [state_handle] = parsed.items.state_handles(machine.states) else {
        panic!("ordinary machine must retain one generated internal entry");
    };
    let state = parsed.items.state(*state_handle);
    assert_eq!(state.name.as_str(&parsed), "entry");
}

#[test]
fn trait_machine_parameter_is_requirement_identity() {
    let parsed = crate::tests::parse_source(
        "trait PrivateCallbackSlot<const Requirement: |reflect|::CallableInfo> {}",
    );
    let trait_definition = crate::tests::root_trait(&parsed, "PrivateCallbackSlot trait");
    let [parameter] = parsed
        .items
        .type_parameters(trait_definition.type_parameters)
    else {
        panic!("one trait machine requirement parameter")
    };
    assert_eq!(parameter.name.as_str(&parsed), "Requirement");
    assert!(matches!(
        parameter.kind,
        syntax_trees::item::TypeParameterKind::Const { .. }
    ));
    let error = crate::tests::parse_error("trait PrivateCallbackSlot<machine Requirement> {}");
    assert_eq!(error.kind, diagnostics::ParseRefusalKind::RetiredSyntax);
    assert!(
        error
            .message
            .contains("const Requirement: |reflect|::CallableInfo")
    );
}

#[test]
fn provider_selection_retains_two_structural_type_paths() {
    let source = r#"
        machine build(builder: @mutable Build) {
            Build::select_provider::<host::Console, application::ConsoleProvider>(builder);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str(&parsed) == "select_provider" => {
                Some(call)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("provider-selection call");

    assert_eq!(call.machine_arguments.len(), 2);
    assert_eq!(
        crate::tests::argument_path(&parsed, &call.machine_arguments[0].path),
        ["host", "Console"]
    );
    assert_eq!(
        crate::tests::argument_path(&parsed, &call.machine_arguments[1].path),
        ["application", "ConsoleProvider"]
    );
    assert!(!call.target.as_str(&parsed).contains('#'));
}

#[test]
fn service_exclusion_retains_namespace_type_path_and_explicit_build_argument() {
    let source = r#"
        machine build(builder: @mutable Build) {
            Build::exclude_service::<host::Console>(builder);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str(&parsed) == "exclude_service" => {
                Some(call)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("service-exclusion call");

    assert_eq!(call.machine_arguments.len(), 1);
    assert_eq!(
        crate::tests::argument_path(&parsed, &call.machine_arguments[0].path),
        ["host", "Console"]
    );
    assert!(call.machine_arguments[0].application.is_none());
    assert!(call.target_is_static);
    assert_eq!(
        parsed.expressions.expression_handles(call.arguments).len(),
        1
    );
}

#[test]
fn empty_static_arguments_on_member_calls_are_rejected() {
    for source in [
        "machine build(builder: @mutable Build) { builder.exclude_service::<>(); }",
        "machine build(builder: @mutable Build) { Build::exclude_service::<>(builder); }",
    ] {
        let tokens = Lexer::new(source)
            .tokenize()
            .expect("tokenize empty static arguments call");
        let error = parse_syntax_trees(&tokens)
            .err()
            .unwrap_or_else(|| panic!("empty static arguments must not parse: {source}"));
        let message = format!("{error:?}");
        assert!(
            message.contains("expected explicit generic arguments followed by a call"),
            "{source}: {message}"
        );
    }
}

#[test]
fn user_defined_receiver_methods_with_build_names_parse_as_calls() {
    let source = "machine demo(value: u32) -> u32 { _ = value.exclude_service::<u32>(1); 0 }";
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str(&parsed) == "exclude_service" => {
                Some(call)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("user-defined receiver call");

    assert!(!call.target_is_static);
    assert_eq!(call.machine_arguments.len(), 1);
    assert_eq!(
        parsed.expressions.expression_handles(call.arguments).len(),
        1
    );
}

#[test]
fn legacy_numbered_data_field_fails_without_retired_stub() {
    let source = "data Foo { 0: x: u32; }";
    let tokens = Lexer::new(source)
        .tokenize()
        .expect("tokenize invalid numbered field");
    let error =
        parse_syntax_trees(&tokens).expect_err("legacy numbered field syntax must not parse");
    let message = format!("{error:?}");
    let lowercase_message = message.to_ascii_lowercase();
    assert!(
        message.contains("expected identifier") && !lowercase_message.contains("retired"),
        "expected natural identifier parse error without retired stub wording: {message}"
    );
}

#[test]
fn provider_selection_retains_one_explicit_composition_mode_argument() {
    let source = r#"
        machine build(builder: @mutable Build) {
            Build::select_provider::<host::Console, application::ConsoleProvider>(
                builder, CompositionMode::Independent
            );
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str(&parsed) == "select_provider" => {
                Some(call)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("provider-selection call");

    assert_eq!(call.machine_arguments.len(), 2);
    let [builder, mode] = parsed.expressions.expression_handles(call.arguments) else {
        panic!("explicit Build and retained composition-mode arguments")
    };
    assert!(call.target_is_static);
    assert!(matches!(
        parsed.expressions.expression(*builder),
        ExpressionNode::Name { .. }
    ));
    let ExpressionNode::Name {
        members: mode,
        application: None,
    } = parsed.expressions.expression(*mode)
    else {
        panic!("composition mode remains one ordinary name expression")
    };
    assert_eq!(
        parsed
            .expressions
            .identifier_path_members(mode.to_owned())
            .iter()
            .map(|member| member.as_str(&parsed))
            .collect::<Vec<_>>(),
        ["CompositionMode", "Independent"]
    );
}

#[test]
fn a_build_operation_record_keeps_its_ordinary_statement_call() {
    let body = "machine call() { Build::bind(a, b); Build::bind(a, b, c); }";
    let implementation = "Build satisfies Writer { Writer::bind = write; }";
    for source in [
        format!("{body} {implementation}"),
        format!("{implementation} {body}"),
        "trait Writer { machine bind(); } machine call<const Build: Writer>() {
             Build::bind(a, b); Build::bind(a, b, c); }"
            .to_owned(),
    ] {
        let parsed = crate::tests::parse_source(&source);
        let statements = first_machine_statements(&parsed);
        assert_eq!(statements.len(), 2);
        for &statement in statements {
            assert!(matches!(
                parsed.statements.statement(statement),
                StatementNode::Call(_)
            ));
        }
    }
}

#[test]
fn root_binding_statement_retains_operand_paths_and_the_authored_bind_span() {
    let source = r#"
        machine build(builder: @mutable Build) {
            Build::bind(builder, linux_x86_64::ProgramEntry, Main::main);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let machine = crate::tests::root_machine(&parsed, "build machine");
    let state = parsed
        .items
        .state(parsed.items.state_handles(machine.states)[0]);
    let StatementNode::Call(call) = parsed
        .statements
        .statement(parsed.items.statements(state.statements)[0])
    else {
        panic!("expected a statement call");
    };
    let binding =
        syntax_trees::root_bindings::root_binding_declaration(&parsed, call.call(&parsed)).unwrap();
    assert_eq!(
        binding
            .slot
            .iter()
            .map(|member| member.as_str(&parsed))
            .collect::<Vec<_>>(),
        ["linux_x86_64", "ProgramEntry"]
    );
    assert_eq!(
        binding
            .implementation
            .iter()
            .map(|member| member.as_str(&parsed))
            .collect::<Vec<_>>(),
        ["Main", "main"]
    );
    let span = binding.source_span.span;
    assert!(span.start < span.end);
    assert_eq!(&source[span.start..span.end], "bind");
}

#[test]
fn root_binding_statement_rejects_malformed_operands() {
    for operands in [
        "",
        "Slot",
        "Slot,",
        "Slot, Entry, Extra",
        "12, Entry",
        "Slot::, Entry",
    ] {
        let source = format!(
            "machine build(builder: @mutable Build) {{ Build::bind(builder, {operands}); }}"
        );
        let tokens = Lexer::new(&source)
            .tokenize()
            .expect("tokenize malformed root binding");
        if let Ok(parsed) = parse_syntax_trees(&tokens) {
            let [handle] = first_machine_statements(&parsed) else {
                panic!("expected one statement")
            };
            let StatementNode::Call(call) = parsed.statements.statement(*handle) else {
                panic!("expected a call")
            };
            assert!(
                syntax_trees::root_bindings::root_binding_declaration(&parsed, call.call(&parsed))
                    .is_err(),
                "accepted operands: {operands}"
            );
        }
    }
}

#[test]
fn root_binding_statement_retains_computed_operands_without_a_declaration_path() {
    for operand in ["setup::retain(entry)", "12"] {
        let source = format!(
            "machine build(builder: @mutable Build) {{ Build::bind(builder, Slot, {operand}); }}"
        );
        let parsed = crate::tests::parse_source(&source);
        let machine = crate::tests::root_machine(&parsed, "build machine");
        let state = parsed
            .items
            .state(parsed.items.state_handles(machine.states)[0]);
        let StatementNode::Call(call) = parsed
            .statements
            .statement(parsed.items.statements(state.statements)[0])
        else {
            panic!("expected a statement call");
        };
        let binding =
            syntax_trees::root_bindings::root_binding_declaration(&parsed, call.call(&parsed))
                .unwrap();
        assert!(binding.implementation.is_empty());
        assert!(binding.implementation_operand.is_valid());
    }
}

#[test]
fn opaque_representation_selection_retains_data_and_conformance_paths() {
    let source = r#"
        use bindings.omg;
        machine build(builder: @mutable Build) {
            Build::select_representation::<interrupt::Ack, |bindings|::AckRepresentation>(builder);
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call)
                if call.target.as_str(&parsed) == "select_representation" =>
            {
                Some(call)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("opaque representation-selection call");

    assert_eq!(call.machine_arguments.len(), 2);
    assert_eq!(
        crate::tests::argument_path(&parsed, &call.machine_arguments[0].path),
        ["interrupt", "Ack"]
    );
    assert_eq!(
        crate::tests::argument_path(&parsed, &call.machine_arguments[1].path),
        ["|bindings|::AckRepresentation"]
    );
}

#[test]
fn rejects_pub_when_the_declaration_cannot_retain_visibility() {
    let error = crate::tests::parse_error("public measure Counter::Zero(value: i32) -> i32 { 0 }");
    crate::tests::expect_error(
        &error,
        "`public` is not yet supported on this declaration kind",
    );
}

#[test]
fn owns_non_utf8_string_literal_bytes_in_syntax_tree() {
    let parsed = crate::tests::parse_source(
        r#"
        machine emit() {
            Console::write_line("\x80A");
        }
        "#,
    );
    let bytes: Vec<&[u8]> = parsed
        .expressions
        .iter_expressions()
        .filter_map(|(_, expression)| match expression {
            ExpressionNode::String(bytes) => Some(bytes.as_ref()),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .collect();
    assert_eq!(bytes, [&[128u8, 65u8][..]]);
}

#[test]
fn parses_relevance_on_ordinary_numbered_fields() {
    let parsed = crate::tests::parse_source(
        r#"
        data Message {
            #0 value: u32;
            #1 proof [erased]: Evidence;
        }
        "#,
    );
    let schema = crate::tests::root_data(&parsed, "ordinary numbered data");
    let fields = parsed
        .items
        .data_members(schema.members)
        .iter()
        .filter_map(|member| match member {
            syntax_trees::item::DataMember::Field(field) => Some(field),
            syntax_trees::item::DataMember::Variant(_)
            | syntax_trees::item::DataMember::Retired(_) => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(fields.len(), 2);
    assert!(!fields[0].relevance.is_erased());
    assert!(fields[1].relevance.is_erased());
}

#[test]
fn rejects_transparent_proposition_declarations_with_let_guidance() {
    for source in [
        "public proposition reflexive(value: i32) = value == value;",
        "public proposition port_written(port: u16, byte: u8) = true;",
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, "`proposition` declarations are retired");
        assert!(
            error
                .message
                .contains("`let name(...): |proof|::Strict<0> = formula;`")
        );
    }
}

/// mathematical_bindings.md#scope retires transparent, formula-less and
/// `evidence`-carrying propositions. Only the core library's compiler-known
/// assembly effects keep their formula-less declarations.
#[test]
fn rejects_formula_less_and_evidence_propositions() {
    let core = crate::tests::parse_source("public proposition port_written(port: u16, byte: u8);");
    assert_eq!(crate::tests::root_propositions(&core).len(), 1);
    for (source, expected) in [
        (
            "public proposition related(left: i32, right: i32);",
            "`proposition` declarations are retired",
        ),
        (
            "proposition converges_together<machine Left, machine Right>(left: Stream<Left>, right: Stream<Right>) evidence ConvergenceEvidence<Left, Right>;",
            "`proposition` evidence is retired",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, expected);
    }
}

#[test]
fn struct_literal_retains_its_complete_authored_source_span() {
    let source = "const ORIGIN: Point = Point { x: 1, y: 2 };";
    let parsed = crate::tests::parse_source(source);
    let declaration = crate::tests::root_const(&parsed, "structured const declaration");
    let span = parsed.expressions.source_span(declaration.initializer).span;
    assert_eq!(&source[span.start..span.end], "Point { x: 1, y: 2 }");
}

#[test]
fn array_literal_retains_its_complete_authored_source_span() {
    for initializer in ["[]", "[1, 2]", "[[1], [2]]", "utf16\"hello\""] {
        let source = format!("const VALUES: [u16; 2] = {initializer};");
        let tokens = Lexer::new(&source).tokenize().unwrap();
        let source_id = source_text::SourceId(23);
        let parsed = crate::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let declaration = crate::tests::root_const(&parsed, "array const declaration");
        assert!(matches!(
            parsed.expressions.expression(declaration.initializer),
            ExpressionNode::ArrayLiteral(_)
        ));
        let start = source.find(initializer).unwrap();
        assert_eq!(
            parsed.expressions.source_span(declaration.initializer),
            source_text::SourceSpan::new(source_id, Span::new(start, start + initializer.len())),
            "{initializer}"
        );
    }
}

#[test]
fn parses_type_and_integer_const_mathematical_arguments() {
    let source = r#"
        let indexed<T, const N: i32>(): bool = true;
        let selected(): bool = indexed::<i32, 7>();
    "#;
    let parsed = crate::tests::parse_source(source);
    let call = parsed
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str(&parsed) == "indexed" => Some(call),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        })
        .expect("mathematical definition should contain the indexed application");

    assert_eq!(call.machine_arguments.len(), 2);
    assert_eq!(call.machine_arguments[0].path[0].as_str(&parsed), "i32");
    assert_eq!(
        call.machine_arguments[1]
            .const_literal
            .as_ref()
            .map(|literal| literal.to_string()),
        Some("7".to_owned())
    );
    assert_eq!(call.display_name(&parsed), "indexed::<i32, 7>()");
}

#[test]
fn proposition_declarations_reject_runtime_or_ambiguous_body_shapes() {
    for source in [
        "proposition bad(value: i32) -> bool;",
        "proposition bad(value: i32) { Evidence; OtherEvidence; }",
        "proposition bad(value: i32) { value }",
    ] {
        crate::tests::parse_error(source);
    }
}

#[test]
fn proposition_declarations_reject_retired_brace_evidence_with_migration_guidance() {
    let error = crate::tests::parse_error("proposition old(value: i32) { Evidence; }");

    assert!(error.message.contains("`proposition` evidence is retired"));
    assert!(
        error
            .message
            .contains("ordinary constrained data or a theorem parameter")
    );
}

#[test]
fn parses_a_trait_relation_family_from_its_mathematical_type() {
    let source = r#"
        use {omega}/language/core/proof/foundation.omg as proof;
        trait Reflexive<Carrier, Relation: Carrier -> Carrier -> |proof|::Type> {
        }
    "#;
    let parsed = crate::tests::parse_source(source);
    let trait_definitions = crate::tests::root_traits(&parsed);
    let [trait_definition] = trait_definitions.as_slice() else {
        panic!("one trait expected");
    };
    let parameters = parsed
        .items
        .type_parameters(trait_definition.type_parameters);
    let syntax_trees::item::TypeParameterKind::Proposition {
        contract: Some(contract),
    } = &parameters[1].kind
    else {
        panic!("expected a relation family");
    };
    assert_eq!(contract.name.as_str(&parsed), "Relation");
    assert_eq!(parsed.items.state_parameters(contract.parameters).len(), 2);
    assert!(contract.result.is_valid());
}

#[test]
fn relation_family_ordinals_include_named_domains() {
    let parsed = crate::tests::parse_source(
        "trait Ordered<Element, Compare: Element -> (pivot: Element) -> Element -> Element -> Element -> Element -> Element -> Element -> Element -> Element -> Element -> Sort> {}",
    );
    let declaration = crate::tests::root_trait(&parsed, "Ordered");
    let parameters = parsed.items.type_parameters(declaration.type_parameters);
    let syntax_trees::item::TypeParameterKind::Proposition {
        contract: Some(contract),
    } = &parameters[1].kind
    else {
        panic!("expected Compare");
    };
    let domains = parsed.items.state_parameters(contract.parameters);
    assert_eq!(domains.len(), 11);
    for (position, handle) in domains.iter().enumerate() {
        let name = &parsed.items.state_parameter(*handle).name;
        if position == 1 {
            assert!(name.is_source_backed());
            assert_eq!(name.as_str(&parsed), "pivot");
        } else {
            assert_eq!(name.as_str(&parsed), format!("Compare#{position}"));
            assert_eq!(name.source_span(), contract.name.source_span());
        }
    }
}

#[test]
fn relation_family_failure_leaves_parameter_slots_available() {
    let source_id = source_text::SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let malformed = Lexer::new("trait Ordered<Element, Compare: Element -> Family(value)> {}")
        .tokenize()
        .unwrap();
    let error =
        crate::parse_into(&mut trees, source_id, &malformed).expect_err("invalid result sort");
    crate::tests::expect_error(&error, "must end in its result sort");
    let valid = Lexer::new("trait Ordered<Element, Compare: Element -> Sort> {}")
        .tokenize()
        .unwrap();
    crate::parse_into(&mut trees, source_id, &valid).unwrap();
    let declaration = crate::tests::root_trait(&trees, "Ordered");
    let parameters = trees.items.type_parameters(declaration.type_parameters);
    let syntax_trees::item::TypeParameterKind::Proposition {
        contract: Some(contract),
    } = &parameters[1].kind
    else {
        panic!("expected Compare");
    };
    assert_eq!(contract.parameters.start().arena_index(), 1);
    assert_eq!(
        trees.items.state_parameters(contract.parameters)[0].arena_index(),
        1
    );
}

#[test]
fn the_former_proposition_parameter_spelling_is_refused() {
    for (source, message) in [
        (
            "trait Reflexive<C, proposition Relation> {}",
            "`<proposition Relation>` is retired",
        ),
        (
            "trait Reflexive<C, R: C -> C -> |proof|::Type>\nrequires proposition R(left: C, right: C);\n{}",
            "`requires proposition Relation(...);` was removed",
        ),
        (
            "trait Reflexive<C, R: |proof|::Type> {}",
            "needs at least one domain",
        ),
    ] {
        let error = crate::tests::parse_error(source);
        crate::tests::expect_error(&error, message);
    }
}

#[test]
fn parses_stable_identities_through_the_full_u64_range() {
    let source = r#"
        data MaximumIdentity {
            #18446744073709551615 value: u8;
            retired #18446744073709551614;
        }
    "#;

    crate::tests::parse_source(source);
}
