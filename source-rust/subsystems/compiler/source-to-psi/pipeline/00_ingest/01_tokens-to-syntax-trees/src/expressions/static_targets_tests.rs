// Parser tests for static call targets, applied requirement receivers, generic
// type operands, struct field omission, and retired generic syntax.

use crate::frontend_fixture::Lexer;
use syntax_trees::{SyntaxTrees, expression::ExpressionNode, statement::StatementNode};

#[test]
fn explicit_call_lifetimes_precede_the_other_static_arguments() {
    let source = "machine entry<'view>(value: @'view u8) { consume::<'view, u8>(value); }";
    let syntax = crate::tests::parse_source(source);
    let (handle, _) = syntax
        .expressions
        .iter_expressions()
        .find(|(_, node)| matches!(node, ExpressionNode::Call(_)))
        .expect("the call occurrence");
    let mut copied = SyntaxTrees::default();
    let copy = copied.copy_expression_from(&syntax, handle);
    for (tree, expression) in [(&syntax, handle), (&copied, copy)] {
        let call = tree.expressions.call(expression);
        assert_eq!(call.lifetime_arguments.len(), 1);
        assert_eq!(call.lifetime_arguments[0].as_str(tree), "view");
        assert_eq!(call.machine_arguments.len(), 1);
    }
    crate::tests::parse_error("machine entry<'view>() { consume::<u8, 'view>(); }");
}

#[test]
fn evidence_projections_retain_identifiers_without_a_path() {
    let source = "machine process_batch() { encode::<witness.key, | catalog | :: witness.key, Storage::Block>() } use catalog.omg;";
    let syntax = crate::tests::parse_source(source);
    let call = syntax
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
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
        .unwrap();
    let [plain, qualified, name] = &*call.machine_arguments else {
        panic!("two projections and a name");
    };
    for (argument, term) in [(plain, "witness"), (qualified, "|catalog|::witness")] {
        let projection = argument.evidence_projection.as_ref().unwrap();
        assert_eq!(projection.term.as_str(&syntax), term);
        assert_eq!(projection.member.as_str(&syntax), "key");
        assert!(argument.path.is_empty() && argument.application.is_none());
    }
    assert!(name.evidence_projection.is_none());
    assert_eq!(name.path.len(), 2);
    assert_eq!(name.path[0].as_str(&syntax), "Storage");
    assert_eq!(name.path[1].as_str(&syntax), "Block");
    crate::tests::parse_error(
        "machine process_batch() { encode::<| catalog | :: witness.>() } use catalog.omg;",
    );
}

#[test]
fn nested_static_arguments_keep_each_list_contiguous() {
    let source = "machine process_batch() { encode::<'outer, Header, Outer<'inner, Inner<Entry>, Key>, Tool::<Policy>, Footer>(record) }";
    let syntax = crate::tests::parse_source(source);
    let call = syntax
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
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
        .unwrap();
    assert_eq!(call.lifetime_arguments[0].as_str(&syntax), "outer");
    let [header, outer, tool, footer] = &*call.machine_arguments else {
        panic!("four direct arguments");
    };
    assert_eq!(header.path[0].as_str(&syntax), "Header");
    assert_eq!(footer.path[0].as_str(&syntax), "Footer");
    assert_eq!(outer.path[0].as_str(&syntax), "Outer");
    let application = outer.application.as_ref().unwrap();
    assert_eq!(application.lifetime_arguments[0].as_str(&syntax), "inner");
    let [inner, key] = &*application.arguments else {
        panic!("two nested arguments");
    };
    assert_eq!(inner.path[0].as_str(&syntax), "Inner");
    assert_eq!(
        inner.application.as_ref().unwrap().arguments[0].path[0].as_str(&syntax),
        "Entry"
    );
    assert_eq!(key.path[0].as_str(&syntax), "Key");
    assert_eq!(
        tool.application.as_ref().unwrap().arguments[0].path[0].as_str(&syntax),
        "Policy"
    );
    assert_eq!(call.arguments.count(), 1);
    let syntax = crate::tests::parse_source(
        "machine process_batch() { encode::<Owner<Entry>::Group<Key>::field, Footer>() }",
    );
    let call = syntax
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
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
        .unwrap();
    let [owner, footer] = &*call.machine_arguments else {
        panic!("two direct arguments");
    };
    assert_eq!(footer.path[0].as_str(&syntax), "Footer");
    let group = syntax
        .expressions
        .static_member(owner.application.as_ref().unwrap().member)
        .unwrap();
    assert_eq!(group.path[0].as_str(&syntax), "Group");
    let field = syntax
        .expressions
        .static_member(group.application.as_ref().unwrap().member)
        .unwrap();
    assert_eq!(field.path[0].as_str(&syntax), "field");
    assert!(field.application.is_none());
    crate::tests::parse_error("machine process_batch() { encode::<Outer<Entry, 'late>>() }");
    crate::tests::parse_error("machine process_batch() { encode::<Outer<Entry>, 'late>() }");
}

#[test]
fn field_omission_is_one_final_standalone_marker_and_survives_copy() {
    for (literal, omission, fields) in [
        ("Item { left: 7u32, right: 0u32 }", false, 2),
        ("Item { left: 7u32, .. }", true, 1),
        ("Item { .. }", true, 0),
        ("Item::Ready { left: 7u32, .., }", true, 1),
    ] {
        let text = format!("const VALUE: Item = {literal};");
        let syntax = crate::tests::parse_source(&text);
        let (handle, literal) = syntax
            .expressions
            .iter_expressions()
            .find_map(|(handle, node)| {
                if let ExpressionNode::StructLiteral(literal_handle) = node {
                    Some((handle, syntax.expressions.struct_literal(*literal_handle)))
                } else {
                    None
                }
            })
            .unwrap();
        assert_eq!(literal.zero_omitted_fields, omission);
        assert_eq!(
            syntax.expressions.struct_fields(literal.fields).len(),
            fields
        );
        let mut copied = SyntaxTrees::default();
        let copied_handle = copied.copy_expression_from(&syntax, handle);
        let ExpressionNode::StructLiteral(copied_literal_handle) =
            copied.expressions.expression(copied_handle)
        else {
            panic!("copied literal")
        };
        let copied_literal = copied.expressions.struct_literal(*copied_literal_handle);
        assert_eq!(copied_literal.zero_omitted_fields, omission);
    }
    for literal in [
        "Item { .. other }",
        "Item { .., left: 7u32 }",
        "Item { .., .. }",
        "Item { ... }",
        "Item { left: 7u32, .. other }",
    ] {
        let text = format!("const VALUE: Item = {literal};");
        crate::tests::parse_error(&text);
    }
}

#[test]
fn call_roots_retain_distinct_target_occurrences_through_syntax_copy() {
    let text = "const FIRST: u64 = outer(inner()); const SECOND: u64 = library::read(); const THIRD: u64 = receiver.read();";
    check_call_extents(
        text,
        &[
            ("outer(inner())", "outer", "outer"),
            ("inner()", "inner", "inner"),
            ("library::read()", "read", "read"),
            ("receiver.read()", "read", "read"),
        ],
    );
    check_call_extents(
        "const COMPUTED: u64 = (factory())(9);",
        &[
            ("(factory())(9)", "factory()", "$callable"),
            ("factory()", "factory", "factory"),
        ],
    );
}

fn check_call_extents(text: &str, expected: &[(&str, &str, &str)]) {
    let syntax = crate::tests::parse_source(text);
    let mut copied = SyntaxTrees::new(source_text::SourceId::default());
    copied.extend_from(&syntax);
    for program in [&syntax, &copied] {
        let mut pending = program
            .root_items()
            .filter_map(|item| match item {
                syntax_trees::item::Item::Const(definition) => Some(definition.initializer),
                syntax_trees::item::Item::Capability(_)
                | syntax_trees::item::Item::Conformance(_)
                | syntax_trees::item::Item::Data(_)
                | syntax_trees::item::Item::Domain(_)
                | syntax_trees::item::Item::Measure(_)
                | syntax_trees::item::Item::Package(_)
                | syntax_trees::item::Item::Use(_)
                | syntax_trees::item::Item::Machine(_)
                | syntax_trees::item::Item::Trait(_)
                | syntax_trees::item::Item::TypeAlias(_) => None,
            })
            .collect::<Vec<_>>();
        let mut spans = Vec::new();
        let mut target_spans = Vec::new();
        let mut calls = Vec::new();
        while let Some(expression) = pending.pop() {
            let ExpressionNode::Call(call) = program.expressions.expression(expression) else {
                panic!("call");
            };
            let span = program.expressions.source_span(expression);
            let target_span = call.target.source_span();
            let full = &text[span.span.start..span.span.end];
            let (_, target_text, target_name) = expected
                .iter()
                .find(|(expected, _, _)| *expected == full)
                .unwrap_or_else(|| panic!("unexpected call extent {full:?}"));
            assert_eq!(
                &text[target_span.span.start..target_span.span.end],
                *target_text
            );
            assert_eq!(call.target.as_str(program), *target_name);
            assert_eq!(span.source_id, target_span.source_id);
            assert!(
                span.span.start <= target_span.span.start && target_span.span.end <= span.span.end
            );
            assert!(
                !spans.contains(&span),
                "nested and sibling calls have distinct full occurrences"
            );
            assert!(
                !target_spans.contains(&target_span),
                "nested and sibling targets keep their distinct token occurrences"
            );
            spans.push(span);
            target_spans.push(target_span);
            calls.push(full);
            pending.extend(
                program
                    .expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .copied()
                    .filter(|argument| {
                        matches!(
                            program.expressions.expression(*argument),
                            ExpressionNode::Call(_)
                        )
                    }),
            );
            if call.callee.is_valid()
                && matches!(
                    program.expressions.expression(call.callee),
                    ExpressionNode::Call(_)
                )
            {
                pending.push(call.callee);
            }
        }
        assert_eq!(spans.len(), expected.len());
        assert!(expected.iter().all(|(full, _, _)| calls.contains(full)));
    }
}

#[test]
fn static_and_value_call_targets_remain_distinct_after_syntax_copy() {
    let text = r#"
        machine example() {
            library::emit();
            receiver.emit();
            let first: u64 = library::read();
            let second: u64 = receiver.read();
        }
    "#;
    let syntax = crate::tests::parse_source(text);
    let mut copied = SyntaxTrees::new(source_text::SourceId::default());
    copied.extend_from(&syntax);
    for program in [&syntax, &copied] {
        let mut statements = Vec::new();
        let mut expressions = Vec::new();
        for item in program.root_items() {
            let syntax_trees::item::Item::Machine(machine) = item else {
                continue;
            };
            for state in program.items.state_handles(machine.states) {
                let state = program.items.state(*state);
                for statement in program.items.statements(state.statements) {
                    if let StatementNode::Call(call) = program.statements.statement(*statement) {
                        statements.push(call.call(program).target_is_static);
                    }
                    if let StatementNode::LocalData(local_handle) =
                        program.statements.statement(*statement)
                    {
                        let local = program.statements.local_data(*local_handle);
                        let ExpressionNode::Call(call) =
                            program.expressions.expression(local.initial_value)
                        else {
                            panic!("local initializer remains a call");
                        };
                        expressions.push(call.target_is_static);
                    }
                }
            }
        }
        assert_eq!(statements, [true, false]);
        assert_eq!(expressions, [true, false]);
    }
}

#[test]
fn structural_static_argument_probe_preserves_indexed_comparisons() {
    for comparison in ["left < values[0]", "(left < values[0]) > (right)"] {
        let source = format!(
            "machine compare(left: u64, right: u64, values: [u64; 1]) -> bool8 {{ {comparison} }}"
        );
        let syntax = crate::tests::parse_source(&source);
        assert!(
            syntax.type_references.generic_nodes().is_empty(),
            "abandoned static argument probes publish no generic types"
        );
        assert!(!syntax.expressions.iter_expressions().any(|(_, expression)| matches!(expression, ExpressionNode::Call(call) if !call.machine_arguments.is_empty())));
    }
}

#[test]
fn applied_requirement_call_keeps_its_trait_application_as_static_receiver() {
    let text = "const READ: i32 = Parent::<u64>::read(); const NOTED: i32 = Sink::<u8, bool8>::note::<Handler>(value); const COMPARED: bool8 = left < right;";
    let syntax = crate::tests::parse_source(text);
    let values = syntax
        .root_items()
        .filter_map(|item| match item {
            syntax_trees::item::Item::Const(definition) => Some(definition.initializer),
            syntax_trees::item::Item::Capability(_)
            | syntax_trees::item::Item::Conformance(_)
            | syntax_trees::item::Item::Data(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Package(_)
            | syntax_trees::item::Item::Use(_)
            | syntax_trees::item::Item::Machine(_)
            | syntax_trees::item::Item::Trait(_)
            | syntax_trees::item::Item::TypeAlias(_) => None,
        })
        .collect::<Vec<_>>();
    let applied = |expression, trait_name: &str, arity: u32, member: &str, static_arguments| {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
            panic!("applied requirement call");
        };
        assert!(call.target_is_static);
        assert_eq!(call.target.as_str(&syntax), member);
        assert_eq!(call.machine_arguments.len(), static_arguments);
        let ExpressionNode::TypeExpression(application) =
            syntax.expressions.expression(call.receiver)
        else {
            panic!("the applied trait is the static receiver");
        };
        let syntax_trees::types::TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } = syntax.type_references.type_reference(*application)
        else {
            panic!("generic trait application");
        };
        assert_eq!(base_name.as_str(&syntax), trait_name);
        assert_eq!(arguments.count(), arity);
    };
    applied(values[0], "Parent", 1, "read", 0);
    applied(values[1], "Sink", 2, "note", 1);
    assert!(matches!(
        syntax.expressions.expression(values[2]),
        ExpressionNode::Binary(_)
    ));
}

#[test]
fn applied_calls_keep_receiver_and_method_arguments_separate() {
    let source = "machine process_batch() { consume(Storage::Owner::<'source, Entry> /* gap */ ::run::<'index, Key>(record; proof), Parent::<u64>::read()) }";
    let syntax = crate::tests::parse_source(source);
    let expressions = &syntax.expressions;
    let mut calls = expressions.iter_expressions().filter_map(|(handle, node)| {
        let ExpressionNode::Call(call) = node else {
            return None;
        };
        Some((expressions.source_span(handle).span, call))
    });
    let (span, method) = calls.next().unwrap();
    assert_eq!(
        &source[span.start..span.end],
        "Storage::Owner::<'source, Entry> /* gap */ ::run::<'index, Key>(record; proof)"
    );
    let receiver = expressions.source_span(method.receiver).span;
    assert_eq!(
        &source[receiver.start..receiver.end],
        "Storage::Owner::<'source, Entry>"
    );
    assert!(method.target_is_static && !method.callee.is_valid());
    assert_eq!(method.target.as_str(&syntax), "run");
    assert_eq!(method.lifetime_arguments[0].as_str(&syntax), "index");
    assert_eq!(method.machine_arguments[0].path[0].as_str(&syntax), "Key");
    assert_eq!(method.arguments.count(), 1);
    assert_eq!(
        syntax
            .expressions
            .evidence_arguments(method.evidence_arguments)[0]
            .as_str(&syntax),
        "proof"
    );
    let ExpressionNode::TypeExpression(reference) = expressions.expression(method.receiver) else {
        panic!("receiver type");
    };
    let syntax_trees::types::TypeReferenceNode::Generic {
        base_name,
        lifetime_arguments,
        arguments,
    } = syntax.type_references.type_reference(*reference)
    else {
        panic!("generic receiver");
    };
    assert_eq!(base_name.as_str(&syntax), "Storage::Owner");
    assert_eq!(lifetime_arguments[0].as_str(&syntax), "source");
    assert_eq!(arguments.count(), 1);

    let (_, read) = calls.next().unwrap();
    assert!(!read.callee.is_valid() && read.target_is_static);
    assert_eq!(read.target.as_str(&syntax), "read");
    assert!(read.machine_arguments.is_empty() && read.arguments.is_empty());
    assert_eq!(calls.next().unwrap().1.arguments.count(), 2);
    crate::tests::parse_error("machine process_batch() { Owner::<Entry>::run::<Key>(record;) }");
}

#[test]
fn chained_requirement_calls_retain_only_the_receiver_selection() {
    let source = "machine process_batch() { Storage::Owner::<'source, Entry>::Group::<'index, Key> /* gap */ ::run::<'output, Policy>(record; proof) }";
    for (source, target) in [
        (source, "run"),
        (
            "machine process_batch() { Owner::<Entry>::Group::field::read() }",
            "read",
        ),
    ] {
        let syntax = crate::tests::parse_source(source);
        let expressions = &syntax.expressions;
        let call = expressions
            .iter_expressions()
            .find_map(|(_, node)| match node {
                ExpressionNode::Call(call) => Some(call),
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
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
            .unwrap();
        assert!(call.target_is_static && !call.callee.is_valid());
        assert_eq!(call.target.as_str(&syntax), target);
        let ExpressionNode::TypeExpression(reference) = expressions.expression(call.receiver)
        else {
            panic!("receiver type");
        };
        let syntax_trees::types::TypeReferenceNode::StaticSelection(owner) =
            syntax.type_references.type_reference(*reference)
        else {
            panic!("receiver selection");
        };
        let root = owner.application.as_ref().unwrap();
        assert_eq!(root.arguments[0].path[0].as_str(&syntax), "Entry");
        let group = expressions.static_member(root.member).unwrap();
        assert_eq!(group.path[0].as_str(&syntax), "Group");
        if target == "read" {
            assert_eq!(group.path[1].as_str(&syntax), "field");
            assert!(group.application.is_none());
            continue;
        }
        let receiver = expressions.source_span(call.receiver).span;
        assert_eq!(
            &source[receiver.start..receiver.end],
            "Storage::Owner::<'source, Entry>::Group::<'index, Key>"
        );
        assert_eq!(root.lifetime_arguments[0].as_str(&syntax), "source");
        let application = group.application.as_ref().unwrap();
        assert_eq!(application.lifetime_arguments[0].as_str(&syntax), "index");
        assert_eq!(application.arguments[0].path[0].as_str(&syntax), "Key");
        assert!(!application.member.is_valid());
        assert_eq!(call.lifetime_arguments[0].as_str(&syntax), "output");
        assert_eq!(call.machine_arguments[0].path[0].as_str(&syntax), "Policy");
        assert_eq!(call.arguments.count(), 1);
        assert_eq!(
            syntax
                .expressions
                .evidence_arguments(call.evidence_arguments)[0]
                .as_str(&syntax),
            "proof"
        );
    }
    crate::tests::parse_error(
        "machine process_batch() { Owner::<Entry>::Group::<Key>::run::<Policy>(record;) }",
    );
}

#[test]
fn generic_type_operands_require_a_delimiter_and_equality_context() {
    use crate::expressions::primary::try_generic_type_operand;
    use crate::token_input::cursor::Input;

    let accepts = |suffix: &str, allow_body, equality| {
        let source = format!("Box<u8> /* gap */ {suffix}");
        let tokens = Lexer::new(&source).tokenize().unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax);
        let parsed = try_generic_type_operand(&mut syntax, input, allow_body, |_| equality);
        if let Some((_, rest)) = parsed {
            assert_eq!(
                rest.first_token()
                    .map(|token| rest.spelling(token))
                    .unwrap_or(""),
                suffix
            );
            true
        } else {
            assert_eq!(syntax.type_references.type_reference_count(), 0);
            false
        }
    };
    for suffix in [
        "",
        "->",
        "==",
        "!=",
        "||",
        "&&",
        ",",
        ";",
        "}",
        ")",
        "requires",
        "ensures",
        "terminates",
        "decreases",
        "reaches",
        "effects",
        "invokes",
        "suspends",
        "blocks",
        "crashes",
        "boundary",
        "satisfies",
    ] {
        assert!(accepts(suffix, false, true), "{suffix}");
    }
    for suffix in ["+", ">", "]", "(", "name", "requires_more"] {
        assert!(!accepts(suffix, true, true), "{suffix}");
    }
    assert!(accepts("{", true, true));
    assert!(!accepts("{", false, true));
    assert!(!accepts("==", true, false));
}

#[test]
fn type_lookahead_stops_at_the_leading_array_and_skips_lifetime_trivia() {
    use crate::expressions::primary::{starts_fixed_array_type, starts_lifetime_reference_type};
    use crate::token_input::cursor::Input;
    for (source, array, lifetime) in [
        ("[[u8; 2]; 4]", true, false),
        ("[[u8; 2]]; later", false, false),
        ("[{ value; }]", false, false),
        ("[(value; 1)]", false, false),
        ("[);", false, false),
        ("[};", false, false),
        ("@ /* gap */ 'view u8", false, true),
        ("@ /* gap */ u8", false, false),
        ("@", false, false),
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        let source_id = source_text::SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut syntax);
        assert_eq!(starts_fixed_array_type(input), array, "{source}");
        assert_eq!(starts_lifetime_reference_type(input), lifetime, "{source}");
    }
}

#[test]
fn boolean_type_operands_preserve_constructor_and_value_contexts() {
    let cases = [
        (
            "local",
            "machine choose<T>() -> bool8 { let selected: bool8 = T == Box<u64>; selected }",
        ),
        (
            "guard",
            "machine choose<T>() -> bool8 { transition { T == Box<u64> -> true, _ -> false } }",
        ),
        (
            "constructor",
            "data Box<T> { value: T; } machine build() -> Box<u64> { (Box { value: 1u64 }) }",
        ),
        (
            "call",
            "machine choose(value: u64) -> u64 { read::<u64>(value) }",
        ),
        (
            "comparison",
            "machine compare(left: u64, right: u64, values: [u64; 1]) -> bool8 { (left < values[0]) > (right) }",
        ),
    ];
    let mut equalities = 0;
    for (role, text) in cases {
        let tokens = Lexer::new(text).tokenize().expect("tokens");
        let syntax =
            crate::parse_syntax_trees(&tokens).unwrap_or_else(|error| panic!("{role}: {error:?}"));
        match role {
            "local" | "guard" => equalities += syntax.expressions.iter_expressions().filter(|(_, node)| matches!(node, ExpressionNode::Binary(binary)
                if binary.operator == syntax_trees::expression::BinaryOperator::Equal
                    && matches!(syntax.expressions.expression(binary.right), ExpressionNode::TypeExpression(_)))).count(),
            "constructor" => assert!(syntax.expressions.iter_expressions().any(|(_, node)| matches!(node, ExpressionNode::StructLiteral(_)))),
            "call" => assert!(syntax.expressions.iter_expressions().any(|(_, node)| matches!(node, ExpressionNode::Call(call) if call.machine_arguments.len() == 1))),
            "comparison" => assert!(syntax.type_references.generic_nodes().is_empty()),
            _ => unreachable!(),
        }
    }
    assert_eq!(
        equalities, 2,
        "local values and guards share static type syntax"
    );
}

#[test]
fn boolean_type_operands_do_not_turn_qualified_type_arguments_into_indices() {
    let text = "machine initialize<P, T>() -> AccessOutcome<Extent in Granted & Resident<P, T>, AccessReturn<Extent in Granted & Vacant, T>, Failure> {}";
    let syntax = crate::tests::parse_source(text);
    let machine = syntax
        .root_items()
        .find_map(|item| match item {
            syntax_trees::item::Item::Machine(machine) => Some(machine),
            syntax_trees::item::Item::Capability(_)
            | syntax_trees::item::Item::Conformance(_)
            | syntax_trees::item::Item::Const(_)
            | syntax_trees::item::Item::Data(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Package(_)
            | syntax_trees::item::Item::Use(_)
            | syntax_trees::item::Item::Trait(_)
            | syntax_trees::item::Item::TypeAlias(_) => None,
        })
        .expect("machine");
    let state = syntax
        .items
        .state(syntax.items.state_handles(machine.states)[0]);
    let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
        syntax.type_references.type_reference(state.return_type)
    else {
        panic!("applied result");
    };
    let arguments = syntax.type_references.type_reference_handles(*arguments);
    assert!(
        matches!(
            syntax.type_references.type_reference(arguments[0]),
            syntax_trees::types::TypeReferenceNode::Constrained { .. }
        ),
        "a constrained type retains its type role"
    );
    assert!(
        !syntax
            .type_references
            .const_expression_nodes()
            .iter()
            .any(|(_, expression)| matches!(
                syntax.expressions.expression(*expression),
                ExpressionNode::TypeExpression(_)
            )),
        "a type description supplies no integer/index value"
    );
}

#[test]
fn explicit_arguments_belong_to_their_expression_path_component() {
    let source = r#"
        const PLAIN: T = library::select::<Outer<Inner<T>>, (N >> 1),>(value);
        const MEMBER: T = receiver.select::<N + 1>(value);
        const PATH: T = library::Trait::<T>::Group::<U>::method::<V>(value);
        const SYMBOL: T = library::Trait::<T>::Group::<U>::member;
        const NESTED: T = apply::<compute::<T>(), measure::<U>>(value);
        const ZERO: T = zero_value::<Outer<T>>();
    "#;
    let parsed = crate::tests::parse_source(source);
    let roots = parsed
        .root_items()
        .filter_map(|item| match item {
            syntax_trees::item::Item::Const(definition) => Some(definition.initializer),
            syntax_trees::item::Item::Capability(_)
            | syntax_trees::item::Item::Conformance(_)
            | syntax_trees::item::Item::Data(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Package(_)
            | syntax_trees::item::Item::Use(_)
            | syntax_trees::item::Item::Machine(_)
            | syntax_trees::item::Item::Trait(_)
            | syntax_trees::item::Item::TypeAlias(_) => None,
        })
        .collect::<Vec<_>>();
    let call = |index: usize| {
        let ExpressionNode::Call(call) = parsed.expressions.expression(roots[index]) else {
            panic!("expected an invoked machine");
        };
        call
    };
    assert!(call(0).target_is_static);
    assert_eq!(call(0).machine_arguments.len(), 2);
    assert!(!call(1).target_is_static);
    assert_eq!(call(1).target.as_str(&parsed), "select");
    assert_eq!(call(2).target.as_str(&parsed), "method");
    assert_eq!(call(2).machine_arguments[0].path[0].as_str(&parsed), "V");
    let ExpressionNode::TypeExpression(receiver) = parsed.expressions.expression(call(2).receiver)
    else {
        panic!("expected the applied receiver");
    };
    let syntax_trees::types::TypeReferenceNode::StaticSelection(owner) =
        parsed.type_references.type_reference(*receiver)
    else {
        panic!("expected the receiver to preserve both applications");
    };
    assert_eq!(owner.path[1].as_str(&parsed), "Trait");
    let group = parsed
        .expressions
        .static_member(owner.application.as_ref().unwrap().member)
        .unwrap();
    assert_eq!(group.path[0].as_str(&parsed), "Group");
    assert_eq!(
        group.application.as_ref().unwrap().arguments[0].path[0].as_str(&parsed),
        "U"
    );
    assert_eq!(
        parsed.display_expression_name(roots[3]),
        "library::Trait::<T>::Group::<U>::member"
    );
    assert_eq!(call(4).machine_arguments.len(), 2);
    let syntax_trees::types::TypeReferenceNode::ConstExpression(computed) = parsed
        .type_references
        .type_reference(call(4).machine_arguments[0].type_reference)
    else {
        panic!("expected the call used as a value argument");
    };
    assert_eq!(parsed.display_expression_name(*computed), "compute::<T>()");
    assert!(matches!(
        parsed.expressions.expression(roots[5]),
        ExpressionNode::ZeroValue(_)
    ));
}

#[test]
fn legacy_generic_calls_and_chained_comparisons_reject_at_parse_time() {
    for expression in [
        "id<u32>(x)",
        "id<u32>",
        "consume(id<u32>)",
        "library::id<u32>(x)",
        "receiver.id<u32>(x)",
        "id<T, U>()",
        "zero_value<T>()",
        "Trait<T>::run()",
        "Trait::<T>::run<U>(x)",
        "a == b < c",
        "a < b == c",
        "a != b >= c",
        "a <= b > c",
    ] {
        let source = format!("const RESULT: bool8 = {expression};");
        let tokens = Lexer::new(&source).tokenize().unwrap();
        let error = crate::parse_syntax_trees(&tokens).expect_err(expression);
        if expression == "id<u32>(x)" {
            assert!(
                error.message.contains("use `name::<T>(...)`"),
                "{}",
                error.message
            );
        }
    }
    for expression in [
        "T == (Box<u64>)",
        "(Box<u64>) != T",
        "a < (b)",
        "(a < b) == c",
        "a == (b < c)",
        "(a < b) > (c)",
        "a < b && c >= d",
        "a != b || c == d",
        "a << b < c >> d",
    ] {
        let source = format!("const RESULT: bool8 = {expression};");
        let tokens = Lexer::new(&source).tokenize().unwrap();
        crate::parse_syntax_trees(&tokens)
            .unwrap_or_else(|error| panic!("{expression}: {error:?}"));
    }
    crate::tests::parse_error("data Holder { field: Box::<u32>; }");
}

#[test]
fn file_qualified_static_calls_and_type_paths_keep_their_operand_kinds() {
    use syntax_trees::types::TypeReferenceNode;

    let syntax = crate::tests::parse_source(
        "Selected satisfies Slot<|models|::Record, |reflect|::callable(Timer::tick)> {}",
    );
    let Some(syntax_trees::item::Item::Conformance(selected)) = syntax.root_items().next() else {
        panic!("expected a named implementation");
    };
    let [record, descriptor] = syntax
        .type_references
        .type_reference_handles(selected.trait_arguments)
    else {
        panic!("expected the record and its descriptor");
    };
    assert!(matches!(
        syntax.type_references.type_reference(*record),
        TypeReferenceNode::Named(_)
    ));
    let TypeReferenceNode::ConstExpression(expression) =
        syntax.type_references.type_reference(*descriptor)
    else {
        panic!("the descriptor is the result of a static call");
    };
    assert!(matches!(
        syntax.expressions.expression(*expression),
        ExpressionNode::Call(_)
    ));
}
