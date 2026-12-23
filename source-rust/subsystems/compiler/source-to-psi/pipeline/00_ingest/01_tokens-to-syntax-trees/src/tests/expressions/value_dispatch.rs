// Tests `match` value-dispatch expressions, tuple/positional/record destructuring, nested capture scoping, proof selectors, and arm delimiter diagnostics.

use crate::expressions::parse::parse_expression_handle;
use crate::frontend_fixture::Lexer;
use crate::token_input::cursor::Input;
use source_text::SourceId;
use syntax_trees::expression::{ExpressionNode, MatchPattern};

#[test]
fn value_match_retains_subject_once_ordered_duplicate_arms_and_spans() {
    for trailing_comma in ["", ","] {
        let source =
            format!("match read() {{ 0 -> first(), 0 -> second(), _ -> last(){trailing_comma} }}");
        let source_id = SourceId::default();
        let tokens = Lexer::new(&source).tokenize().expect("tokens");
        let mut trees = syntax_trees::SyntaxTrees::new(source_id);

        let input = Input::new(source_id, &tokens, &mut trees);
        let (expression, rest) =
            parse_expression_handle(&mut trees, input).expect("ordered value match");
        assert!(rest.is_empty());
        let ExpressionNode::Match(dispatch) = trees.expressions.expression(expression) else {
            panic!("match must remain dispatch, not arithmetic");
        };
        let &[capture] = trees.expressions.match_captures(*dispatch) else {
            panic!("one subject")
        };
        assert!(matches!(
            trees
                .expressions
                .expression(trees.expressions.match_subject(capture).subject),
            ExpressionNode::Call(_)
        ));
        let arms = trees.expressions.match_arms(dispatch.arms);
        assert_eq!(arms.len(), 3);
        assert!(matches!(
            trees.expressions.match_patterns(arms[0].patterns),
            [MatchPattern::Value(_)]
        ));
        assert!(matches!(
            trees.expressions.match_patterns(arms[1].patterns),
            [MatchPattern::Value(_)]
        ));
        assert!(arms[2].patterns.is_empty());
        for (arm, target) in arms.iter().zip(["first", "second", "last"]) {
            let ExpressionNode::Call(call) = trees.expressions.expression(arm.value) else {
                panic!("arm call");
            };
            assert_eq!(call.target.as_str(&trees), target);
            assert!(arm.source_span.span.end > arm.source_span.span.start);
        }
        assert_eq!(
            trees
                .expressions
                .iter_expressions()
                .filter(|(_, node)| matches!(node, ExpressionNode::Call(_)))
                .count(),
            4
        );
        assert!(
            !trees
                .expressions
                .iter_expressions()
                .any(|(_, node)| matches!(node, ExpressionNode::Binary(_)))
        );
    }
}

#[test]
fn machine_tail_match_is_a_value_dispatch_not_source_transitions() {
    let trees = crate::tests::parse_source(
        "machine choose(value: i64) -> i64 { match value { 0 -> 7, _ -> value } }",
    );
    assert_eq!(
        trees
            .expressions
            .iter_expressions()
            .filter(|(_, node)| matches!(node, ExpressionNode::Match(_)))
            .count(),
        1
    );
}

#[test]
fn nested_initializer_match_retains_expression_local_dispatch() {
    let trees = crate::tests::parse_source(
        "machine choose(value: i64) -> i64 { let result: i64 = match value { 0 -> match value { _ -> 7 }, _ -> value }; result }",
    );
    let machine = trees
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
    let state = trees
        .items
        .state(trees.items.state_handles(machine.states)[0]);
    let local = trees
        .items
        .statements(state.statements)
        .iter()
        .find_map(|statement| match trees.statements.statement(*statement) {
            syntax_trees::statement::StatementNode::LocalData(local_handle) => {
                Some(trees.statements.local_data(*local_handle))
            }
            syntax_trees::statement::StatementNode::Assembly(_)
            | syntax_trees::statement::StatementNode::RootBinding(_)
            | syntax_trees::statement::StatementNode::AssemblyFact(_)
            | syntax_trees::statement::StatementNode::Assignment(_)
            | syntax_trees::statement::StatementNode::Call(_)
            | syntax_trees::statement::StatementNode::ProofOutputBindingStatement(_)
            | syntax_trees::statement::StatementNode::Expression(_)
            | syntax_trees::statement::StatementNode::Transition(_)
            | syntax_trees::statement::StatementNode::Dispatch(_)
            | syntax_trees::statement::StatementNode::AuthoredAssembly(_) => None,
        })
        .expect("initializer owner");
    let ExpressionNode::Match(outer) = trees.expressions.expression(local.initial_value) else {
        panic!("initializer retains outer dispatch");
    };
    let arms = trees.expressions.match_arms(outer.arms);
    assert_eq!(arms.len(), 2);
    let ExpressionNode::Match(inner) = trees.expressions.expression(arms[0].value) else {
        panic!("selected arm retains nested dispatch");
    };
    assert_eq!(trees.expressions.match_arms(inner.arms).len(), 1);
    assert!(matches!(
        trees.expressions.expression(arms[1].value),
        ExpressionNode::Name { .. }
    ));
}

#[test]
fn nested_match_spans_stop_before_trailing_comments() {
    use source_text::Span;

    let trees = crate::tests::parse_source(
        "machine choose() { match choice { 0 -> other, _ -> match { ready -> first /* gap */, _ -> last } /* outside */ } }",
    );
    let table = &trees.expressions;
    let mut matches = table
        .iter_expressions()
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Match(dispatch) => Some((
                table.source_span(handle).span,
                table.match_arms(dispatch.arms),
            )),
            ExpressionNode::Block(_)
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
        });
    let (inner_span, [condition, fallback]) = matches.next().expect("inner match") else {
        panic!("expected both inner arms");
    };
    let (outer_span, [zero, nested]) = matches.next().expect("outer match") else {
        panic!("expected both outer arms");
    };
    assert_eq!(inner_span, Span::new(51, 96));
    assert_eq!(outer_span, Span::new(19, 112));
    assert_eq!(condition.source_span.span, Span::new(59, 73));
    assert_eq!(fallback.source_span.span, Span::new(85, 94));
    assert_eq!(zero.source_span.span, Span::new(34, 44));
    assert_eq!(nested.source_span.span, Span::new(46, 96));
}

#[test]
fn nested_tuple_subjects_preserve_order_and_enclosing_arguments() {
    let trees = crate::tests::parse_source(
        "machine choose() { collect(prefix, match (first, match (left, right) { _ -> middle }, last,) { _ if ready -> selected, _ -> fallback }, suffix) }",
    );
    let table = &trees.expressions;
    let call = table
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
        .expect("enclosing call");
    let name = |expression| {
        let ExpressionNode::Name { members, .. } = table.expression(expression) else {
            panic!("expected a name");
        };
        table.identifier_path_members(*members)[0].as_str(&trees)
    };
    let [prefix, dispatch, suffix] = table.expression_handles(call.arguments) else {
        panic!("expected the original three arguments");
    };
    assert_eq!(name(*prefix), "prefix");
    assert_eq!(name(*suffix), "suffix");
    let ExpressionNode::Match(outer) = table.expression(*dispatch) else {
        panic!("expected a tuple match");
    };
    let [first, nested, last] = table.match_captures(*outer) else {
        panic!("expected three outer subjects");
    };
    assert_eq!(name(table.match_subject(*first).subject), "first");
    assert_eq!(name(table.match_subject(*last).subject), "last");
    let ExpressionNode::Match(inner) = table.expression(table.match_subject(*nested).subject)
    else {
        panic!("expected a nested tuple match");
    };
    assert!(
        table
            .match_subject_values(*inner)
            .map(name)
            .eq(["left", "right"])
    );
    let [guarded, fallback] = table.match_arms(outer.arms) else {
        panic!("expected both wildcard arms");
    };
    assert!(guarded.patterns.is_empty() && fallback.patterns.is_empty());
    assert_eq!(name(guarded.guard), "ready");
    assert!(!fallback.guard.is_valid());
}

#[test]
fn nested_matches_leave_the_outer_delimiter_and_pending_arms_intact() {
    let source = "match (status, match flag { _ -> flag }) {
        (0, _) -> match priority { 1 -> 1, _ -> 0 }, _ -> match { true -> 2, _ -> 3 }
    };";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let source_id = SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut trees);
    let (expression, rest) = parse_expression_handle(&mut trees, input).unwrap();
    assert!(rest.at_punctuation(tokens::PunctuationKind::Semicolon));
    let table = &trees.expressions;
    let ExpressionNode::Match(outer) = table.expression(expression) else {
        panic!("expected a tuple match")
    };
    let [_, second] = table.match_captures(*outer) else {
        panic!("expected both tuple subjects")
    };
    let ExpressionNode::Match(inner) = table.expression(table.match_subject(*second).subject)
    else {
        panic!("expected a match in the second subject")
    };
    assert_eq!(table.match_captures(*inner).len(), 1);
    assert_eq!(table.match_arms(inner.arms).len(), 1);
    let [first, fallback] = table.match_arms(outer.arms) else {
        panic!("expected both outer arms")
    };
    assert!(matches!(
        table.match_patterns(first.patterns),
        [MatchPattern::Value(_), MatchPattern::Wildcard]
    ));
    assert!(fallback.patterns.is_empty());
    let ExpressionNode::Match(nested) = table.expression(first.value) else {
        panic!("expected a match in the first arm")
    };
    let [value, default] = table.match_arms(nested.arms) else {
        panic!("expected both inner arms")
    };
    assert!(matches!(
        table.match_patterns(value.patterns),
        [MatchPattern::Value(_)]
    ));
    assert!(default.patterns.is_empty());
    let ExpressionNode::Match(guarded) = table.expression(fallback.value) else {
        panic!("expected a subjectless fallback")
    };
    assert!(table.match_captures(*guarded).is_empty());
    assert_eq!(table.match_arms(guarded.arms).len(), 2);
}

#[test]
fn a_match_subject_does_not_consume_the_enclosing_arm_delimiter() {
    for (source, delimiter) in [
        (
            "match match status { _ -> status } { _ -> 1 },",
            tokens::PunctuationKind::Comma,
        ),
        (
            "match items[match status { _ -> 0 }] { _ -> 1 } }",
            tokens::PunctuationKind::RightBrace,
        ),
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        let source_id = SourceId::default();
        let mut trees = syntax_trees::SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut trees);
        let (expression, rest) = parse_expression_handle(&mut trees, input).unwrap();
        assert!(matches!(
            trees.expressions.expression(expression),
            ExpressionNode::Match(_)
        ));
        assert!(rest.at_punctuation(delimiter));
    }
}

#[test]
fn nested_field_tests_publish_one_contiguous_span_per_arm() {
    use syntax_trees::expression::MatchFieldAction;

    let trees = crate::tests::parse_source(
        "machine inspect() { match packet { Packet { header, body: match entry { Entry { payload } -> payload }, checksum: expected, tail, .. } -> tail, Empty { } -> 0 } }",
    );
    let table = &trees.expressions;
    let mut matches = table.iter_expressions().filter_map(|(_, node)| match node {
        ExpressionNode::Match(dispatch) => Some(dispatch),
        ExpressionNode::Block(_)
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
    });
    let inner = matches.next().expect("nested match");
    let outer = matches.next().expect("outer match");
    let [entry] = table.match_arms(inner.arms) else {
        panic!("expected one nested arm");
    };
    let [packet, empty] = table.match_arms(outer.arms) else {
        panic!("expected two outer arms");
    };
    let destructure = |arm: &syntax_trees::expression::TableMatchArm| {
        let [MatchPattern::Destructure(pattern)] = table.match_patterns(arm.patterns) else {
            panic!("expected one destructure");
        };
        pattern
    };
    let [payload] = table.match_fields(destructure(entry).fields) else {
        panic!("expected the nested field");
    };
    assert_eq!(payload.member.as_str(&trees), "payload");
    let packet = destructure(packet);
    let [header, body, checksum, tail] = table.match_fields(packet.fields) else {
        panic!("expected four packet fields");
    };
    assert!(packet.has_rest);
    assert_eq!(header.member.as_str(&trees), "header");
    assert_eq!(tail.member.as_str(&trees), "tail");
    let MatchFieldAction::Equal(value) = body.action else {
        panic!("expected a body test");
    };
    assert!(matches!(table.expression(value), ExpressionNode::Match(_)));
    assert!(matches!(checksum.action, MatchFieldAction::Equal(_)));
    let empty = destructure(empty);
    assert!(!empty.has_rest && !empty.fields.start().is_valid());
}

#[test]
fn retired_field_test_points_to_the_member_after_its_operand() {
    let source = "machine inspect() { match packet { Packet { case: expected } -> 0 } }";
    let error = crate::tests::parse_error(source);
    crate::tests::expect_error(&error, "`case` pattern selector is retired");
    assert_eq!(error.source_span.span, source_text::Span::new(44, 48));
    let missing_alias =
        crate::tests::parse_error("machine inspect() { match packet { Packet { case as } -> 0 } }");
    assert_eq!(
        missing_alias.source_span.span,
        source_text::Span::new(52, 53)
    );
}

#[test]
fn named_match_fields_publish_only_a_complete_span() {
    use crate::patterns::fields::parse_destructure_fields;

    let source_id = SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let mut parse = |source: &str| {
        let tokens = Lexer::new(source).tokenize().expect("pattern tokens");
        let input = Input::new(source_id, &tokens, &mut trees);
        parse_destructure_fields(&mut trees, input).map(|(pattern, _)| pattern.fields)
    };
    let previous = parse("{ prefix }").expect("previous pattern");
    assert!(parse("{ header, payload as }").is_err());
    assert!(parse("{ header, payload; selected: }").is_err());
    let fields = parse("{ header, payload }").expect("complete pattern");
    let empty = parse("{ .. }").expect("rest only");
    assert!(!empty.start().is_valid());
    assert!(trees.expressions.match_fields(empty).is_empty());
    assert_eq!(
        fields.start().arena_index(),
        previous.start().arena_index() + 1
    );
    let [header, payload] = trees.expressions.match_fields(fields) else {
        panic!("expected two fields after the refused patterns");
    };
    assert_eq!(header.member.as_str(&trees), "header");
    assert_eq!(payload.member.as_str(&trees), "payload");
}

#[test]
fn refused_proof_selector_suffix_leaves_the_next_span_contiguous() {
    use crate::patterns::fields::parse_destructure_fields;

    let source_id = SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let mut parse = |source: &str| {
        let tokens = Lexer::new(source).tokenize().expect("selector tokens");
        let input = Input::new(source_id, &tokens, &mut trees);
        parse_destructure_fields(&mut trees, input).map(|(fields, _)| fields.proof_selectors)
    };
    let first = parse("{; selected }").expect("first arm");
    assert!(parse("{; left, right: }").is_err());
    assert!(parse("{; left, right, left }").is_err());
    assert!(parse("{; left, right").is_err());
    let empty = parse("{; }").expect("empty selector list");
    assert!(!empty.start().is_valid());
    let next = parse("{; selected: local, checked, }").expect("next arm");
    assert_eq!(next.start().arena_index(), first.start().arena_index() + 1);
    let [original] = trees.statements.outcome_proof_selectors(first) else {
        panic!("expected the first selector to survive rollback");
    };
    assert_eq!(original.binding.as_str(&trees), "selected");
    let [renamed, shorthand] = trees.statements.outcome_proof_selectors(next) else {
        panic!("expected two selectors after rollback");
    };
    assert_eq!(renamed.binding.as_str(&trees), "local");
    assert_eq!(shorthand.binding.as_str(&trees), "checked");
}

#[test]
fn value_match_keeps_proof_selectors_on_each_destructure() {
    let trees = crate::tests::parse_source(
        "machine inspect() { match result { Outcome::Success { payload; selected: local, shorthand, } if local -> payload, Outcome::Failure { ; selected } -> selected, Outcome::Empty { ; } -> 0 } }",
    );
    let dispatch = trees
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) => Some(dispatch),
            ExpressionNode::Block(_)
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
        .expect("value match");
    let [success, failure, empty] = trees.expressions.match_arms(dispatch.arms) else {
        panic!("expected three result arms");
    };
    let selectors = |arm: &syntax_trees::expression::TableMatchArm| {
        let [MatchPattern::Destructure(pattern)] = trees.expressions.match_patterns(arm.patterns)
        else {
            panic!("expected a result pattern");
        };
        trees
            .statements
            .outcome_proof_selectors(pattern.proof_selectors)
    };
    let [explicit, shorthand] = selectors(success) else {
        panic!("expected two proof selectors");
    };
    assert_eq!(explicit.output_field.as_str(&trees), "selected");
    assert_eq!(explicit.binding.as_str(&trees), "local");
    assert_eq!(shorthand.binding.as_str(&trees), "shorthand");
    assert!(matches!(
        trees.expressions.expression(success.value),
        ExpressionNode::Member(_)
    ));
    let [reused] = selectors(failure) else {
        panic!("expected one proof selector");
    };
    assert_eq!(reused.binding.as_str(&trees), "selected");
    assert!(selectors(empty).is_empty());
}

#[test]
fn value_match_rejects_empty_dispatch_and_duplicate_bindings() {
    for source in [
        "match value {}",
        "match value { 0 -> 1, _ -> match other {} }",
        "match value { Record { first as same, second as same } -> same, _ -> 0 }",
        "match value { Record { first as same; selected: same } -> same, _ -> 0 }",
    ] {
        let tokens = Lexer::new(source).tokenize().expect("tokens");
        let mut trees = syntax_trees::SyntaxTrees::new(SourceId::default());

        let input = Input::new(SourceId::default(), &tokens, &mut trees);
        let error = parse_expression_handle(&mut trees, input)
            .err()
            .expect("empty dispatch or duplicate bindings reject");
        crate::tests::expect_error(
            &error,
            if source.contains("Record") {
                "introduced more than once"
            } else {
                "at least one arm"
            },
        );
    }
}

#[test]
fn pattern_duplicates_use_bound_names_across_fields_and_proof_aliases() {
    for pattern in ["{ left as item, right as item }", "(item, _, item)"] {
        let source = format!("machine inspect() {{ let {pattern} = data_value; }}");
        let error = crate::tests::parse_error(&source);
        crate::tests::expect_error(
            &error,
            "pattern binding `item` is introduced more than once in this pattern",
        );
    }
    let error = crate::tests::parse_error(
        "machine inspect() { transition result { Outcome::Success { value as item; selected: item } -> {} } }",
    );
    crate::tests::expect_error(
        &error,
        "pattern binding `item` is introduced more than once in this arm",
    );
    crate::tests::parse_source(
        "machine inspect() { let { left as _, right as _, item, items } = data_value; let (first, _, _, firsts) = pair; }",
    );
}

#[test]
fn last_proof_alias_must_differ_from_the_last_payload_field() {
    let trees = crate::tests::parse_source(
        "machine inspect() { transition result { Outcome::Success { source, destination, sequence, priority, length, checksum, version, timestamp, owner, label, route, signature, payload; authenticated, authorized, validated, delivered, verified, accepted, selected: payload_proof } -> {} } }",
    );
    let machine = crate::tests::root_machine(&trees, "inspection machine");
    let state = crate::tests::entry_state(&trees, machine);
    let dispatch = crate::tests::dispatch(&trees, trees.items.statements(state.statements)[0]);
    let [success] = dispatch.arms.as_ref() else {
        panic!("expected one success arm");
    };
    let MatchPattern::Destructure(pattern) = success.patterns[0].pattern else {
        panic!("expected a success pattern");
    };
    assert_eq!(pattern.fields.len(), 13);
    let selectors = trees
        .statements
        .outcome_proof_selectors(success.proof_selectors());
    assert_eq!(selectors.len(), 7);
    assert_eq!(selectors[6].binding.as_str(&trees), "payload_proof");

    let duplicate_alias = crate::tests::parse_error(
        "machine inspect() { transition result { Outcome::Success { source, destination, sequence, priority, length, checksum, version, timestamp, owner, label, route, signature, payload; authenticated, authorized, validated, delivered, verified, accepted, selected: payload } -> {} } }",
    );
    crate::tests::expect_error(
        &duplicate_alias,
        "pattern binding `payload` is introduced more than once in this arm",
    );
}

#[test]
fn dispatch_accepts_single_and_guarded_arms_with_optional_trailing_commas() {
    for keyword in ["match", "transition"] {
        for arms in [
            "_ -> 1",
            "_ -> 1,",
            "Flag { tag } if tag -> 1, _ -> 2",
            "Flag { tag } if tag -> 1, _ -> 2,",
        ] {
            let source =
                format!("machine choose(value: Flag) -> i64 {{ {keyword} value {{ {arms} }} }}");
            crate::tests::parse_source(&source);
        }
    }

    for source in [
        "machine choose() { transition { ready(1, 2) -> {}, _ -> again(1, 2), } }",
        "machine choose() { transition { (ready(1, 2)) -> {}, _ -> {} } }",
        "machine choose() { transition { (ready(),) -> {}, _ -> {} } }",
        "machine choose(flag: Flag, count: i64) { transition (flag, count) { (Flag { tag }, _) if tag -> again(), (_, _) -> {} } }",
    ] {
        crate::tests::parse_source(source);
    }
}

#[test]
fn dispatch_rejects_missing_or_doubled_arm_commas_at_the_offending_token() {
    for keyword in ["match", "transition"] {
        for (separator, expected_error) in [
            (" /* next */ ", "expected `,` between arms"),
            (", /* next */ ,", "expected an arm or `}` after `,`"),
        ] {
            let source = format!(
                "machine choose(count: i64) -> i64 {{ {keyword} count {{ 1 -> 2{separator}_ -> 3 }} }}"
            );
            let error = crate::tests::parse_error(&source);
            crate::tests::expect_error(&error, expected_error);
            let following_arm = source.find("_ -> 3").unwrap();
            let offending_token = if separator.ends_with(',') {
                following_arm - 1
            } else {
                following_arm
            };
            assert_eq!(
                error.source_span.span,
                source_text::Span::new(offending_token, offending_token + 1),
                "{source}"
            );
        }
    }
}

#[test]
fn nested_transition_tests_outer_fields_before_shadowing_proof_aliases() {
    use syntax_trees::expression::MatchFieldAction;

    // Inspect the parsed names before resolution checks proof use and redeclarations.
    let source = "match record {
        Outer { expected, local } -> {
            transition result {
                Outcome::Success { tag: expected, value: local; selected: local } if local -> local,
                _ -> local
            }
        }
    }";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let source_id = SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut trees);
    let (expression, rest) = parse_expression_handle(&mut trees, input).unwrap();
    assert!(rest.is_empty());
    let table = &trees.expressions;
    let ExpressionNode::Match(outer) = table.expression(expression) else {
        panic!("outer match");
    };
    let ExpressionNode::Block(block) = table.expression(table.match_arms(outer.arms)[0].value)
    else {
        panic!("block arm");
    };
    let statement = trees.statements.block_statements(block.statements)[0];
    let dispatch = crate::tests::dispatch(&trees, statement);
    let [success, fallback] = dispatch.arms.as_ref() else {
        panic!("two arms")
    };
    let MatchPattern::Destructure(pattern) = success.patterns[0].pattern else {
        panic!("case pattern")
    };
    let fields = table.match_fields(pattern.fields);
    assert_eq!(fields.len(), 2);
    for (field, name) in fields.iter().zip(["expected", "local"]) {
        let MatchFieldAction::Equal(expected) = field.action else {
            panic!("field equality");
        };
        assert!(matches!(
            table.expression(expected),
            ExpressionNode::Member(member_handle)
                if table.member(*member_handle).member.as_str(&trees) == name
        ));
    }
    let target = |arm: &syntax_trees::statement::DispatchArm| {
        trees
            .statements
            .transition_target(arm.target)
            .expression()
            .unwrap()
    };
    for local in [pattern.guard, target(success)] {
        assert!(
            matches!(table.expression(local), ExpressionNode::Name { members, .. }
            if table.identifier_path_members(*members)[0].as_str(&trees) == "local")
        );
    }
    assert!(matches!(
        table.expression(target(fallback)),
        ExpressionNode::Member(member_handle)
            if table.member(*member_handle).member.as_str(&trees) == "local"
    ));
}

#[test]
fn nested_arm_bindings_restore_the_enclosing_scope_before_each_fallback() {
    let source = "match packet { Packet { payload, valid } if valid -> match payload { Entry { payload } if payload -> payload, _ -> payload }, _ -> payload }";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let source_id = SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut trees);
    let (expression, rest) = parse_expression_handle(&mut trees, input).unwrap();
    assert!(rest.is_empty());
    let table = &trees.expressions;
    let dispatch = |expression| {
        let ExpressionNode::Match(dispatch) = table.expression(expression) else {
            panic!("expected match");
        };
        let [capture] = table.match_captures(*dispatch) else {
            panic!("expected one subject");
        };
        let [selected, fallback] = table.match_arms(dispatch.arms) else {
            panic!("expected a guarded arm and a fallback");
        };
        (*capture, selected, fallback)
    };
    let projection = |expression| {
        let ExpressionNode::Member(member_handle) = table.expression(expression) else {
            panic!("expected a field projection");
        };
        let member = table.member(*member_handle);
        let ExpressionNode::SavedSubject(saved) = table.expression(member.receiver) else {
            panic!("expected a saved subject");
        };
        (saved.capture, member.member.as_str(&trees))
    };
    let (outer, selected, fallback) = dispatch(expression);
    let (inner, nested, nested_fallback) = dispatch(selected.value);
    assert_eq!(projection(selected.guard), (outer, "valid"));
    assert_eq!(
        projection(table.match_subject(inner).subject),
        (outer, "payload")
    );
    assert_eq!(projection(nested.guard), (inner, "payload"));
    assert_eq!(projection(nested.value), (inner, "payload"));
    assert_eq!(projection(nested_fallback.value), (outer, "payload"));
    assert!(matches!(
        table.expression(fallback.value),
        ExpressionNode::Name { .. }
    ));
}

#[test]
fn bound_values_keep_nested_fields_and_operands_contiguous() {
    let trees = crate::tests::parse_source(
        "machine pack() { match packet { selected -> Envelope { prefix: selected, payload: Pair { tag: 0, content: combine(selected, [selected, 1], selected), .. }, suffix: selected } } }",
    );
    let table = &trees.expressions;
    let dispatch = table
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) => Some(*dispatch),
            ExpressionNode::Block(_)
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
        .expect("match");
    let capture = table.match_captures(dispatch)[0];
    let literal = |handle| {
        let ExpressionNode::StructLiteral(record_handle) = table.expression(handle) else {
            panic!("expected a record literal");
        };
        table.struct_literal(*record_handle)
    };
    let envelope = literal(table.match_arms(dispatch.arms)[0].value);
    let [prefix, payload, suffix] = table.struct_fields(envelope.fields) else {
        panic!("expected three envelope fields");
    };
    let pair = literal(payload.value);
    assert!(pair.zero_omitted_fields && !envelope.zero_omitted_fields);
    let [tag, content] = table.struct_fields(pair.fields) else {
        panic!("expected two pair fields");
    };
    assert_eq!(
        [prefix, payload, suffix, tag, content].map(|field| field.name.as_str(&trees)),
        ["prefix", "payload", "suffix", "tag", "content"]
    );
    let ExpressionNode::Call(call) = table.expression(content.value) else {
        panic!("expected the nested call");
    };
    let [first, array, last] = table.expression_handles(call.arguments) else {
        panic!("expected three arguments");
    };
    let ExpressionNode::ArrayLiteral(elements) = table.expression(*array) else {
        panic!("expected an array in the middle argument");
    };
    let [element, constant] = table.expression_handles(*elements) else {
        panic!("expected two array elements");
    };
    for handle in [prefix.value, *first, *element, *last, suffix.value] {
        let ExpressionNode::SavedSubject(saved) = table.expression(handle) else {
            panic!("expected a reference to the captured packet");
        };
        assert_eq!(saved.capture, capture);
    }
    assert!(matches!(
        table.expression(tag.value),
        ExpressionNode::Integer(_)
    ));
    assert!(matches!(
        table.expression(*constant),
        ExpressionNode::Integer(_)
    ));
}

#[test]
fn rewritten_match_rows_survive_a_nested_arm_between_changes() {
    let trees = crate::tests::parse_source(
        "machine choose() { match packet { selected -> match category { 0 -> 0, selected + 1 -> selected, 2 -> match flag { selected + 2 -> selected, _ -> 3 }, _ -> selected } } }",
    );
    let table = &trees.expressions;
    let outer = table
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) if dispatch.arms.len() == 1 => Some(*dispatch),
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
        .expect("outer match");
    let capture = table.match_captures(outer)[0];
    let arms = |handle| {
        let ExpressionNode::Match(dispatch) = table.expression(handle) else {
            panic!("expected a nested match");
        };
        table.match_arms(dispatch.arms)
    };
    let [unchanged, selected, nested, fallback] = arms(table.match_arms(outer.arms)[0].value)
    else {
        panic!("expected four arms in source order");
    };
    let [inner, default] = arms(nested.value) else {
        panic!("expected the two innermost arms");
    };
    let original = table
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) if dispatch.arms.len() == 4 => {
                Some(table.match_arms(dispatch.arms))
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
        .expect("original arms");
    assert_eq!(&original[0], unchanged);
    assert_ne!(original[1].patterns, selected.patterns);
    assert!(matches!(
        table.expression(original[1].value),
        ExpressionNode::Name { .. }
    ));
    assert_eq!(original[2].patterns, nested.patterns);
    assert_ne!(original[2].value, nested.value);
    assert!(matches!(
        table.expression(original[3].value),
        ExpressionNode::Name { .. }
    ));
    let assert_saved = |handle| {
        let ExpressionNode::SavedSubject(saved) = table.expression(handle) else {
            panic!("expected the outer binding");
        };
        assert_eq!(saved.capture, capture);
    };
    for arm in [selected, inner] {
        let [MatchPattern::Value(test)] = table.match_patterns(arm.patterns) else {
            panic!("expected a value pattern");
        };
        let ExpressionNode::Binary(sum) = table.expression(*test) else {
            panic!("expected an addition");
        };
        assert_saved(sum.left);
        assert_saved(arm.value);
    }
    assert_saved(fallback.value);
    assert!(matches!(
        table.expression(unchanged.value),
        ExpressionNode::Integer(_)
    ));
    assert!(matches!(
        table.expression(default.value),
        ExpressionNode::Integer(_)
    ));
}

#[test]
fn shadowed_binding_keeps_the_original_nested_match() {
    let trees = crate::tests::parse_source(
        "machine choose() { match packet { selected -> match other { selected -> selected, _ -> 0 } } }",
    );
    let table = &trees.expressions;
    let mut matches = table
        .iter_expressions()
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Match(dispatch) => Some((handle, *dispatch)),
            ExpressionNode::Block(_)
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
        });
    let (inner_handle, inner) = matches.next().expect("inner match");
    let (_, outer) = matches.next().expect("outer match");
    assert!(matches.next().is_none(), "unchanged match was copied");
    let [outer_arm] = table.match_arms(outer.arms) else {
        panic!("expected one outer arm");
    };
    assert_eq!(outer_arm.value, inner_handle);
    let [selected, fallback] = table.match_arms(inner.arms) else {
        panic!("expected both inner arms");
    };
    let ExpressionNode::SavedSubject(saved) = table.expression(selected.value) else {
        panic!("expected the inner subject");
    };
    assert_eq!(table.match_captures(inner), &[saved.capture]);
    assert_ne!(table.match_captures(outer), &[saved.capture]);
    assert!(matches!(
        table.expression(fallback.value),
        ExpressionNode::Integer(_)
    ));
}

#[test]
fn nested_match_restores_each_enclosing_capture() {
    let trees = crate::tests::parse_source(
        "machine choose() { match packet { selected -> match selected { payload -> [match payload { item -> item }, payload, selected] } } }",
    );
    let table = &trees.expressions;
    let outer = table
        .iter_expressions()
        .filter_map(|(handle, node)| matches!(node, ExpressionNode::Match(_)).then_some(handle))
        .last()
        .expect("outer match");
    let dispatch = |expression| {
        let ExpressionNode::Match(value) = table.expression(expression) else {
            panic!("expected a match expression");
        };
        (
            table.match_captures(*value)[0],
            table.match_arms(value.arms)[0].value,
        )
    };
    let saved_capture = |expression| {
        let ExpressionNode::SavedSubject(saved) = table.expression(expression) else {
            panic!("expected a saved subject");
        };
        saved.capture
    };
    let (selected, middle) = dispatch(outer);
    let (payload, array) = dispatch(middle);
    let ExpressionNode::ArrayLiteral(elements) = table.expression(array) else {
        panic!("expected the result array");
    };
    let [nested, payload_read, selected_read] = table.expression_handles(*elements) else {
        panic!("expected three array elements");
    };
    let (item, item_read) = dispatch(*nested);
    assert_eq!(
        saved_capture(table.match_subject(payload).subject),
        selected
    );
    assert_eq!(saved_capture(table.match_subject(item).subject), payload);
    assert_eq!(saved_capture(item_read), item);
    assert_eq!(saved_capture(*payload_read), payload);
    assert_eq!(saved_capture(*selected_read), selected);
}

#[test]
fn nested_match_reuses_the_unaffected_tuple_subject() {
    let trees = crate::tests::parse_source(
        "machine choose() { match packet { selected -> match (other, selected) { (first, second) -> first + second } } }",
    );
    let table = &trees.expressions;
    let mut tuples = table.iter_expressions().filter_map(|(_, node)| match node {
        ExpressionNode::Match(dispatch) if dispatch.subjects.len() == 2 => Some(*dispatch),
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
    });
    let original = tuples.next().expect("authored tuple");
    let rewritten = tuples.next().expect("tuple reading the outer binding");
    let [first, second] = table.match_captures(rewritten) else {
        panic!("expected both tuple subjects");
    };
    let original_captures = table.match_captures(original);
    assert_eq!(*first, original_captures[0]);
    assert_ne!(*second, original_captures[1]);
    let arm = table.match_arms(rewritten.arms)[0];
    let ExpressionNode::Binary(sum) = table.expression(arm.value) else {
        panic!("expected the sum of both bindings");
    };
    for (operand, capture) in [(sum.left, first), (sum.right, second)] {
        let ExpressionNode::SavedSubject(saved) = table.expression(operand) else {
            panic!("expected a saved tuple subject");
        };
        assert_eq!(saved.capture, *capture);
    }
}

#[test]
fn nested_matches_keep_each_saved_subject_in_its_own_scope() {
    let source = "match read() {
        outer_value -> match (outer_value, match outer_value { inner_value -> inner_value }) {
            (first, second) -> first + second
        }
    }";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let source_id = SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut trees);
    let (expression, rest) = parse_expression_handle(&mut trees, input).unwrap();
    assert!(rest.is_empty());
    let table = &trees.expressions;
    let dispatch = |expression| {
        let ExpressionNode::Match(value) = table.expression(expression) else {
            panic!("expected a nested match");
        };
        (
            table.match_captures(*value),
            table.match_arms(value.arms)[0].value,
        )
    };
    let saved_capture = |expression| {
        let ExpressionNode::SavedSubject(saved) = table.expression(expression) else {
            panic!("expected a reference to a saved subject");
        };
        saved.capture
    };
    let ([outer], tuple) = dispatch(expression) else {
        panic!("one outer subject")
    };
    let ([first, second], sum) = dispatch(tuple) else {
        panic!("two tuple subjects")
    };
    assert_eq!(saved_capture(table.match_subject(*first).subject), *outer);
    let ([inner], inner_value) = dispatch(table.match_subject(*second).subject) else {
        panic!("one inner subject");
    };
    assert_eq!(saved_capture(table.match_subject(*inner).subject), *outer);
    assert_eq!(saved_capture(inner_value), *inner);
    let ExpressionNode::Binary(sum) = table.expression(sum) else {
        panic!("sum of both bindings")
    };
    assert_eq!(saved_capture(sum.left), *first);
    assert_eq!(saved_capture(sum.right), *second);
}

#[test]
fn tuple_record_fields_bind_after_sibling_tests() {
    use syntax_trees::expression::MatchFieldAction;

    let trees = crate::tests::parse_source(
        "machine choose() { match packet { selected -> match (left, right) { (Pair { payload as selected, ignored as _, .. }, Status::Ready { code: selected, valid }) if valid -> selected, _ -> selected } } }",
    );
    let table = &trees.expressions;
    let outer = table
        .iter_expressions()
        .filter_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) => Some(*dispatch),
            ExpressionNode::Block(_)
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
        .last()
        .expect("outer match");
    let enclosing = table.match_captures(outer)[0];
    let ExpressionNode::Match(tuple) = table.expression(table.match_arms(outer.arms)[0].value)
    else {
        panic!("expected a tuple match");
    };
    let [first, second] = table.match_captures(*tuple) else {
        panic!("expected two subjects");
    };
    let [records, fallback] = table.match_arms(tuple.arms) else {
        panic!("expected a record row and fallback");
    };
    let [
        MatchPattern::Destructure(pair),
        MatchPattern::Destructure(status),
    ] = table.match_patterns(records.patterns)
    else {
        panic!("expected two record patterns");
    };
    assert!(pair.has_rest && !status.has_rest);
    assert!(matches!(
        table.match_fields(pair.fields)[1].action,
        MatchFieldAction::Waive
    ));
    let MatchFieldAction::Equal(expected) = table.match_fields(status.fields)[0].action else {
        panic!("expected a field test");
    };
    for read in [expected, fallback.value] {
        let ExpressionNode::SavedSubject(saved) = table.expression(read) else {
            panic!("expected an enclosing subject");
        };
        assert_eq!(saved.capture, enclosing);
    }
    for (read, capture, head, name) in [
        (records.guard, second, status.head, "valid"),
        (records.value, first, pair.head, "payload"),
    ] {
        let ExpressionNode::Member(member_handle) = table.expression(read) else {
            panic!("expected a bound field");
        };
        let member = table.member(*member_handle);
        assert_eq!(member.member.as_str(&trees), name);
        let ExpressionNode::SavedSubject(saved) = table.expression(member.receiver) else {
            panic!("expected the field's saved subject");
        };
        assert_eq!((saved.capture, saved.pattern_head), (*capture, head));
    }
}

#[test]
fn tuple_components_keep_nested_rows_and_enclosing_bindings() {
    let trees = crate::tests::parse_source(
        "machine choose() { match packet { selected -> match (left, right) { (selected, selected + 1) -> selected, (_, match flag { 0 -> 1, _ -> 2 }) -> selected } } }",
    );
    let table = &trees.expressions;
    let outer = table
        .iter_expressions()
        .filter_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) => Some(*dispatch),
            ExpressionNode::Block(_)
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
        .last()
        .expect("outer match");
    let enclosing = table.match_captures(outer)[0];
    let ExpressionNode::Match(pair) = table.expression(table.match_arms(outer.arms)[0].value)
    else {
        panic!("expected the tuple match");
    };
    let [bound, nested] = table.match_arms(pair.arms) else {
        panic!("expected two tuple rows");
    };
    let [MatchPattern::Destructure(_), MatchPattern::Value(test)] =
        table.match_patterns(bound.patterns)
    else {
        panic!("expected a binding followed by a value");
    };
    let ExpressionNode::Binary(sum) = table.expression(*test) else {
        panic!("expected the component test");
    };
    let saved_capture = |expression| {
        let ExpressionNode::SavedSubject(saved) = table.expression(expression) else {
            panic!("expected a saved subject");
        };
        saved.capture
    };
    assert_eq!(saved_capture(sum.left), enclosing);
    assert_eq!(saved_capture(bound.value), table.match_captures(*pair)[0]);
    assert_eq!(saved_capture(nested.value), enclosing);
    let [MatchPattern::Wildcard, MatchPattern::Value(inner)] =
        table.match_patterns(nested.patterns)
    else {
        panic!("expected a wildcard and a nested match");
    };
    assert!(matches!(table.expression(*inner), ExpressionNode::Match(_)));
}

#[test]
fn tuple_value_rows_keep_ordered_subjects_and_a_separate_guard() {
    let source = "match (first(), second()) { (0, _) if ready() -> selected(), _ -> fallback() }";
    let source_id = SourceId::default();
    let tokens = Lexer::new(source).tokenize().expect("tokens");
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut trees);
    let (expression, rest) = parse_expression_handle(&mut trees, input).expect("tuple match");
    assert!(rest.is_empty());
    let table = &trees.expressions;
    let ExpressionNode::Match(dispatch) = table.expression(expression) else {
        panic!("match")
    };
    let calls: Vec<_> = table
        .match_subject_values(*dispatch)
        .map(|value| {
            let ExpressionNode::Call(call) = table.expression(value) else {
                panic!("subject call")
            };
            call.target.as_str(&trees)
        })
        .collect();
    assert_eq!(calls, ["first", "second"]);
    let [row, fallback] = table.match_arms(dispatch.arms) else {
        panic!("two rows")
    };
    assert!(matches!(
        table.match_patterns(row.patterns),
        [MatchPattern::Value(_), MatchPattern::Wildcard]
    ));
    let ExpressionNode::Call(guard) = table.expression(row.guard) else {
        panic!("row guard")
    };
    assert_eq!(guard.target.as_str(&trees), "ready");
    assert!(fallback.patterns.is_empty() && !fallback.guard.is_valid());
    assert!(row.source_span.span.end <= fallback.source_span.span.start);
}

#[test]
fn single_subject_rows_keep_parenthesized_values_and_guarded_wildcards_distinct() {
    let source = "match input { (1) -> 10, (_) if ready() -> 20, _ -> 30 }";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let source_id = SourceId::default();
    let mut trees = syntax_trees::SyntaxTrees::new(source_id);
    let input = Input::new(source_id, &tokens, &mut trees);
    let (expression, rest) = parse_expression_handle(&mut trees, input).unwrap();
    assert!(rest.is_empty());
    let table = &trees.expressions;
    let ExpressionNode::Match(dispatch) = table.expression(expression) else {
        panic!("expected a match")
    };
    let [value, guarded, fallback] = table.match_arms(dispatch.arms) else {
        panic!("expected three arms")
    };
    assert!(matches!(
        table.match_patterns(value.patterns),
        [MatchPattern::Value(handle)] if handle.is_valid()
    ));
    assert!(!value.guard.is_valid());
    assert!(guarded.patterns.is_empty());
    assert!(matches!(
        table.expression(guarded.guard),
        ExpressionNode::Call(_)
    ));
    assert!(fallback.patterns.is_empty() && !fallback.guard.is_valid());
}

#[test]
fn positional_match_projections_keep_their_subject_and_position() {
    let trees = crate::tests::parse_source(
        "machine choose() { match (left, right) { ((_, payload, ..), (ready,)) if ready -> payload, _ -> payload } }",
    );
    let table = &trees.expressions;
    let dispatch = table
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) => Some(*dispatch),
            ExpressionNode::Block(_)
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
        .expect("tuple match");
    let [first, second] = table.match_captures(dispatch) else {
        panic!("expected two subjects");
    };
    let [records, fallback] = table.match_arms(dispatch.arms) else {
        panic!("expected a record row and a fallback");
    };
    let [
        MatchPattern::Destructure(left),
        MatchPattern::Destructure(right),
    ] = table.match_patterns(records.patterns)
    else {
        panic!("expected two positional records");
    };
    assert!(left.has_rest && !right.has_rest);
    assert_eq!(left.fields.len(), 3);
    assert_eq!(right.fields.len(), 1);
    assert_eq!(
        table.match_fields(left.fields)[2].selector,
        language_core::PatternSelector::Rest
    );
    for (read, capture, position) in [(records.guard, second, 0), (records.value, first, 1)] {
        let ExpressionNode::Member(member_handle) = table.expression(read) else {
            panic!("expected a positional projection");
        };
        let member = table.member(*member_handle);
        assert_eq!(member.position, Some(position));
        assert_eq!(member.member.as_str(&trees), "");
        let ExpressionNode::SavedSubject(saved) = table.expression(member.receiver) else {
            panic!("expected a saved subject");
        };
        assert_eq!(saved.capture, *capture);
        assert!(!saved.pattern_head.is_valid());
    }
    assert!(matches!(
        table.expression(fallback.value),
        ExpressionNode::Name { .. }
    ));
}

#[test]
fn a_single_subject_keeps_empty_and_comma_separated_patterns_positional() {
    let trees = crate::tests::parse_source(
        "machine choose() { match input { () -> 1, (item, _) -> item, (..) -> 2, (limit) -> 3, _ -> 4 } }",
    );
    let table = &trees.expressions;
    let dispatch = table
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Match(dispatch) => Some(*dispatch),
            ExpressionNode::Block(_)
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
        .unwrap();
    let [empty, pair, rest, grouped, fallback] = table.match_arms(dispatch.arms) else {
        panic!("expected three positional arms, a grouped value and a wildcard")
    };
    for (arm, count) in [(empty, 0), (pair, 2), (rest, 1)] {
        let [MatchPattern::Destructure(pattern)] = table.match_patterns(arm.patterns) else {
            panic!("expected a positional pattern")
        };
        assert_eq!(pattern.fields.len(), count);
    }
    assert!(matches!(
        table.expression(pair.value),
        ExpressionNode::Member(member_handle) if table.member(*member_handle).position == Some(0)
    ));
    assert!(matches!(
        table.match_patterns(grouped.patterns),
        [MatchPattern::Value(_)]
    ));
    assert!(fallback.patterns.is_empty());
    let error = crate::tests::parse_error("machine choose() { match input { (1,) -> 1 } }");
    crate::tests::expect_error(&error, "positional patterns only allow bindings");
}

#[test]
fn a_value_row_must_pair_each_pattern_with_one_subject() {
    for (row, diagnostic) in [
        ("1", "pattern arity 1 does not match subject arity 2"),
        ("(1)", "pattern arity 1 does not match subject arity 2"),
        ("(1, 2, 3)", "more than the 2 components"),
        (
            "((item, item), _)",
            "pattern binding `item` is introduced more than once in this pattern",
        ),
        (
            "((item,), (item,))",
            "tuple destructure binding `item` is introduced by more than one subject; rename one binding with `as`",
        ),
        (
            "((.., item), _)",
            "`..` waives the remaining components, so it is the last thing in a positional pattern",
        ),
        (
            "((1,), _)",
            "positional patterns only allow bindings, `_`, or a trailing `..`; use `Type { field: value, .. }` to match a field value",
        ),
        (
            "(Pair { value, other as value }, _)",
            "pattern binding `value` is introduced more than once in this arm",
        ),
        (
            "(Pair { value }, Status { code as value })",
            "tuple destructure binding `value` is introduced by more than one subject; rename one binding with `as`",
        ),
        (
            "(value, Status { code as value })",
            "tuple destructure binding `value` is introduced by more than one subject; rename one binding with `as`",
        ),
        (
            "(Success { payload; selected: payload }, _)",
            "pattern binding `payload` is introduced more than once in this arm",
        ),
        (
            "(Success { ; selected }, _)",
            "outcome proof selectors are only allowed on a single exact result-case arm",
        ),
        (
            "(item, item)",
            "tuple destructure binding `item` is introduced by more than one subject",
        ),
        (
            "(First { value }, Second { value })",
            "introduced by more than one subject",
        ),
    ] {
        let source = format!("match (left, right) {{ {row} -> 1, _ -> 0 }}");
        let source_id = SourceId::default();
        let tokens = Lexer::new(&source).tokenize().expect("tokens");
        let mut trees = syntax_trees::SyntaxTrees::new(source_id);
        let input = Input::new(source_id, &tokens, &mut trees);
        let error = parse_expression_handle(&mut trees, input)
            .err()
            .expect("invalid row");
        crate::tests::expect_error(&error, diagnostic);
    }
}
