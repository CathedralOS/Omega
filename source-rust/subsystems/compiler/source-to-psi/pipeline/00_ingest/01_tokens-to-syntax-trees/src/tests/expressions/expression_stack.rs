// Tests the iterative expression and type-reference frame loops, operator precedence, policy suffixes, call acknowledgements, casts, and nesting-depth limits.

use crate::expressions::parse::parse_expression_handle;
use crate::frontend_fixture::Lexer;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchPattern, UnaryOperator,
};

#[test]
fn nested_negation_keeps_the_float_literal_and_its_format() {
    let tokens = Lexer::new("-(-1.25e+1f32)").tokenize().unwrap();
    let source = source_text::SourceId::default();
    let mut parsed = SyntaxTrees::new(source);
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = crate::token_input::cursor::Input::new(source, &tokens, &structure, &mut parsed);
    let (handle, rest) = parse_expression_handle(&mut parsed, input).unwrap();
    assert!(rest.is_empty());
    let ExpressionNode::Float(spelling) = parsed.expressions.expression(handle) else {
        panic!("nested signs should fold to a float literal")
    };
    assert_eq!(spelling.as_str(&parsed), "1.25e+1f32");
    let literal = spelling.literal(&parsed).unwrap();
    assert_eq!(literal.landing(), Some(numeric_literals::FloatFormat::F32));
    assert_eq!(literal.value_f32(), 12.5);
}

#[test]
fn nested_aggregates_and_grouped_unary_prefixes_use_the_default_stack() {
    let value = (0..64).fold("compute(source)".to_owned(), |value, _| {
        format!("~({value})")
    });
    let mut value = format!("Layer0 {{ value: {value}, audit: compute(other) }}");
    for layer in 1..=8 {
        value = format!("Layer{layer} {{ children: [{value}], audit: compute(other) }}");
    }
    let tokens = Lexer::new(&value)
        .tokenize()
        .expect("tokenize nested values");
    let mut parsed = syntax_trees::SyntaxTrees::new(source_text::SourceId::default());

    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = crate::token_input::cursor::Input::new(
        source_text::SourceId::default(),
        &tokens,
        &structure,
        &mut parsed,
    );
    let (_, rest) = parse_expression_handle(&mut parsed, input)
        .expect("parse nested values on the default stack");
    assert!(rest.is_empty());
    let count = |predicate: fn(&ExpressionNode) -> bool| {
        parsed
            .expressions
            .iter_expressions()
            .filter(|(_, expression)| predicate(expression))
            .count()
    };
    assert_eq!(
        count(|expression| matches!(expression, ExpressionNode::Unary(_))),
        64
    );
    assert_eq!(
        count(|expression| matches!(expression, ExpressionNode::StructLiteral(_))),
        9
    );
    assert_eq!(
        count(|expression| matches!(expression, ExpressionNode::ArrayLiteral(_))),
        8
    );
    assert_eq!(
        count(|expression| matches!(expression, ExpressionNode::Call(_))),
        10
    );
}

fn parse_expression(source: &str) -> (SyntaxTrees, ExpressionHandle) {
    let source_id = source_text::SourceId::default();
    let tokens = Lexer::new(source).tokenize().expect("tokenize expression");
    let mut parsed = SyntaxTrees::new(source_id);

    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = crate::token_input::cursor::Input::new(source_id, &tokens, &structure, &mut parsed);
    let (expression, rest) = parse_expression_handle(&mut parsed, input).expect("parse expression");
    assert!(
        rest.is_empty(),
        "expression must consume all input: {source}"
    );
    (parsed, expression)
}

#[test]
fn utf16_literals_append_only_their_own_integer_handles() {
    let source =
        r#"[utf16"", utf16 /* gap */ "A\0\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80", utf16"Z"]"#;
    let (parsed, root) = parse_expression(source);
    let expressions = &parsed.expressions;
    let ExpressionNode::ArrayLiteral(outer) = expressions.expression(root) else {
        panic!("expected outer array");
    };
    let literals = expressions.expression_handles(*outer);
    let expected: [(&str, &[i64]); 3] = [
        (r#"utf16"""#, &[]),
        (
            r#"utf16 /* gap */ "A\0\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80""#,
            &[65, 0, 0xe9, 0x20ac, 0xd83d, 0xde00],
        ),
        (r#"utf16"Z""#, &[90]),
    ];
    assert_eq!(literals.len(), expected.len());
    for (&literal, (spelling, units)) in literals.iter().zip(expected) {
        let span = expressions.source_span(literal).span;
        assert_eq!(&source[span.start..span.end], spelling);
        let ExpressionNode::ArrayLiteral(elements) = expressions.expression(literal) else {
            panic!("expected UTF-16 array");
        };
        assert_eq!(elements.start().is_valid(), !units.is_empty());
        let handles = expressions.expression_handles(*elements);
        assert_eq!(handles.len(), units.len());
        for (&handle, &unit) in handles.iter().zip(units) {
            let ExpressionNode::Integer(value) = expressions.expression(handle) else {
                panic!("expected UTF-16 code unit");
            };
            assert_eq!(value.value_i64(), Some(unit));
        }
    }
}

#[test]
fn string_expressions_retain_decoded_bytes_and_quoted_spans() {
    let source = r#"data Buffers { count: [T; 18446744073709551616]; raw: [T; "\xFF\0"]; empty: [T; ""]; last: [T; "tail"] }"#;
    let parsed = crate::tests::parse_source(source);
    let expressions = &parsed.expressions;
    let mut strings = expressions
        .iter_expressions()
        .filter_map(|(handle, expression)| {
            let ExpressionNode::String(bytes) = expression else {
                return None;
            };
            let span = expressions.source_span(handle).span;
            Some((&source[span.start..span.end], bytes.as_ref()))
        });
    let expected: [(&str, &[u8]); 3] = [
        (r#""\xFF\0""#, &[255, 0]),
        (r#""""#, b""),
        (r#""tail""#, b"tail"),
    ];
    for literal in expected {
        assert_eq!(strings.next(), Some(literal));
    }
    assert_eq!(strings.next(), None);
}

#[test]
fn nested_static_arguments_keep_their_own_list() {
    let (trees, root) = parse_expression("encode::<Header,Buffer<Entry>,Footer>()");
    let ExpressionNode::Call(call) = trees.expressions.expression(root) else {
        panic!("expected an applied call");
    };
    let [header, buffer, footer] = call.machine_arguments.as_ref() else {
        panic!("expected three outer arguments");
    };
    assert_eq!(header.path[0].as_str(&trees), "Header");
    assert_eq!(buffer.path[0].as_str(&trees), "Buffer");
    assert_eq!(footer.path[0].as_str(&trees), "Footer");
    let application = buffer.application.as_ref().expect("buffer application");
    let [entry] = application.arguments.as_ref() else {
        panic!("expected one nested argument");
    };
    assert_eq!(entry.path[0].as_str(&trees), "Entry");
}

#[test]
fn nested_calls_and_arrays_publish_only_their_own_values() {
    let source =
        "outer(before, [head, inner(left, right; proof), [], tail /* gap */], empty(), after,)";
    let (parsed, root) = parse_expression(source);
    let expressions = &parsed.expressions;
    let spelling = |handle| {
        let span = expressions.source_span(handle).span;
        &source[span.start..span.end]
    };
    let ExpressionNode::Call(outer) = expressions.expression(root) else {
        panic!("expected outer call");
    };
    let &[before, array, empty, after] = expressions.expression_handles(outer.arguments) else {
        panic!("expected four outer arguments");
    };
    assert_eq!(spelling(before), "before");
    assert_eq!(spelling(after), "after");
    assert_eq!(
        spelling(array),
        "[head, inner(left, right; proof), [], tail /* gap */]"
    );
    let ExpressionNode::ArrayLiteral(elements) = expressions.expression(array) else {
        panic!("expected array argument");
    };
    let &[head, inner, nested, tail] = expressions.expression_handles(*elements) else {
        panic!("expected four array elements");
    };
    assert_eq!(spelling(head), "head");
    assert_eq!(spelling(tail), "tail");
    let ExpressionNode::Call(inner) = expressions.expression(inner) else {
        panic!("expected inner call");
    };
    let &[left, right] = expressions.expression_handles(inner.arguments) else {
        panic!("expected two inner arguments");
    };
    assert_eq!([spelling(left), spelling(right)], ["left", "right"]);
    assert_eq!(inner.evidence_arguments.len(), 1);
    assert_eq!(
        parsed
            .expressions
            .evidence_arguments(inner.evidence_arguments)[0]
            .as_str(&parsed),
        "proof"
    );
    let ExpressionNode::ArrayLiteral(nested) = expressions.expression(nested) else {
        panic!("expected nested array");
    };
    let ExpressionNode::Call(empty) = expressions.expression(empty) else {
        panic!("expected empty call");
    };
    for span in [*nested, empty.arguments] {
        assert!(span.is_empty());
        assert!(!span.start().is_valid());
    }
}

#[test]
fn each_dereference_follows_one_reference_after_field_selection() {
    let (syntax, mut expression) = parse_expression("$$record.view");
    for _ in 0..2 {
        let ExpressionNode::Unary(unary) = syntax.expressions.expression(expression) else {
            panic!("expected a dereference");
        };
        assert_eq!(unary.operator, UnaryOperator::Dereference);
        expression = unary.operand;
    }
    assert!(matches!(
        syntax.expressions.expression(expression),
        ExpressionNode::Member(_)
    ));
}

#[test]
fn operator_stack_retains_precedence_associativity_and_operator_spans() {
    let source = "a || b && c == (d < e | f ^ g & h << i + j * k - l / m % n >> o)";
    let (parsed, _) = parse_expression(source);
    let actual: Vec<_> = parsed
        .expressions
        .iter_expressions()
        .filter_map(|(handle, expression)| {
            let ExpressionNode::Binary(binary) = expression else {
                return None;
            };
            let span = parsed.expressions.source_span(handle).span;
            Some((binary.operator, &source[span.start..span.end]))
        })
        .collect();
    assert_eq!(
        actual,
        [
            (BinaryOperator::Multiply, "*"),
            (BinaryOperator::Add, "+"),
            (BinaryOperator::Divide, "/"),
            (BinaryOperator::Modulo, "%"),
            (BinaryOperator::Subtract, "-"),
            (BinaryOperator::ShiftLeft, "<<"),
            (BinaryOperator::ShiftRight, ">>"),
            (BinaryOperator::BitwiseAnd, "&"),
            (BinaryOperator::BitwiseXor, "^"),
            (BinaryOperator::BitwiseOr, "|"),
            (BinaryOperator::Less, "<"),
            (BinaryOperator::Equal, "=="),
            (BinaryOperator::And, "&&"),
            (BinaryOperator::Or, "||"),
        ]
    );
    let (parsed, root) = parse_expression("a - b - c");
    let ExpressionNode::Binary(root) = parsed.expressions.expression(root) else {
        panic!("binary root");
    };
    assert!(matches!(
        parsed.expressions.expression(root.left),
        ExpressionNode::Binary(_)
    ));
    assert_eq!(parsed.display_expression_name(root.right), "c");
}

/// A right shift is two `>` that touch. With anything between them, a space
/// or a comment, they are two greater-than operators, and the second has no
/// left operand (wiki/spec/language/expressions.md).
#[test]
fn two_greater_tokens_shift_only_when_they_touch() {
    let source = "a >> b";
    let (parsed, root) = parse_expression(source);
    let ExpressionNode::Binary(shift) = parsed.expressions.expression(root) else {
        panic!("binary root");
    };
    assert_eq!(shift.operator, BinaryOperator::ShiftRight);
    assert_eq!(shift.policy, numerics::arithmetic::ArithmeticDomain::Exact);
    assert_eq!(parsed.display_expression_name(shift.left), "a");
    assert_eq!(parsed.display_expression_name(shift.right), "b");
    let span = parsed.expressions.source_span(root).span;
    assert_eq!(&source[span.start..span.end], ">>");

    for (source, second_greater) in [("a > > b", 4), ("a >/**/> b", 7)] {
        let tokens = Lexer::new(source).tokenize().expect("tokenize expression");
        let mut parsed = SyntaxTrees::new(source_text::SourceId::default());
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let input = crate::token_input::cursor::Input::new(
            source_text::SourceId::default(),
            &tokens,
            &structure,
            &mut parsed,
        );
        let error = parse_expression_handle(&mut parsed, input)
            .err()
            .unwrap_or_else(|| panic!("`{source}` compares with nothing on the left"));
        assert_eq!(error.message.as_ref(), "expected expression", "{source}");
        assert_eq!(
            error.source_span.span,
            source_text::Span::new(second_greater, second_greater + 1),
            "{source}"
        );
    }
}

/// A suffix chooses the policy of one operation and nothing else: every
/// suffixed form parses as its base operator with that operator's
/// precedence. A suffixed token's span covers its suffix; `>>` reads its
/// suffix from the next token, so its span stays the two `>`.
#[test]
fn policy_suffixes_keep_the_base_operator_and_record_its_policy() {
    use numerics::arithmetic::ArithmeticDomain::{Exact, Saturating, Trapping, Wrapping};
    let source = "a +% b *| c -! d /% e %| f <<! g >>% h >>| i >>! j >> k + l";
    let (parsed, _) = parse_expression(source);
    let actual: Vec<_> = parsed
        .expressions
        .iter_expressions()
        .filter_map(|(handle, expression)| {
            let ExpressionNode::Binary(binary) = expression else {
                return None;
            };
            let span = parsed.expressions.source_span(handle).span;
            Some((
                binary.operator,
                binary.policy,
                &source[span.start..span.end],
            ))
        })
        .collect();
    assert_eq!(
        actual,
        [
            (BinaryOperator::Multiply, Saturating, "*|"),
            (BinaryOperator::Add, Wrapping, "+%"),
            (BinaryOperator::Divide, Wrapping, "/%"),
            (BinaryOperator::Modulo, Saturating, "%|"),
            (BinaryOperator::Subtract, Trapping, "-!"),
            (BinaryOperator::ShiftLeft, Trapping, "<<!"),
            (BinaryOperator::ShiftRight, Wrapping, ">>"),
            (BinaryOperator::ShiftRight, Saturating, ">>"),
            (BinaryOperator::ShiftRight, Trapping, ">>"),
            (BinaryOperator::Add, Exact, "+"),
            (BinaryOperator::ShiftRight, Exact, ">>"),
        ]
    );
}

/// Lexing takes the longest operator, so only a space keeps a logical
/// negation apart from a trapping suffix; `>>` reads its suffix from the
/// adjacent token for the same reason.
#[test]
fn a_space_separates_a_negated_operand_from_a_trapping_suffix() {
    use numerics::arithmetic::ArithmeticDomain::{Exact, Trapping};
    for (source, policy, negated) in [
        ("a +!b", Trapping, false),
        ("a + !b", Exact, true),
        ("a >>!b", Trapping, false),
        ("a >> !b", Exact, true),
    ] {
        let (parsed, root) = parse_expression(source);
        let ExpressionNode::Binary(binary) = parsed.expressions.expression(root) else {
            panic!("binary root in `{source}`");
        };
        assert_eq!(binary.policy, policy, "{source}");
        assert_eq!(
            matches!(
                parsed.expressions.expression(binary.right),
                ExpressionNode::Unary(_)
            ),
            negated,
            "{source}"
        );
    }
}

/// A constant is folded before any operand is typed, so a suffixed
/// operator rejects at its own token wherever the initializer nests it.
#[test]
fn a_constant_initializer_rejects_a_nested_policy_suffix() {
    for source in [
        "const WRAPPED: u32 = BASE +% BASE;",
        "const TABLE: [u32; 2] = [1 +% 2, 3];",
        "const CALLED: u32 = scale(BASE *| 2);",
        "const SHIFTED: u32 = (BASE >>! 1);",
        "data Buffer { bytes: [u8; SIZE +% 1]; }",
    ] {
        let error = crate::tests::parse_error(source);
        assert!(
            error
                .message
                .contains("is not available in a constant expression yet"),
            "{source}: {}",
            error.message
        );
        let span = error.source_span.span;
        assert!(
            matches!(&source[span.start..span.end], "+%" | "*|" | ">>"),
            "{source}: error points at `{}`",
            &source[span.start..span.end]
        );
    }
}

#[test]
fn bare_patterns_bind_only_the_written_identifier() {
    let source = "match value { true -> 1, false -> 2, limits::small -> 3, count /* gap */ if count > 0 -> count, other -> other }";
    let (parsed, root) = parse_expression(source);
    let expressions = &parsed.expressions;
    let ExpressionNode::Match(dispatch) = expressions.expression(root) else {
        panic!("expected match");
    };
    let arms = expressions.match_arms(dispatch.arms);
    assert_eq!(arms.len(), 5);
    for arm in &arms[..3] {
        assert!(matches!(
            expressions.match_patterns(arm.patterns),
            [MatchPattern::Value(_)]
        ));
    }
    for (arm, expected) in arms[3..].iter().zip(["count", "other"]) {
        let [MatchPattern::Destructure(pattern)] = expressions.match_patterns(arm.patterns) else {
            panic!("expected a bare binding");
        };
        let span = expressions.source_span(pattern.subject_binding).span;
        assert_eq!(&source[span.start..span.end], expected);
        let ExpressionNode::Name {
            members,
            application: None,
        } = expressions.expression(pattern.subject_binding)
        else {
            panic!("expected a binding name");
        };
        let [binding] = expressions.identifier_path_members(*members) else {
            panic!("expected one path member");
        };
        assert_eq!(binding.as_str(&parsed), expected);
    }
}

#[test]
fn membership_remains_a_separate_operand_grammar() {
    let (parsed, _) =
        parse_expression("a + b in First & /* gap */ Second | |limits|::Third == c || d");
    let subjects: Vec<_> = parsed
        .expressions
        .iter_expressions()
        .filter_map(|(_, expression)| {
            let ExpressionNode::Membership(membership_handle) = expression else {
                return None;
            };
            Some(parsed.expressions.membership(*membership_handle).value)
        })
        .collect();
    assert_eq!(subjects.len(), 3);
    assert!(subjects.iter().all(|subject| *subject == subjects[0]));
    let operators: Vec<_> = parsed
        .expressions
        .iter_expressions()
        .filter_map(|(_, expression)| {
            let ExpressionNode::Binary(binary) = expression else {
                return None;
            };
            Some(binary.operator)
        })
        .collect();
    assert_eq!(
        operators,
        [
            BinaryOperator::Add,
            BinaryOperator::And,
            BinaryOperator::Or,
            BinaryOperator::Equal,
            BinaryOperator::Or,
        ]
    );
    parse_expression("(a in First) + 1");
    crate::tests::parse_error("machine test() { let value: u64 = a in First + 1; }");
}

#[test]
fn iterative_prefixes_preserve_borrows_literal_folding_and_call_acknowledgements() {
    let (parsed, root) = parse_expression("@write -7");
    let ExpressionNode::Borrow(borrow) = parsed.expressions.expression(root) else {
        panic!("borrow");
    };
    assert_eq!(borrow.access, language_core::ReferenceAccess::WriteOnly);
    let ExpressionNode::Integer(literal) = parsed.expressions.expression(borrow.target) else {
        panic!("negated integer literal");
    };
    assert_eq!(*literal, numeric_literals::IntegerLiteral::from_value(-7));
    let (parsed, root) = parse_expression("@write move value");
    let ExpressionNode::Borrow(borrow) = parsed.expressions.expression(root) else {
        panic!("borrow");
    };
    assert_eq!(borrow.access, language_core::ReferenceAccess::WriteOnly);
    assert_eq!(parsed.display_expression_name(borrow.target), "value");
    let (parsed, root) = parse_expression("suspends blocks perform()");
    let ExpressionNode::Call(call) = parsed.expressions.expression(root) else {
        panic!("call");
    };
    assert_eq!(
        call.operational_acknowledgement.suspend_modality,
        language_core::OperationalModality::Must
    );
    assert_eq!(
        call.operational_acknowledgement.block_modality,
        language_core::OperationalModality::Must
    );
    for (source, expected) in [
        ("suspends suspends perform()", "duplicate `suspends`"),
        ("blocks blocks perform()", "duplicate `blocks`"),
        (
            "blocks suspends perform()",
            "must be written `suspends[?] blocks[?]`",
        ),
        ("suspends ~perform()", "immediately before a call"),
        ("blocks 7", "immediately before a call"),
    ] {
        let source = format!("machine test() {{ let value: u64 = {source}; }}");
        let error = crate::tests::parse_error(&source);
        assert!(error.message.contains(expected), "{}", error.message);
    }
    parse_expression("suspends()");
    parse_expression("blocks()");
    parse_expression("suspend()");
    parse_expression("block()");
    parse_expression(&format!("{}value", "~".repeat(4096)));
}

#[test]
fn call_site_acknowledgements_parse_may_and_must_modalities_and_reject_singular_forms() {
    use language_core::OperationalModality;

    for (expr, expected_suspend, expected_block) in [
        (
            "suspends? f()",
            OperationalModality::May,
            OperationalModality::Never,
        ),
        (
            "suspends f()",
            OperationalModality::Must,
            OperationalModality::Never,
        ),
        (
            "blocks? f()",
            OperationalModality::Never,
            OperationalModality::May,
        ),
        (
            "blocks f()",
            OperationalModality::Never,
            OperationalModality::Must,
        ),
        (
            "suspends? blocks? f()",
            OperationalModality::May,
            OperationalModality::May,
        ),
        (
            "suspends blocks? f()",
            OperationalModality::Must,
            OperationalModality::May,
        ),
        (
            "suspends? blocks f()",
            OperationalModality::May,
            OperationalModality::Must,
        ),
        (
            "suspends blocks f()",
            OperationalModality::Must,
            OperationalModality::Must,
        ),
    ] {
        let (parsed, root) = parse_expression(expr);
        let ExpressionNode::Call(call) = parsed.expressions.expression(root) else {
            panic!("expected call for `{expr}`");
        };
        assert_eq!(
            call.operational_acknowledgement.suspend_modality, expected_suspend,
            "{expr}",
        );
        assert_eq!(
            call.operational_acknowledgement.block_modality, expected_block,
            "{expr}",
        );
    }

    for retired in ["suspend f()", "block f()", "suspend block f()"] {
        let source = format!("machine test() {{ let value: u64 = {retired}; }}");
        let error = crate::tests::parse_error(&source);
        assert_eq!(
            error.kind,
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "{retired}: {error:?}",
        );
        crate::tests::expect_error(
            &error,
            "singular `suspend`/`block` call acknowledgements are retired",
        );
    }
}

#[test]
fn long_operator_chains_keep_bounded_parser_stack_and_exact_prefix_order() {
    let source = format!("{}value", "~".repeat(4096));
    let (parsed, mut expression) = parse_expression(&source);
    for offset in 0..4096 {
        let span = parsed.expressions.source_span(expression).span;
        assert_eq!((span.start, span.end), (offset, offset + 1));
        let ExpressionNode::Unary(unary) = parsed.expressions.expression(expression) else {
            panic!("each prefix retains its operand and source position");
        };
        assert_eq!(unary.operator, UnaryOperator::BitwiseNot);
        expression = unary.operand;
    }
    assert_eq!(parsed.display_expression_name(expression), "value");

    let source = std::iter::repeat_n("a | b ^ c & d << e + f * g", 1024)
        .collect::<Vec<_>>()
        .join(" | ");
    let (parsed, _) = parse_expression(&source);
    assert_eq!(
        parsed
            .expressions
            .iter_expressions()
            .filter(|(_, expression)| { matches!(expression, ExpressionNode::Binary(_)) })
            .count(),
        7 * 1024 - 1,
    );
}

/// Nested groups, calls, indexes, struct literals and matches are parsed
/// by the expression frame loop, so nesting costs heap frames rather than
/// host stack: a thousand levels of each fit a 256 KiB thread stack.
#[test]
fn nested_expressions_parse_on_a_small_thread_stack() {
    const LEVELS: usize = 1000;
    let shapes = [
        format!("{}value{}", "(".repeat(LEVELS), ")".repeat(LEVELS)),
        format!("{}value{}", "compute(".repeat(LEVELS), ")".repeat(LEVELS)),
        format!(
            "{}value{}",
            "compute(head, [first, ".repeat(LEVELS / 2),
            ", last], tail)".repeat(LEVELS / 2)
        ),
        format!("{}0{}", "table[".repeat(LEVELS), "]".repeat(LEVELS)),
        format!(
            "{}value{}",
            "Pair { left: ".repeat(LEVELS),
            " }".repeat(LEVELS)
        ),
        format!(
            "{}subject{}",
            "match ".repeat(LEVELS),
            " { _ -> 1 }".repeat(LEVELS)
        ),
        format!(
            "{}0{}",
            "-(table[1 + ".repeat(LEVELS / 2),
            "].field)".repeat(LEVELS / 2)
        ),
    ];
    for (shape, source) in shapes.into_iter().enumerate() {
        let nodes = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                parse_expression(&source)
                    .0
                    .expressions
                    .iter_expressions()
                    .count()
            })
            .expect("spawn small-stack parser thread")
            .join()
            .expect("parse nested expression on a small stack");
        // Parentheses add no node; every other shape adds one per level.
        assert!(
            nodes >= if shape == 0 { 1 } else { LEVELS },
            "shape {shape}"
        );
    }
}

#[test]
fn cursor_depth_limit_preserves_context_and_refuses_at_the_token_or_source_end() {
    use crate::ParseRefusalKind;
    use crate::token_input::cursor::{Input, MAX_NESTING_DEPTH};
    use source_text::{SourceId, SourceSpan, Span};

    let tokens = Lexer::new(" item ").tokenize().unwrap();
    let source_id = SourceId(7);
    let mut parsed = SyntaxTrees::new(source_id);
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = Input::new(source_id, &tokens, &structure, &mut parsed)
        .with_constant_position(true)
        .with_depth(MAX_NESTING_DEPTH - 1);
    let deepest = input.deepen().unwrap();
    assert_eq!(deepest.depth(), 1024);
    assert!(deepest.constant_position());
    let token_span = SourceSpan::new(source_id, Span::new(1, 5));
    assert_eq!(deepest.first_source_span(), Some(token_span));

    let (_, end) = deepest.expect_token().unwrap();
    for (cursor, kind, span) in [
        (deepest, ParseRefusalKind::InvalidSyntax, token_span),
        (
            deepest.with_depth(u16::MAX),
            ParseRefusalKind::InvalidSyntax,
            token_span,
        ),
        (
            end,
            ParseRefusalKind::UnexpectedEnd,
            SourceSpan::new(source_id, Span::new(6, 6)),
        ),
    ] {
        let Err(error) = cursor.deepen() else {
            panic!("accepted nesting beyond the parser limit");
        };
        assert_eq!(error.kind, kind);
        assert_eq!(error.source_span, span);
        assert_eq!(
            error.message.as_ref(),
            "expression or type nesting is too deep (exceeds the maximum of 1024 levels)"
        );
    }
}

/// Nested slices, fixed arrays, borrows, generics, and domain-constrained types
/// are parsed by the type-reference frame loop, so nesting uses heap frames
/// rather than host stack: 1000 levels parse on a 256 KiB thread stack, and
/// exceeding `MAX_NESTING_DEPTH` produces the depth diagnostic cleanly.
#[test]
fn nested_types_parse_and_diagnose_depth_on_a_small_thread_stack() {
    const ACCEPTED_LEVELS: usize = 1000;
    const REJECTED_LEVELS: usize = 1030;
    let accepted_shapes = [
        format!(
            "{}u8{}",
            "[".repeat(ACCEPTED_LEVELS),
            "]".repeat(ACCEPTED_LEVELS)
        ),
        format!(
            "{}u8{}",
            "[".repeat(ACCEPTED_LEVELS),
            "; 1]".repeat(ACCEPTED_LEVELS)
        ),
        format!("{}u8", "@".repeat(ACCEPTED_LEVELS)),
        format!(
            "{}u8{}",
            "Wrapper<".repeat(ACCEPTED_LEVELS),
            ">".repeat(ACCEPTED_LEVELS)
        ),
        format!(
            "{}u8{}",
            "u8 in Bound<".repeat(ACCEPTED_LEVELS),
            ">".repeat(ACCEPTED_LEVELS)
        ),
    ];
    for (shape, source) in accepted_shapes.into_iter().enumerate() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let tokens = Lexer::new(&source)
                    .tokenize()
                    .expect("tokenize nested type");
                let source_id = source_text::SourceId::default();
                let mut parsed = SyntaxTrees::new(source_id);
                let mut structure = tokens::TokenStructure::default();
                structure.index_lossless(&tokens);
                let input = crate::token_input::cursor::Input::new(
                    source_id,
                    &tokens,
                    &structure,
                    &mut parsed,
                );
                let (_, rest) =
                    crate::types::references::parse_type_reference_handle(&mut parsed, input)
                        .unwrap_or_else(|error| panic!("shape {shape} failed: {error:?}"));
                assert!(rest.is_empty(), "shape {shape} left trailing tokens");
            })
            .expect("spawn small-stack type parser thread")
            .join()
            .expect("parse nested type on a small stack");
    }

    let rejected_shapes = [
        format!(
            "{}u8{}",
            "[".repeat(REJECTED_LEVELS),
            "]".repeat(REJECTED_LEVELS)
        ),
        format!("{}u8", "@".repeat(REJECTED_LEVELS)),
        format!(
            "{}u8{}",
            "Wrapper<".repeat(REJECTED_LEVELS),
            ">".repeat(REJECTED_LEVELS)
        ),
    ];
    for (shape, source) in rejected_shapes.into_iter().enumerate() {
        let message = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let tokens = Lexer::new(&source).tokenize().expect("tokenize deep type");
                let source_id = source_text::SourceId::default();
                let mut parsed = SyntaxTrees::new(source_id);
                let mut structure = tokens::TokenStructure::default();
                structure.index_lossless(&tokens);
                let input = crate::token_input::cursor::Input::new(
                    source_id,
                    &tokens,
                    &structure,
                    &mut parsed,
                );
                match crate::types::references::parse_type_reference_handle(&mut parsed, input) {
                    Ok(_) => panic!("over-deep type must be rejected"),
                    Err(error) => error.message,
                }
            })
            .expect("spawn small-stack type rejection thread")
            .join()
            .expect("reject over-deep type on a small stack");
        assert!(
            message.contains("nesting is too deep"),
            "shape {shape}: unexpected diagnostic {message:?}"
        );
    }
}

#[test]
fn cast_entries_preserve_each_sign_and_the_bracketed_run() {
    use language_core::cast_form::{CastEntryKind, CastForm};

    for (source, bracketed) in [
        ("samples as =Km -Positive +Distance", false),
        ("samples as [ /* units */ =Km -Positive +Distance ]", true),
    ] {
        let (parsed, mut expression) = parse_expression(source);
        for kind in [
            CastEntryKind::Add,
            CastEntryKind::Remove,
            CastEntryKind::Keep,
        ] {
            let ExpressionNode::Cast(cast_handle) = parsed.expressions.expression(expression)
            else {
                panic!("expected cast for {}", kind.sign());
            };
            let cast = parsed.expressions.cast(*cast_handle);
            let entry = cast.form.entry().expect("domain entry");
            assert_eq!(entry.kind, kind);
            assert_eq!(entry.first, kind == CastEntryKind::Keep);
            assert_eq!(entry.slice_element, bracketed);
            assert!(!entry.after_carrier);
            let span = parsed.expressions.source_span(expression).span;
            assert_eq!(&source[span.start..span.end], kind.sign());
            expression = cast.value;
        }
    }

    let (parsed, expression) = parse_expression("samples as [ /* type */ u8; 4] +Bytes");
    let ExpressionNode::Cast(outer_handle) = parsed.expressions.expression(expression) else {
        panic!("expected a domain on the carrier");
    };
    let outer = parsed.expressions.cast(*outer_handle);
    let entry = outer.form.entry().expect("carrier entry");
    assert_eq!(entry.kind, CastEntryKind::Add);
    assert!(entry.first && entry.after_carrier && !entry.slice_element);
    let ExpressionNode::Cast(carrier_handle) = parsed.expressions.expression(outer.value) else {
        panic!("expected the array type cast");
    };
    let carrier = parsed.expressions.cast(*carrier_handle);
    assert_eq!(carrier.form, CastForm::Value);
}

#[test]
fn cast_labels_borrow_the_complete_consumed_spelling() {
    use source_text::SourceId;
    use std::sync::Arc;

    for (source, expected) in [
        (
            "machine convert(samples: u8) { samples as [ /* type */ u8; 4] /* carrier */ +Bytes /* units */ +Aligned }",
            &[
                "[ /* type */ u8; 4] /* carrier */ ",
                "+Bytes /* units */ ",
                "+Aligned ",
            ][..],
        ),
        (
            "machine view_packet(packet: @u64) { packet as @mutable u8 /* width */ in Marker }",
            &["u8 /* width */ "][..],
        ),
    ] {
        let source: Arc<str> = Arc::from(source);
        let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
        let source_id = SourceId(17);
        let mut parsed = SyntaxTrees::new(source_id);
        crate::parse_into(&mut parsed, source_id, &tokens).unwrap();
        let mut labels = parsed
            .expressions
            .iter_expressions()
            .filter_map(|(_, node)| {
                let ExpressionNode::Cast(cast_handle) = node else {
                    return None;
                };
                let cast = parsed.expressions.cast(*cast_handle);
                let [label] = parsed
                    .expressions
                    .identifier_path_members(cast.target_label)
                else {
                    panic!("expected one label per cast");
                };
                Some(label)
            });
        for spelling in expected {
            let label = labels.next().unwrap();
            assert_eq!(label.as_str(&parsed), *spelling);
            let location = label.source_span();
            assert_eq!(location.source_id, source_id);
            let original = &source[location.span.start..location.span.end];
            assert!(std::ptr::eq(label.as_str(&parsed), original));
        }
        assert!(labels.next().is_none());
    }
}

#[test]
fn cast_entry_diagnostics_distinguish_carriers_recasts_and_missing_paths() {
    for (expression, diagnostic) in [
        ("value as u8 +Bytes =Aligned", "can only add domains"),
        ("value as @u8 +Bytes", "takes no domain entries"),
        ("value as [ /* sign */ - ]", "expects a domain path"),
    ] {
        let error = crate::tests::parse_error(&format!(
            "machine convert(value: u8) -> u8 {{ {expression} }}"
        ));
        assert!(
            error.message.contains(diagnostic),
            "{expression}: {error:?}"
        );
    }
}

#[test]
fn a_numeric_prefix_finishes_before_a_following_cast() {
    let (outside, expression) = parse_expression("-1u8 as i32");
    let ExpressionNode::Cast(cast_handle) = outside.expressions.expression(expression) else {
        panic!("the cast follows unsigned negation; typing must reject that negation");
    };
    let cast = outside.expressions.cast(*cast_handle);
    let ExpressionNode::Integer(negative) = outside.expressions.expression(cast.value) else {
        panic!("the prefix belongs to the original integer carrier");
    };
    let (grouped, expression) = parse_expression("-(1u8 as i32)");
    let ExpressionNode::Binary(subtract) = grouped.expressions.expression(expression) else {
        panic!("parentheses make the wider cast the operand of negation");
    };
    assert_eq!(subtract.operator, BinaryOperator::Subtract);
    let ExpressionNode::Cast(cast_handle) = grouped.expressions.expression(subtract.right) else {
        panic!("the grouped operand retains its cast");
    };
    let cast = grouped.expressions.cast(*cast_handle);
    let ExpressionNode::Integer(positive) = grouped.expressions.expression(cast.value) else {
        panic!("the grouped cast retains its positive unsigned input");
    };
    assert_eq!(*negative, positive.negated());
}

#[test]
fn invoke_prefix_parses_runtime_calls_and_rejects_invalid_forms() {
    for source in [
        "invoke cb(x)",
        "invoke ops.value(c)",
        "invoke handlers[i](c)",
        "invoke (open_reader(r))(0u32)",
        "invoke (invoke get_reader())(0u32)",
        "suspends? invoke cb(x)",
        "blocks? invoke cb(x)",
        "suspends? blocks? invoke cb(x)",
    ] {
        let (parsed, root) = parse_expression(source);
        let ExpressionNode::Call(call) = parsed.expressions.expression(root) else {
            panic!("expected call node for `{source}`");
        };
        assert!(
            call.is_runtime_invoke,
            "expected is_runtime_invoke=true for `{source}`"
        );
    }

    // Bare static calls to a machine named `invoke` stay non-invoke static calls.
    for source in ["invoke(x)", "invoke(a, b)", "invoke::<u32>(x)"] {
        let (parsed, root) = parse_expression(source);
        let ExpressionNode::Call(call) = parsed.expressions.expression(root) else {
            panic!("expected static call node for `{source}`");
        };
        assert!(
            !call.is_runtime_invoke,
            "expected is_runtime_invoke=false for static call `{source}`"
        );
    }

    // Duplicate `invoke` and non-call `invoke` reject at parse time.
    for (expression, diagnostic) in [
        ("invoke invoke cb(x)", "duplicate `invoke` prefix"),
        (
            "invoke x",
            "`invoke` must appear immediately before a runtime machine-value call",
        ),
        (
            "invoke 1u32",
            "`invoke` must appear immediately before a runtime machine-value call",
        ),
    ] {
        let error = crate::tests::parse_error(&format!(
            "machine sample() {{ let _v: u32 = {expression}; }}"
        ));
        assert!(
            error.message.contains(diagnostic),
            "{expression}: {error:?}"
        );
    }
}

#[test]
fn suspended_calls_indexes_and_structs_keep_their_own_payloads_after_an_error() {
    let source = "outer(a[Left { field: inner(b[Right { value: [leaf] }]) }])";
    let malformed = source.replace("[leaf]", "[leaf + ]");
    let tokens = Lexer::new(&malformed).tokenize().unwrap();
    let source_id = source_text::SourceId::default();
    let mut trees = SyntaxTrees::new(source_id);
    let mut structure = tokens::TokenStructure::default();
    structure.index_lossless(&tokens);
    let input = crate::token_input::cursor::Input::new(source_id, &tokens, &structure, &mut trees);
    assert!(parse_expression_handle(&mut trees, input).is_err());

    let (parsed, mut current) = parse_expression(source);
    let expressions = &parsed.expressions;
    for (collection, constructor, field) in [("a", "Left", "field"), ("b", "Right", "value")] {
        let ExpressionNode::Call(call) = expressions.expression(current) else {
            panic!("expected call");
        };
        let &[argument] = expressions.expression_handles(call.arguments) else {
            panic!("expected one argument");
        };
        let ExpressionNode::Indexed(indexed) = expressions.expression(argument) else {
            panic!("expected index");
        };
        let span = expressions.source_span(indexed.collection).span;
        assert_eq!(&source[span.start..span.end], collection);
        let ExpressionNode::StructLiteral(handle) = expressions.expression(indexed.index) else {
            panic!("expected struct literal");
        };
        let literal = expressions.struct_literal(*handle);
        assert_eq!(literal.constructor_name.as_str(&parsed), constructor);
        let [member] = expressions.struct_fields(literal.fields) else {
            panic!("expected one field");
        };
        assert_eq!(member.name.as_str(&parsed), field);
        current = member.value;
    }
    assert!(matches!(
        expressions.expression(current),
        ExpressionNode::ArrayLiteral(_)
    ));
}
