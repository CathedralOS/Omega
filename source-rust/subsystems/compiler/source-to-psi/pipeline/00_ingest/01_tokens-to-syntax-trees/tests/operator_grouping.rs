// Integration tests verifying binary-operator precedence, left-associativity, non-chaining comparisons, and `>>` shift vs. nested-closer disambiguation across all 39x39 operator pairs.

use crate::parsing_support::{parse, trees};
use numerics::arithmetic::ArithmeticDomain::{self, Exact, Saturating, Trapping, Wrapping};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::BinaryOperator::{self, *};
use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
use syntax_trees::item::Item;
use syntax_trees::statement::{StatementNode, TransitionTargetNode};

/// The operators that take a policy suffix, one tier per row, tightest first.
const SUFFIXED_TIERS: [&[(&str, BinaryOperator)]; 3] = [
    &[("*", Multiply), ("/", Divide), ("%", Modulo)],
    &[("+", Add), ("-", Subtract)],
    &[("<<", ShiftLeft), (">>", ShiftRight)],
];

/// The operators that take no suffix, continuing from the shifts to the
/// loosest tier. The two comparison tiers are rows 3 and 4.
const PLAIN_TIERS: [&[(&str, BinaryOperator)]; 7] = [
    &[("&", BitwiseAnd)],
    &[("^", BitwiseXor)],
    &[("|", BitwiseOr)],
    &[
        ("<", Less),
        ("<=", LessOrEqual),
        (">", Greater),
        (">=", GreaterOrEqual),
    ],
    &[("==", Equal), ("!=", NotEqual)],
    &[("&&", And)],
    &[("||", Or)],
];

const SUFFIXES: [(&str, ArithmeticDomain); 4] = [
    ("", Exact),
    ("%", Wrapping),
    ("|", Saturating),
    ("!", Trapping),
];

struct Spelled {
    spelling: String,
    operator: BinaryOperator,
    policy: ArithmeticDomain,
    tier: usize, // Tightest-first precedence tier (0 = multiplicative); mirrors `expressions/operators.rs`.
}

impl Spelled {
    fn is_comparison(&self) -> bool {
        matches!(
            self.operator,
            Less | LessOrEqual | Greater | GreaterOrEqual | Equal | NotEqual
        )
    }

    /// The row for this operator between `left` and `right`, when the
    /// operator starts at byte `start`. A suffixed token's span covers its
    /// suffix. `>>` reads its suffix from the next token, so its span is the
    /// two `>` whatever follows them.
    fn row(&self, left: &str, right: &str, start: usize) -> String {
        let length = if self.operator == ShiftRight {
            2
        } else {
            self.spelling.len()
        };
        format!(
            "({left} {:?}/{:?}@{start}..{} {right})",
            self.operator,
            self.policy,
            start + length
        )
    }
}

fn every_operator() -> Vec<Spelled> {
    let mut operators = Vec::new();
    for (tier, row) in SUFFIXED_TIERS.iter().enumerate() {
        for (base, operator) in *row {
            for (suffix, policy) in SUFFIXES {
                operators.push(Spelled {
                    spelling: format!("{base}{suffix}"),
                    operator: *operator,
                    policy,
                    tier,
                });
            }
        }
    }
    for (tier, row) in PLAIN_TIERS.iter().enumerate() {
        for (spelling, operator) in *row {
            operators.push(Spelled {
                spelling: (*spelling).to_owned(),
                operator: *operator,
                policy: Exact,
                tier: SUFFIXED_TIERS.len() + tier,
            });
        }
    }
    operators
}

/// The value the body of the machine named `name` ends in.
fn tail_value(trees: &SyntaxTrees, name: &str) -> ExpressionHandle {
    let machine = trees
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) if machine.name.as_str(trees) == name => Some(machine),
            _ => None,
        })
        .expect("the machine");
    let state = trees
        .items
        .state(trees.items.state_handles(machine.states)[0]);
    let last = *trees
        .items
        .statements(state.statements)
        .last()
        .expect("a body");
    let StatementNode::Transition(transition_handle) = trees.statements.statement(last) else {
        panic!("the body ends in a value");
    };
    let transition = trees.statements.transition(*transition_handle);
    let TransitionTargetNode::Value(value) = trees.statements.transition_target(transition.target)
    else {
        panic!("the body ends in a value");
    };
    *value
}

/// An expression as the table holds it: a name as its text, and a binary
/// operation as `(left Operator/Policy@start..end right)` with the span the
/// table records for that row.
fn rows(trees: &SyntaxTrees, expression: ExpressionHandle) -> String {
    match trees.expressions.expression(expression) {
        ExpressionNode::Name { members, .. } => trees
            .expressions
            .identifier_path_members(*members)
            .iter()
            .map(|member| member.as_str(trees))
            .collect::<Vec<_>>()
            .join("::"),
        ExpressionNode::Binary(binary) => {
            let span = trees.expressions.source_span(expression).span;
            format!(
                "({} {:?}/{:?}@{}..{} {})",
                rows(trees, binary.left),
                binary.operator,
                binary.policy,
                span.start,
                span.end,
                rows(trees, binary.right)
            )
        }
        other => panic!("an operand that is neither a name nor an operation: {other:?}"),
    }
}

const HEAD: &str = "machine m(a: u8, b: u8, c: u8) -> u8 { ";

/// Which operation the source puts in parentheses.
#[derive(Clone, Copy, PartialEq)]
enum Grouped {
    Neither,
    First,
    Second,
}

/// `a FIRST b SECOND c` in a machine body, and where each operator starts.
fn written(first: &Spelled, second: &Spelled, grouped: Grouped) -> (String, usize, usize) {
    let mut source = HEAD.to_owned();
    if grouped == Grouped::First {
        source.push('(');
    }
    source.push_str("a ");
    let first_start = source.len();
    source.push_str(&first.spelling);
    source.push(' ');
    if grouped == Grouped::Second {
        source.push('(');
    }
    source.push('b');
    if grouped == Grouped::First {
        source.push(')');
    }
    source.push(' ');
    let second_start = source.len();
    source.push_str(&second.spelling);
    source.push_str(" c");
    if grouped == Grouped::Second {
        source.push(')');
    }
    source.push_str(" }");
    (source, first_start, second_start)
}

/// The rows for `(a FIRST b) SECOND c` when `first_is_operand`, and for
/// `a FIRST (b SECOND c)` otherwise.
fn expected_rows(
    first: &Spelled,
    second: &Spelled,
    first_is_operand: bool,
    first_start: usize,
    second_start: usize,
) -> String {
    if first_is_operand {
        second.row(&first.row("a", "b", first_start), "c", second_start)
    } else {
        first.row("a", &second.row("b", "c", second_start), first_start)
    }
}

/// For every ordered pair of operators, `a OP1 b OP2 c` groups by tier and
/// to the left within a tier, each row keeps its own operator, policy and
/// span, and two comparisons are refused at the second one until one of
/// them is put in parentheses.
#[test]
fn every_pair_of_operators_groups_by_tier_and_to_the_left_within_one() {
    let operators = every_operator();
    assert_eq!(operators.len(), 39);
    let mut refused = 0;

    for first in &operators {
        for second in &operators {
            let (source, first_start, second_start) = written(first, second, Grouped::Neither);
            if !(first.is_comparison() && second.is_comparison()) {
                let parsed = trees(&source);
                assert_eq!(
                    rows(&parsed, tail_value(&parsed, "m")),
                    expected_rows(
                        first,
                        second,
                        first.tier <= second.tier,
                        first_start,
                        second_start
                    ),
                    "{source}"
                );
                continue;
            }

            let error = parse(&source).expect_err(&source);
            assert_eq!(
                (
                    error.message.as_str(),
                    error.source_span.span.start,
                    error.source_span.span.end
                ),
                (
                    "comparison operators cannot be chained without parentheses",
                    second_start,
                    second_start + second.spelling.len()
                ),
                "{source}"
            );
            refused += 1;
            for (grouped, first_is_operand) in [(Grouped::First, true), (Grouped::Second, false)] {
                let (source, first_start, second_start) = written(first, second, grouped);
                let parsed = trees(&source);
                assert_eq!(
                    rows(&parsed, tail_value(&parsed, "m")),
                    expected_rows(first, second, first_is_operand, first_start, second_start),
                    "{source}"
                );
            }
        }
    }
    assert_eq!(refused, 36);
}

/// Two touching `>` between two values are one shift, with the policy of a
/// suffix that touches the second, and the shift is the left operand of a
/// later `>`. After `Vec<Vec<u8>` the same two `>` close two argument
/// lists. Two `>` apart, or a suffix apart from its `>>`, are neither.
#[test]
fn touching_closers_are_one_shift_between_values_and_two_closers_after_arguments() {
    let source = "data Vec<T> {}\n\
                  machine shifts(a: u32, b: u32, c: u32, v: Vec<Vec<u8>>) -> bool8 { a >> b > c }\n\
                  machine wraps(a: u32, b: u32) -> u32 { a >>% b }";
    let parsed = trees(source);
    let at = |text: &str| source.find(text).expect("the text is in the source");

    let (shift, greater, wrapping) = (at(">> b"), at("> c"), at(">>%"));
    assert_eq!(
        rows(&parsed, tail_value(&parsed, "shifts")),
        format!(
            "((a ShiftRight/Exact@{shift}..{} b) Greater/Exact@{greater}..{} c)",
            shift + 2,
            greater + 1,
        )
    );
    assert_eq!(
        rows(&parsed, tail_value(&parsed, "wraps")),
        format!("(a ShiftRight/Wrapping@{wrapping}..{} b)", wrapping + 2)
    );

    let syntax_trees::item::Item::Machine(shifts) = parsed.root_item(parsed.root_item_handles()[1])
    else {
        panic!("expected `shifts` machine");
    };
    let state = parsed
        .items
        .state(parsed.items.state_handles(shifts.states)[0]);
    let argument = parsed
        .items
        .state_parameter(parsed.items.state_parameters(state.parameters)[3])
        .type_reference;
    let syntax_trees::types::TypeReferenceNode::Generic {
        base_name: outer_name,
        arguments: outer_arguments,
        ..
    } = parsed.type_references.type_reference(argument)
    else {
        panic!("expected outer `Vec<...>` generic type");
    };
    assert_eq!(outer_name.as_str(&parsed), "Vec");
    let &[inner_handle] = parsed
        .type_references
        .type_reference_handles(*outer_arguments)
    else {
        panic!("expected one outer generic argument");
    };
    let syntax_trees::types::TypeReferenceNode::Generic {
        base_name: inner_name,
        arguments: inner_arguments,
        ..
    } = parsed.type_references.type_reference(inner_handle)
    else {
        panic!("expected inner `Vec<u8>` generic type");
    };
    assert_eq!(inner_name.as_str(&parsed), "Vec");
    let &[leaf_handle] = parsed
        .type_references
        .type_reference_handles(*inner_arguments)
    else {
        panic!("expected one inner generic argument");
    };
    assert!(matches!(
        parsed.type_references.type_reference(leaf_handle),
        syntax_trees::types::TypeReferenceNode::Named(name) if name.as_str(&parsed) == "u8"
    ));

    for (separated, refused_at) in [
        ("machine f(a: u32, b: u32) -> bool8 { a > > b }", "> b }"),
        ("machine f(a: u32, b: u32) -> u32 { a >> % b }", "% b }"),
    ] {
        let error = parse(separated).expect_err(separated);
        let start = separated.find(refused_at).expect("the refused token");
        assert_eq!(
            (
                error.message.as_str(),
                error.source_span.span.start,
                error.source_span.span.end
            ),
            ("expected expression", start, start + 1),
            "{separated}"
        );
    }
}

use source_lexer as lexing;
use source_parser as parsing;

#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;
#[path = "support/parsing.rs"]
mod parsing_support;
