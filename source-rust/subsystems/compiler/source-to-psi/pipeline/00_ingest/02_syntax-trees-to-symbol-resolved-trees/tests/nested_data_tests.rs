/*
    Nested data declarations resolve as the declarations the parser hoisted
    under their owners' names (`wiki/spec/language/data_and_literals.md`,
    "Records, sums and nested declarations"). `Command::Operation::GetUser`
    selects the case of the nested sum `Command::Operation`, each segment
    keeps its own declaration, and a nested declaration joins its owner's
    one member namespace with the cases.
*/

use crate::resolver::resolve_complete as resolve;
use crate::source_resolved::expression::ExpressionNode;

const COMMAND: &str = include_str!("fixtures/nested_data/run/command/main.omg");
const MEMBER_COLLISION: &str =
    include_str!("fixtures/nested_data/fail/command_member_collision/main.omg");

#[test]
fn a_qualified_case_path_walks_through_each_nested_declaration() {
    let trees = resolve(super::source_request(COMMAND))
        .unwrap_or_else(|refusal| panic!("resolution refused: {refusal:?}"));
    let table = &trees.tables.bodies.expressions;
    let mut checked = Vec::new();
    for (_, node) in table.iter_expressions() {
        let ExpressionNode::Name(path) = node else {
            continue;
        };
        let spelled: Vec<_> = table
            .name_path_members(path.members)
            .iter()
            .map(|member| member.as_str().to_owned())
            .collect();
        if spelled.len() != 3 || spelled[..2] != ["Command", "Operation"] {
            continue;
        }
        let selected: Vec<_> = table
            .name_path_member_symbols(path.member_symbols)
            .iter()
            .map(|symbol| {
                assert!(symbol.is_valid(), "{spelled:?} leaves a segment unselected");
                (
                    format!("{:?}", trees.symbols.get(*symbol).kind),
                    trees.symbols.display_path(*symbol, "::"),
                )
            })
            .collect();
        assert_eq!(
            trees.symbols.display_path(path.symbol, "::"),
            format!("Command::Operation::{}", spelled[2])
        );
        checked.push((spelled[2].clone(), selected));
    }
    checked.sort();
    checked.dedup();
    let expected = |leaf: &str| {
        vec![
            ("Data".to_owned(), "Command".to_owned()),
            ("Data".to_owned(), "Command::Operation".to_owned()),
            ("Variant".to_owned(), format!("Command::Operation::{leaf}")),
        ]
    };
    assert_eq!(
        checked,
        [
            ("CountUsers".to_owned(), expected("CountUsers")),
            ("GetUser".to_owned(), expected("GetUser")),
        ]
    );
}

#[test]
fn a_nested_declaration_named_like_a_case_of_its_owner_is_refused() {
    let Err(diagnostics) = resolve(super::source_request(MEMBER_COLLISION)) else {
        panic!("a nested declaration and a case share one member name");
    };
    let diagnostic = diagnostics
        .iter()
        .find(|diagnostic| {
            diagnostic.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::DuplicateMemberDeclaration,
                ))
        })
        .unwrap_or_else(|| panic!("expected DuplicateMemberDeclaration, got {diagnostics:?}"));
    let span = diagnostic.source_span.expect("colliding member span").span;
    assert_eq!(&MEMBER_COLLISION[span.start..span.end], "CountUsers");
}

#[test]
fn data_requirements_select_the_nested_case_at_its_authored_name() {
    let source = include_str!("fixtures/nested_data/run/lexical_case/main.omg");
    let trees = resolve(super::source_request(source)).unwrap();
    let expressions = &trees.tables.bodies.expressions;
    let mut checked = Vec::new();
    for (_, expression) in expressions.iter_expressions() {
        let ExpressionNode::Membership(test) = expression else {
            continue;
        };
        if !test.case_symbol.is_valid() {
            continue;
        }
        let names = expressions.name_path_members(test.domain);
        let case = names.last().unwrap();
        let at = case.source_span().span;
        let name = &source[at.start..at.end];
        assert_eq!(
            trees.symbols.display_path(test.case_type_symbol, "::"),
            "Command::Operation"
        );
        assert_eq!(
            trees.symbols.display_path(test.case_symbol, "::"),
            format!("Command::Operation::{name}")
        );
        checked.push(at.start);
    }
    checked.sort_unstable();
    checked.dedup();
    let expected: Vec<_> = source
        .match_indices(" in Operation::")
        .map(|(offset, prefix)| offset + prefix.len())
        .collect();
    assert_eq!(checked, expected);
}

#[test]
fn nested_data_applies_each_owners_arguments_at_its_own_path_member() {
    let data = "data Outer<A> { data Inner<B> { data Pair<C> { left: A; middle: B; right: C; } } }";
    let good = format!("{data} machine take(x: @Outer<u32>::Inner<bool>::Pair<u64>) {{}}");
    resolve(super::source_request(&good)).unwrap_or_else(|errors| panic!("{errors:?}"));

    for (bad, owner) in [
        ("Outer::Inner<u32, bool>::Pair<u64>", "Outer"),
        ("Outer<u32>::Inner::Pair<bool, u64>", "Inner"),
        ("Outer<u32>::Inner<bool>::Pair<u64, u64>", "Pair"),
    ] {
        let source = format!("{data} machine take(x: @{bad}) {{}}");
        let Err(errors) = resolve(super::source_request(&source)) else {
            panic!("accepted {bad}");
        };
        let diagnostic = errors
            .iter()
            .find(|error| {
                error.refusal_kind
                    == Some(diagnostics::RefusalKind::Resolution(
                        diagnostics::ResolutionRefusalKind::NestedDataArgumentMismatch,
                    ))
            })
            .unwrap_or_else(|| {
                panic!("{bad}: expected NestedDataArgumentMismatch, got {errors:?}")
            });
        let span = diagnostic
            .source_span
            .expect("mismatched segment span")
            .span;
        assert!(
            source[span.start..span.end].contains(owner),
            "{bad}: expected span containing `{owner}`, got `{}`",
            &source[span.start..span.end]
        );
    }
}

#[test]
fn an_alias_substitutes_operands_on_both_sides_of_a_nested_selection() {
    let source = "data Frame<T> {
        data Pair<U> { left: T; right: U; }
        data Alias<U> = Pair<U>;
    }
    data Forward<X> = Frame<X>::Alias<bool>;
    machine read(pair: @Forward<u32>) -> bool { pair.right }";
    resolve(super::source_request(source)).unwrap_or_else(|errors| panic!("{errors:?}"));
}

#[test]
fn field_names_belong_to_their_record_or_case_payload() {
    let independent = include_str!("fixtures/nested_data/run/independent_fields/main.omg");
    resolve(super::source_request(independent)).unwrap();

    for source in [
        include_str!("fixtures/nested_data/fail/repeated_record_field/main.omg"),
        include_str!("fixtures/nested_data/fail/repeated_case_field/main.omg"),
    ] {
        let Err(diagnostics) = resolve(super::source_request(source)) else {
            panic!("duplicate field resolved in {source}");
        };
        let diagnostic = diagnostics
            .iter()
            .find(|diagnostic| {
                diagnostic.refusal_kind
                    == Some(diagnostics::ResolutionRefusalKind::DuplicateMemberDeclaration.into())
            })
            .unwrap_or_else(|| {
                panic!("expected a duplicate field diagnostic, got {diagnostics:?}")
            });
        let span = diagnostic.source_span.expect("repeated field name").span;
        assert_eq!(&source[span.start..span.end], "coord");
        assert_eq!(span.start, source.match_indices("coord").nth(1).unwrap().0);
    }
}
