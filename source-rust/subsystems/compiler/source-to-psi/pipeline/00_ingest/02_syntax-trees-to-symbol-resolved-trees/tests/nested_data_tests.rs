/*
    Nested data declarations resolve as the declarations the parser hoisted
    under their owners' names (`wiki/spec/language/data_and_literals.md`,
    "Records, sums and nested declarations"). `Command::Operation::GetUser`
    selects the case of the nested sum `Command::Operation`, each segment
    keeps its own declaration, and a nested declaration joins its owner's
    one member namespace with the cases.
*/

use super::resolve_side_table;
use crate::resolver::resolve_complete as resolve;
use symbol_resolved_trees::side_table::ResolveRefusalKind;
use syntax_trees::expression::ExpressionNode;

const COMMAND: &str = include_str!("fixtures/nested_data/run/command/main.omg");
const MEMBER_COLLISION: &str =
    include_str!("fixtures/nested_data/fail/command_member_collision/main.omg");

#[test]
fn a_qualified_case_path_walks_through_each_nested_declaration() {
    let program = resolve_side_table(COMMAND);
    assert!(
        program.is_ok(),
        "resolution refused: {:?}",
        program.side_table.refusals()
    );
    let mut checked = Vec::new();
    for (_, handle) in program.dense_index.expressions.handles() {
        let ExpressionNode::Name { members, .. } = program.ast.expressions.expression(handle)
        else {
            continue;
        };
        let spelled: Vec<&str> = program
            .ast
            .expressions
            .identifier_path_members(*members)
            .iter()
            .map(|member| member.as_str(&program.ast))
            .collect();
        if spelled.len() != 3 || spelled[..2] != ["Command", "Operation"] {
            continue;
        }
        let symbol = program
            .expression_symbol(handle)
            .unwrap_or_else(|| panic!("{spelled:?} left unselected"));
        checked.push((spelled[2].to_owned(), symbol));
    }
    checked.sort_by(|left, right| left.0.cmp(&right.0));
    checked.dedup_by(|left, right| left.0 == right.0 && left.1 == right.1);
    let leaves: Vec<&str> = checked.iter().map(|(leaf, _)| leaf.as_str()).collect();
    assert_eq!(leaves, ["CountUsers", "GetUser"]);
    assert_ne!(checked[0].1, checked[1].1);
}

#[test]
fn a_nested_declaration_named_like_a_case_of_its_owner_is_refused() {
    let program = resolve_side_table(MEMBER_COLLISION);
    let refusal = program
        .side_table
        .refusals()
        .iter()
        .find(|refusal| refusal.kind == ResolveRefusalKind::DuplicateMember)
        .unwrap_or_else(|| {
            panic!(
                "expected DuplicateMember, got {:?}",
                program.side_table.refusals()
            )
        });
    let span = refusal.span.span;
    assert_eq!(&MEMBER_COLLISION[span.start..span.end], "CountUsers");
}

#[test]
fn data_requirements_select_the_nested_case_at_its_authored_name() {
    let source = include_str!("fixtures/nested_data/run/lexical_case/main.omg");
    let program = resolve_side_table(source);
    assert!(
        program.is_ok(),
        "lexical nested case requirements should resolve: {:?}",
        program.side_table.refusals()
    );
    let mut checked = Vec::new();
    for &item_handle in program.ast.root_item_handles() {
        if let syntax_trees::item::Item::Data(data) = program.ast.root_item(item_handle) {
            for fact in program.ast.items.proof_facts(data.requires_facts) {
                if let syntax_trees::item::ProofFact::Membership(membership) = fact {
                    let names = program.ast.items.identifier_path_members(membership.domain);
                    if let Some(case) = names.last() {
                        checked.push(case.source_span().span.start);
                    }
                }
            }
        }
    }
    for (_, handle) in program.dense_index.expressions.handles() {
        let ExpressionNode::Membership(test) = program.ast.expressions.expression(handle) else {
            continue;
        };
        if program.expression_symbol(handle).is_none() {
            continue;
        }
        let names = program.ast.expressions.identifier_path_members(test.domain);
        let case = names.last().unwrap();
        let at = case.source_span().span;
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
    let program = resolve_side_table(source);
    assert!(
        program.is_ok(),
        "nested alias substitution should resolve: {:?}",
        program.side_table.refusals()
    );
}

#[test]
fn field_names_belong_to_their_record_or_case_payload() {
    let independent = include_str!("fixtures/nested_data/run/independent_fields/main.omg");
    let program = resolve_side_table(independent);
    assert!(
        program.is_ok(),
        "independent fields should resolve: {:?}",
        program.side_table.refusals()
    );

    for source in [
        include_str!("fixtures/nested_data/fail/repeated_record_field/main.omg"),
        include_str!("fixtures/nested_data/fail/repeated_case_field/main.omg"),
    ] {
        let program = resolve_side_table(source);
        let refusal = program
            .side_table
            .refusals()
            .iter()
            .find(|refusal| refusal.kind == ResolveRefusalKind::DuplicateMember)
            .unwrap_or_else(|| {
                panic!(
                    "expected a duplicate field refusal, got {:?}",
                    program.side_table.refusals()
                )
            });
        let span = refusal.span.span;
        assert_eq!(&source[span.start..span.end], "coord");
        assert_eq!(span.start, source.match_indices("coord").nth(1).unwrap().0);
    }
}
