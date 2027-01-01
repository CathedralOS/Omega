// Unit tests for the Omega syntax parser across declarations, contracts,
// expressions, inline assembly, patterns, and type constraints.
//
// Each test feeds standalone source text through `parse_source` or `parse_error`,
// which lexes into a fresh `TokenStream` and parses into a fresh `SyntaxTrees`.
// The `root_item!` macro generates typed root-item extractors so submodules can
// inspect the emitted arena tables directly, while grouping test coverage by
// grammar area (`control_flow/`, `declarations/`, `expressions/`, `types/`,
// `inline_assembly`, and `source_parsing`).

use crate::errors::parse_error::ParseError;
use crate::frontend_fixture::Lexer;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, ExpressionTable, TableCallExpression, TableMatchExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{Item, State, StateHandle};
use syntax_trees::statement::{StatementNode, TableLocalData};

/// Parses source that must tokenize and parse, naming the source when it fails.
pub(crate) fn parse_source(source: &str) -> SyntaxTrees {
    let tokens = Lexer::new(source)
        .tokenize()
        .unwrap_or_else(|error| panic!("tokenize {source:?}: {error:?}"));
    crate::parse_syntax_trees(&tokens).unwrap_or_else(|error| panic!("parse {source:?}: {error:?}"))
}

/// Parses source into a standalone syntax page tagged with `generation` for page adoption tests.
pub(crate) fn parse_source_with_generation(source: &str, generation: u32) -> SyntaxTrees {
    let tokens = Lexer::new(source)
        .tokenize()
        .unwrap_or_else(|error| panic!("tokenize {source:?}: {error:?}"));
    let mut trees = SyntaxTrees::new_with_generation(source_text::SourceId::default(), generation);
    crate::parse_into(&mut trees, source_text::SourceId::default(), &tokens)
        .unwrap_or_else(|error| panic!("parse {source:?}: {error:?}"));
    trees
}

/// Parses source that must tokenize and then be refused by the parser.
pub(crate) fn parse_error(source: &str) -> ParseError {
    let tokens = Lexer::new(source)
        .tokenize()
        .unwrap_or_else(|error| panic!("tokenize {source:?}: {error:?}"));
    match crate::parse_syntax_trees(&tokens) {
        Ok(_) => panic!("{source:?} must not parse"),
        Err(error) => error,
    }
}

fn dispatch(
    parsed: &SyntaxTrees,
    statement: syntax_trees::statement::StatementHandle,
) -> &syntax_trees::statement::TableDispatch {
    let StatementNode::Dispatch(handle) = parsed.statements.statement(statement) else {
        panic!("expected one grouped source dispatch")
    };
    parsed.statements.dispatch(*handle)
}

fn argument_path<'p>(parsed: &'p SyntaxTrees, path: &'p [Identifier]) -> Vec<&'p str> {
    path.iter().map(|member| member.as_str(parsed)).collect()
}

fn call_named<'syntax>(
    parsed: &'syntax SyntaxTrees,
    name: &str,
) -> Option<&'syntax TableCallExpression> {
    parsed
        .expressions
        .calls()
        .map(|(_, call)| call)
        .find(|call| call.target.as_str(parsed) == name)
}

fn match_expressions(
    table: &ExpressionTable,
) -> impl Iterator<Item = (ExpressionHandle, &TableMatchExpression)> {
    table.iter_expressions().filter_map(|(handle, node)| {
        let ExpressionNode::Match(dispatch) = node else {
            return None;
        };
        Some((handle, dispatch))
    })
}

fn local_bindings<'syntax>(
    parsed: &'syntax SyntaxTrees,
    state: &State,
) -> impl Iterator<Item = &'syntax TableLocalData> {
    parsed
        .items
        .statements(state.statements)
        .iter()
        .filter_map(move |handle| {
            let StatementNode::LocalData(local) = parsed.statements.statement(*handle) else {
                return None;
            };
            Some(parsed.statements.local_data(*local))
        })
}

pub(crate) fn as_const(item: &Item) -> Option<&syntax_trees::item::ConstDefinition> {
    let Item::Const(definition) = item else {
        return None;
    };
    Some(definition)
}

fn as_trait(item: &Item) -> Option<&syntax_trees::item::TraitDefinition> {
    let Item::Trait(definition) = item else {
        return None;
    };
    Some(definition)
}

fn as_type_alias(item: &Item) -> Option<&syntax_trees::item::TypeAliasDefinition> {
    let Item::TypeAlias(alias) = item else {
        return None;
    };
    Some(alias)
}

macro_rules! root_item {
    ($first:ident, $selector:path, $ty:ident $(, $all:ident)?) => {
        fn $first<'syntax>(
            parsed: &'syntax SyntaxTrees,
            message: &str,
        ) -> &'syntax syntax_trees::item::$ty {
            parsed.root_items().find_map($selector).expect(message)
        }

        $(
            fn $all(parsed: &SyntaxTrees) -> Vec<&syntax_trees::item::$ty> {
                parsed.root_items().filter_map($selector).collect()
            }
        )?
    };
}

fn root_machine_unwrap(parsed: &SyntaxTrees) -> &syntax_trees::item::Machine {
    parsed.root_items().find_map(Item::as_machine).unwrap()
}

pub(crate) fn as_conformance(item: &Item) -> Option<&syntax_trees::item::ConformanceItem> {
    let Item::Conformance(conformance) = item else {
        return None;
    };
    Some(conformance)
}

root_item!(root_machine, Item::as_machine, Machine, root_machines);
root_item!(root_trait, as_trait, TraitDefinition, root_traits);
root_item!(root_data, Item::as_data, DataDefinition);
root_item!(root_domain, Item::as_domain, DomainDefinition, root_domains);
root_item!(root_conformance, as_conformance, ConformanceItem);
root_item!(root_const, as_const, ConstDefinition);

fn entry_state_handle(parsed: &SyntaxTrees, machine: &syntax_trees::item::Machine) -> StateHandle {
    parsed
        .items
        .state_handles(machine.states)
        .first()
        .copied()
        .expect("entry state")
}

fn entry_state<'p>(parsed: &'p SyntaxTrees, machine: &syntax_trees::item::Machine) -> &'p State {
    parsed.items.state(entry_state_handle(parsed, machine))
}

fn expect_error(error: &ParseError, needle: &str) {
    assert!(
        error.message.contains(needle),
        "unexpected diagnostic: {}",
        error.message
    );
}

#[path = "types/alias_properties.rs"]
pub(crate) mod alias_properties;
#[path = "types/bindings_and_conformances.rs"]
pub(crate) mod bindings_and_conformances;
#[path = "control_flow/body_sequences.rs"]
pub(crate) mod body_sequences;
#[path = "expressions/constructors.rs"]
pub(crate) mod constructors;
#[path = "declarations/definitions_and_contracts.rs"]
pub(crate) mod definitions_and_contracts;
#[path = "control_flow/dispatch_audit.rs"]
pub(crate) mod dispatch_audit;
#[path = "control_flow/domains_and_transitions.rs"]
pub(crate) mod domains_and_transitions;
#[path = "expressions/expression_stack.rs"]
pub(crate) mod expression_stack;
pub(crate) mod inline_assembly;
#[path = "declarations/items_and_selections.rs"]
pub(crate) mod items_and_selections;
#[path = "declarations/mathematical_definitions.rs"]
pub(crate) mod mathematical_definitions;
#[path = "declarations/nested_data.rs"]
pub(crate) mod nested_data;
#[path = "declarations/numbered_data.rs"]
pub(crate) mod numbered_data;
#[path = "types/properties_and_requirements.rs"]
pub(crate) mod properties_and_requirements;
pub(crate) mod source_parsing;
#[path = "types/static_parameters.rs"]
pub(crate) mod static_parameters;
#[path = "control_flow/subjectless_guards.rs"]
pub(crate) mod subjectless_guards;
#[path = "types/type_constraints.rs"]
pub(crate) mod type_constraints;
#[path = "declarations/unannotated_constants.rs"]
pub(crate) mod unannotated_constants;
#[path = "expressions/value_dispatch.rs"]
pub(crate) mod value_dispatch;
