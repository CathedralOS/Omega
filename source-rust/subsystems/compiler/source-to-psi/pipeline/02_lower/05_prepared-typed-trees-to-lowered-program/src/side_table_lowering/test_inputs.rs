// Shared syntax fixtures for lowering tests. Build the same ordered syntax
// records as the parser so every handle still has an independent dense slot.

use arena::HandleSpan;
use numeric_literals::IntegerLiteral;
use prepared_source::side_table::{PreparedSideTable, SpecId};
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression, TableCallExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityContract, DataDefinition, DataMember, DataProperties, Item, ItemHandle, Machine,
    State, StateHandle, StateParameterHandle, StateParameterNode, StateSignatureHandle,
    TraitDefinition,
};
use syntax_trees::statement::{StatementHandle, StatementNode};
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

use super::{SideTableLoweringInput, lower_from_side_tables};

pub(super) fn fixture_span(start: usize, end: usize) -> SourceSpan {
    SourceSpan {
        source_id: SourceId(1),
        span: source_text::Span { start, end },
    }
}

pub(super) fn make_identifier(name: &str, start: usize) -> Identifier {
    Identifier::new(name, fixture_span(start, start + name.len()))
}

pub(super) fn make_named_type(syntax: &mut SyntaxTrees, name: &str) -> TypeReferenceHandle {
    syntax
        .type_references
        .insert_named(make_identifier(name, 1))
}

macro_rules! push_span {
    ($items:expr, $append:expr) => {{
        let mut span = HandleSpan::empty();
        for item in $items {
            let handle = $append(item);
            span = if span.is_empty() {
                HandleSpan::from_parts(handle, 1)
            } else {
                HandleSpan::from_parts(span.start(), (span.len() as u32) + 1)
            };
        }
        span
    }};
}

pub(super) fn make_identifier_path(
    syntax: &mut SyntaxTrees,
    names: &[&str],
) -> HandleSpan<Identifier> {
    push_span!(names.iter().copied().enumerate(), |(index, name)| {
        syntax
            .expressions
            .append_identifier_path_member(make_identifier(name, 10 + index * 4))
    })
}

pub(super) fn make_name_expression(syntax: &mut SyntaxTrees, names: &[&str]) -> ExpressionHandle {
    let span = make_identifier_path(syntax, names);
    syntax.expressions.insert(ExpressionNode::Name {
        members: span,
        application: None,
    })
}

pub(super) fn push_parameters(
    syntax: &mut SyntaxTrees,
    parameters: &[StateParameterHandle],
) -> HandleSpan<StateParameterHandle> {
    push_span!(parameters, |&parameter| syntax
        .items
        .append_state_parameter_handle(parameter))
}

pub(super) fn push_states(
    syntax: &mut SyntaxTrees,
    states: &[StateHandle],
) -> HandleSpan<StateHandle> {
    push_span!(states, |&state| syntax.items.append_state_handle(state))
}

pub(super) fn push_statements(
    syntax: &mut SyntaxTrees,
    statements: &[StatementHandle],
) -> HandleSpan<StatementHandle> {
    push_span!(statements, |&statement| syntax
        .items
        .append_statement_handle(statement))
}

pub(super) fn push_data_members(
    syntax: &mut SyntaxTrees,
    members: Vec<DataMember>,
) -> HandleSpan<DataMember> {
    push_span!(members, |member| syntax.items.append_data_member(member))
}

pub(super) fn build_side_tables(
    syntax: &SyntaxTrees,
    symbol_count: usize,
) -> (
    DenseSyntaxIndex,
    ResolvedSideTable,
    TypedSideTable,
    PreparedSideTable,
) {
    let dense_index = DenseSyntaxIndex::from_trees(syntax);
    let counts = dense_index.table_counts();
    let resolved = ResolvedSideTable::from_counts(counts);
    let typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: counts.item_count,
        expression_count: counts.expression_count,
        statement_count: counts.statement_count,
        type_reference_count: counts.type_reference_count,
        symbol_count,
    });
    let prepared = PreparedSideTable::new();
    (dense_index, resolved, typed, prepared)
}

pub(super) fn bind_type(
    typed: &mut TypedSideTable,
    dense_index: &DenseSyntaxIndex,
    handle: TypeReferenceHandle,
    type_id: TypeId,
) {
    typed.bind_type_reference_type(dense_index.type_reference_slot(handle).unwrap(), type_id);
}

pub(super) fn bind_expression_type(
    typed: &mut TypedSideTable,
    dense_index: &DenseSyntaxIndex,
    handle: ExpressionHandle,
    type_id: TypeId,
) {
    typed.bind_expression_type(dense_index.expression_slot(handle).unwrap(), type_id);
}

pub(super) fn register_monomorphic_specialization(
    prepared: &mut PreparedSideTable,
    dense_index: &DenseSyntaxIndex,
    symbol_id: SymbolId,
) -> Option<SpecId> {
    prepared.register_monomorphic_specialization(
        symbol_id.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    )
}

pub(super) fn make_state_parameter(
    syntax: &mut SyntaxTrees,
    name: &str,
    source_offset: usize,
    type_reference: TypeReferenceHandle,
) -> StateParameterHandle {
    syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_identifier(name, source_offset),
            type_reference,
            ..Default::default()
        })
}

pub(super) fn make_binary(
    syntax: &mut SyntaxTrees,
    operator: BinaryOperator,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> ExpressionHandle {
    syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator,
            left,
            right,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }))
}

pub(super) fn lower_with_specialization(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &PreparedSideTable,
    entry_specialization: Option<SpecId>,
) -> super::Checked<super::Elaboration> {
    lower_from_side_tables(SideTableLoweringInput {
        syntax,
        dense_index,
        resolved,
        typed,
        prepared,
        entry_specialization,
    })
}

pub(super) fn data_definition(name: Identifier, members: HandleSpan<DataMember>) -> DataDefinition {
    DataDefinition {
        name,
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: HandleSpan::empty(),
        members,
    }
}

pub(super) fn plain_trait(
    name: Identifier,
    machines: HandleSpan<StateSignatureHandle>,
) -> TraitDefinition {
    TraitDefinition {
        name,
        is_boundary: false,
        is_public: true,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines,
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }
}

pub(super) fn bare_call(
    callee: ExpressionHandle,
    target: Identifier,
    arguments: HandleSpan<ExpressionHandle>,
) -> TableCallExpression {
    TableCallExpression {
        callee,
        receiver: ExpressionHandle::invalid(),
        target,
        target_is_static: false,
        is_runtime_invoke: false,
        lifetime_arguments: std::sync::Arc::from([]),
        machine_arguments: std::sync::Arc::from([]),
        arguments,
        evidence_arguments: HandleSpan::empty(),
        operational_acknowledgement: Default::default(),
    }
}

pub(super) fn integer(syntax: &mut SyntaxTrees, value: i64) -> ExpressionHandle {
    syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(value)))
}

pub(super) fn expression_statement(
    syntax: &mut SyntaxTrees,
    expression: ExpressionHandle,
) -> StatementHandle {
    syntax
        .statements
        .insert(StatementNode::Expression(expression))
}

pub(super) fn expression_body(
    syntax: &mut SyntaxTrees,
    expression: ExpressionHandle,
) -> HandleSpan<StatementHandle> {
    let statement = expression_statement(syntax, expression);
    push_statements(syntax, &[statement])
}

pub(super) fn public_machine(name: Identifier) -> Machine {
    Machine {
        name,
        is_public: true,
        ..Default::default()
    }
}

pub(super) fn non_crashing_machine(name: Identifier) -> Machine {
    Machine {
        declares_no_crash_route: true,
        ..public_machine(name)
    }
}

pub(super) fn total_machine(name: Identifier) -> Machine {
    Machine {
        terminates_guarantee: true,
        ..non_crashing_machine(name)
    }
}

pub(super) fn push_machine(
    syntax: &mut SyntaxTrees,
    machine: Machine,
    parameters: HandleSpan<StateParameterHandle>,
    return_type: TypeReferenceHandle,
    statements: HandleSpan<StatementHandle>,
) -> ItemHandle {
    push_contracted_machine(
        syntax,
        machine,
        parameters,
        return_type,
        statements,
        HandleSpan::empty(),
    )
}

// The single state and its machine share a name. Contracts on the state
// remain distinct from any contracts declared on the machine itself.
pub(super) fn push_contracted_machine(
    syntax: &mut SyntaxTrees,
    mut machine: Machine,
    parameters: HandleSpan<StateParameterHandle>,
    return_type: TypeReferenceHandle,
    statements: HandleSpan<StatementHandle>,
    contracts: HandleSpan<CapabilityContract>,
) -> ItemHandle {
    let state = syntax.items.insert_state(&State {
        name: machine.name.clone(),
        parameters,
        return_type,
        statements,
        contracts,
        ..Default::default()
    });
    machine.states = push_states(syntax, &[state]);
    syntax.push_root_item(Item::Machine(machine))
}
