// Shared syntax fixtures for lowering tests. Build the same ordered syntax
// records as the parser so every handle still has an independent dense slot.

use arena::HandleSpan;
use numeric_literals::IntegerLiteral;
use prepared_source::side_table::{PreparedSideTable, SpecId};
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::expression::{
    BinaryOperator, CallRow, ExpressionHandle, ExpressionNode, TableBinaryExpression,
    TableCallExpression, TableMemberExpression, TableMembershipExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, DataDefinition, DataField, DataMember,
    DataProperties, Item, ItemHandle, Machine, ProofFact, State, StateHandle, StateParameterHandle,
    StateParameterNode, StateSignature, StateSignatureHandle, TraitDefinition, TypeParameter,
    TypeParameterKind,
};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TableLocalData, TableTransition, TransitionExit,
    TransitionGuardNode, TransitionTargetHandle, TransitionTargetNode,
};
use syntax_trees::types::{
    DomainConstraint, FixedArrayLength, TypeReferenceHandle, TypeReferenceNode,
};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

use super::{SideTableContext, SideTableLoweringInput, lower_side_table_compilation};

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
    lower_side_table_compilation(
        SideTableLoweringInput {
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
            entry_specialization,
        },
        Default::default(),
    )
    .map(|lowered| lowered.elaboration)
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

pub(super) fn make_identifier_in(name: &str, source_id: SourceId, start: usize) -> Identifier {
    Identifier::new(
        name,
        SourceSpan {
            source_id,
            span: source_text::Span {
                start,
                end: start + name.len(),
            },
        },
    )
}

pub(super) fn make_named_type_at(
    syntax: &mut SyntaxTrees,
    name: &str,
    start: usize,
) -> TypeReferenceHandle {
    syntax
        .type_references
        .insert_named(make_identifier(name, start))
}

pub(super) fn make_reference_type(
    syntax: &mut SyntaxTrees,
    referee: TypeReferenceHandle,
    access: language_core::ReferenceAccess,
) -> TypeReferenceHandle {
    syntax.type_references.insert(TypeReferenceNode::Reference {
        access,
        referee,
        lifetime: None,
    })
}

pub(super) fn make_fixed_array_type(
    syntax: &mut SyntaxTrees,
    element_type: TypeReferenceHandle,
    length: FixedArrayLength,
) -> TypeReferenceHandle {
    syntax
        .type_references
        .insert(TypeReferenceNode::FixedArray {
            element_type,
            length,
        })
}

pub(super) fn make_constrained_type(
    syntax: &mut SyntaxTrees,
    base_type: TypeReferenceHandle,
    constraint_name: &str,
    source_offset: usize,
) -> TypeReferenceHandle {
    let constraints = syntax
        .type_references
        .insert_constraints([DomainConstraint {
            name: make_identifier(constraint_name, source_offset),
            arguments: HandleSpan::empty(),
        }]);
    syntax
        .type_references
        .insert_constrained(base_type, constraints)
}

pub(super) fn make_name_at(
    syntax: &mut SyntaxTrees,
    name: &str,
    source_offset: usize,
) -> ExpressionHandle {
    let path_member_handle = syntax
        .expressions
        .append_identifier_path_member(make_identifier(name, source_offset));
    syntax.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(path_member_handle, 1),
        application: None,
    })
}

pub(super) fn make_boolean(syntax: &mut SyntaxTrees, value: bool) -> ExpressionHandle {
    syntax.expressions.insert(ExpressionNode::Boolean(value))
}

pub(super) fn make_call(
    syntax: &mut SyntaxTrees,
    callee_name: &str,
    arguments: &[ExpressionHandle],
    source_offset: usize,
) -> ExpressionHandle {
    let callee = make_name_at(syntax, callee_name, source_offset);
    let argument_span = syntax
        .expressions
        .insert_expression_handles(arguments.iter().copied());
    syntax
        .expressions
        .insert(ExpressionNode::Call(CallRow::new(bare_call(
            callee,
            make_identifier(callee_name, source_offset),
            argument_span,
        ))))
}

pub(super) fn make_member_expression(
    syntax: &mut SyntaxTrees,
    receiver: ExpressionHandle,
    member_name: &str,
    access_source_span: SourceSpan,
    member_offset: usize,
) -> ExpressionHandle {
    syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver,
            access_source_span,
            qualifier: None,
            member: make_identifier(member_name, member_offset),
            position: None,
            case_variant: None,
        },
        Default::default(),
    )
}

pub(super) fn make_membership_expression(
    syntax: &mut SyntaxTrees,
    value: ExpressionHandle,
    domain_segments: &[&str],
) -> ExpressionHandle {
    let domain = make_identifier_path(syntax, domain_segments);
    syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value,
            domain,
            domain_arguments: Default::default(),
        },
        Default::default(),
    )
}

pub(super) fn make_local_data(
    syntax: &mut SyntaxTrees,
    name: &str,
    source_offset: usize,
    type_reference: TypeReferenceHandle,
    initial_value: ExpressionHandle,
    is_mutable: bool,
) -> StatementHandle {
    syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_identifier(name, source_offset),
            type_reference,
            initial_value,
            is_mutable,
            ..Default::default()
        })
}

pub(super) fn make_expression_contract(
    syntax: &mut SyntaxTrees,
    kind: CapabilityContractKind,
    expression: ExpressionHandle,
) -> HandleSpan<CapabilityContract> {
    let fact_handle = syntax
        .items
        .append_proof_fact(ProofFact::Expression(expression));
    let contract_handle = syntax.items.append_capability_contract(CapabilityContract {
        kind,
        facts: HandleSpan::from_parts(fact_handle, 1),
        ..Default::default()
    });
    HandleSpan::from_parts(contract_handle, 1)
}

pub(super) fn make_value_transition(
    syntax: &mut SyntaxTrees,
    value: ExpressionHandle,
) -> StatementHandle {
    make_spanned_value_transition(syntax, value, SourceSpan::default())
}

pub(super) fn make_spanned_value_transition(
    syntax: &mut SyntaxTrees,
    value: ExpressionHandle,
    source_span: SourceSpan,
) -> StatementHandle {
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(value));
    syntax
        .statements
        .insert_transition_statement(TableTransition {
            patterns: HandleSpan::empty(),
            target,
            continuation: TransitionTargetHandle::invalid(),
            guard: TransitionGuardNode::Always,
            proof_selectors: HandleSpan::empty(),
            exit: TransitionExit::Ordinary,
            subject_count: 0,
            ends_dispatch: true,
            source_span,
        })
}

pub(super) fn make_named_transition(
    syntax: &mut SyntaxTrees,
    call_expression: ExpressionHandle,
    source_span: SourceSpan,
) -> StatementHandle {
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Named(call_expression));
    syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            source_span,
            ..Default::default()
        })
}

pub(super) fn make_call_with_arguments(
    syntax: &mut SyntaxTrees,
    callee: ExpressionHandle,
    target: Identifier,
    arguments: &[ExpressionHandle],
) -> ExpressionHandle {
    let argument_span = syntax
        .expressions
        .insert_expression_handles(arguments.iter().copied());
    syntax
        .expressions
        .insert(ExpressionNode::Call(CallRow::new(bare_call(
            callee,
            target,
            argument_span,
        ))))
}

pub(super) fn push_type_parameters(
    syntax: &mut SyntaxTrees,
    parameters: &[(&str, usize, TypeParameterKind)],
) -> HandleSpan<TypeParameter> {
    push_span!(parameters.iter(), |(name, offset, kind): &(
        &str,
        usize,
        TypeParameterKind
    )| {
        syntax.items.append_type_parameter(TypeParameter {
            name: make_identifier(name, *offset),
            kind: kind.clone(),
            bounds: Default::default(),
        })
    })
}

pub(super) fn push_single_signature_trait(
    syntax: &mut SyntaxTrees,
    name: Identifier,
    is_boundary: bool,
    signature: StateSignature,
) -> (ItemHandle, StateSignatureHandle) {
    let signature_handle = syntax.items.insert_state_signature(&signature);
    let signature_slot = syntax.items.append_state_signature_handle(signature_handle);
    let trait_item = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary,
        ..plain_trait(name, HandleSpan::from_parts(signature_slot, 1))
    }));
    (trait_item, signature_handle)
}

pub(super) fn push_single_field_data(
    syntax: &mut SyntaxTrees,
    data_name: Identifier,
    field_name: Identifier,
    field_type: TypeReferenceHandle,
) -> ItemHandle {
    let field_handle = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: field_name,
            type_reference: field_type,
            ..Default::default()
        }));
    syntax.push_root_item(Item::Data(data_definition(
        data_name,
        HandleSpan::from_parts(field_handle, 1),
    )))
}

pub(super) struct SideTableBundle {
    pub(super) dense_index: DenseSyntaxIndex,
    pub(super) resolved: ResolvedSideTable,
    pub(super) typed: TypedSideTable,
    pub(super) prepared: PreparedSideTable,
}

impl SideTableBundle {
    pub(super) fn new(syntax: &SyntaxTrees, symbol_count: usize) -> Self {
        let (dense_index, resolved, typed, prepared) = build_side_tables(syntax, symbol_count);
        Self {
            dense_index,
            resolved,
            typed,
            prepared,
        }
    }

    pub(super) fn bind_item(&mut self, item: ItemHandle, symbol: SymbolId) {
        self.resolved
            .bind_item_symbol(&self.dense_index, item, symbol);
    }

    pub(super) fn bind_items(&mut self, bindings: &[(ItemHandle, SymbolId)]) {
        for &(item, symbol) in bindings {
            self.bind_item(item, symbol);
        }
    }

    pub(super) fn bind_expression_symbol(
        &mut self,
        expression: ExpressionHandle,
        symbol: SymbolId,
    ) {
        self.resolved
            .bind_expression_symbol(&self.dense_index, expression, symbol);
    }

    pub(super) fn bind_type_symbol(
        &mut self,
        type_reference: TypeReferenceHandle,
        symbol: SymbolId,
    ) -> bool {
        self.resolved
            .bind_type_symbol(&self.dense_index, type_reference, symbol)
    }

    pub(super) fn bind_type(&mut self, type_reference: TypeReferenceHandle, type_id: TypeId) {
        bind_type(&mut self.typed, &self.dense_index, type_reference, type_id);
    }

    pub(super) fn bind_types(&mut self, bindings: &[(TypeReferenceHandle, TypeId)]) {
        for &(type_reference, type_id) in bindings {
            self.bind_type(type_reference, type_id);
        }
    }

    pub(super) fn bind_expression_type(&mut self, expression: ExpressionHandle, type_id: TypeId) {
        bind_expression_type(&mut self.typed, &self.dense_index, expression, type_id);
    }

    pub(super) fn bind_expression_types(&mut self, bindings: &[(ExpressionHandle, TypeId)]) {
        for &(expression, type_id) in bindings {
            self.bind_expression_type(expression, type_id);
        }
    }

    pub(super) fn register_monomorphic(&mut self, symbol: SymbolId) -> Option<SpecId> {
        register_monomorphic_specialization(&mut self.prepared, &self.dense_index, symbol)
    }

    pub(super) fn context<'a>(&'a self, syntax: &'a SyntaxTrees) -> SideTableContext<'a> {
        SideTableContext::new(
            syntax,
            &self.dense_index,
            &self.resolved,
            &self.typed,
            &self.prepared,
        )
    }

    pub(super) fn lower(
        &self,
        syntax: &SyntaxTrees,
        entry_specialization: Option<SpecId>,
    ) -> super::Checked<super::Elaboration> {
        lower_with_specialization(
            syntax,
            &self.dense_index,
            &self.resolved,
            &self.typed,
            &self.prepared,
            entry_specialization,
        )
    }

    pub(super) fn lower_compilation(
        &self,
        syntax: &SyntaxTrees,
        entry_specialization: Option<SpecId>,
        request: super::SideTableLoweringRequest<'_>,
    ) -> super::Checked<super::SideTableLoweredOutput> {
        super::lower_side_table_compilation(
            SideTableLoweringInput {
                syntax,
                dense_index: &self.dense_index,
                resolved: &self.resolved,
                typed: &self.typed,
                prepared: &self.prepared,
                entry_specialization,
            },
            request,
        )
    }
}
