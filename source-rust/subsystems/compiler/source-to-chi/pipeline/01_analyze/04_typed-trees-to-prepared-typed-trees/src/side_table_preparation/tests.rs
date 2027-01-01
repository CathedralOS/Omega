// We exercise Stage 04's additive preparation pass with unit tests covering constant folding, specialization closure, provider bindings, conformance bounds, layout queries, and depth limits.

use std::sync::Arc;

use arena::HandleSpan;
use language_core::ReferenceAccess;
use language_core::data_layout_queries::DataLayoutQueryKind;
use numeric_literals::IntegerLiteral;
use numerics::arithmetic::ArithmeticDomain;
use prepared_source::side_table::{
    ConstEvalState, PrepareRefusalKind, PreparedCallTarget, PreparedConstValue, PreparedSideTable,
    ProviderBindingKind, SpecId,
};
use source_text::SourceId;
use symbol_resolved_trees::side_table::{
    CallRoute, CallRouteKind, ResolvedSideTable, StaticDescriptor, SymbolId,
};
use syntax_trees::expression::{
    BinaryOperator, EvidenceProjection, ExpressionHandle, ExpressionNode, StaticMachineArgument,
    StaticSymbolApplication, TableBinaryExpression, TableBlockExpression, TableCallExpression,
    TableCastExpression, TableIndexedExpression, TableMemberExpression, TableStructLiteral,
    TableStructLiteralField,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, ConformanceItem, ConformanceMember,
    ConstDefinition, ConstSyntax, DataDefinition, DataField, DataMember, DomainDefinition, Item,
    ItemHandle, Machine, MachineParameterContract, ProofFact, SatisfiesClause, State, StateHandle,
    StateParameterNode, StateSignature, StateSignatureHandle, TraitDefinition, TypeParameter,
    TypeParameterKind,
};
use syntax_trees::statement::StatementNode;
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::{DenseSyntaxIndex, FloatSpelling, SyntaxTrees};
use typed_trees::side_table::{
    CoercionEntry, CoercionKind, FixedArrayExtent, TypeId, TypeKind, TypedSideTable,
    TypedSideTableCounts,
};

use super::{
    ExplicitProviderBinding, PreparationOptions, SpecializationRequest, prepare_syntax_side_table,
    prepare_syntax_side_table_with_options,
};

fn argument_identifier(name: &str) -> Identifier {
    Identifier::new(
        name,
        source_text::SourceSpan::new(
            SourceId(0),
            source_text::Span {
                start: 1,
                end: 1 + name.len(),
            },
        ),
    )
}

fn integer(syntax: &mut SyntaxTrees, value: i64) -> ExpressionHandle {
    syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(value)))
}

fn boolean(syntax: &mut SyntaxTrees, value: bool) -> ExpressionHandle {
    syntax.expressions.insert(ExpressionNode::Boolean(value))
}

fn name_reference(syntax: &mut SyntaxTrees) -> ExpressionHandle {
    syntax.expressions.insert(ExpressionNode::Name {
        members: Default::default(),
        application: None,
    })
}

fn named_expression(syntax: &mut SyntaxTrees, name: &str) -> ExpressionHandle {
    let member_handle = syntax
        .expressions
        .append_identifier_path_member(Identifier::generated(name));
    syntax.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::from_parts(member_handle, 1),
        application: None,
    })
}

fn binary_expression(
    syntax: &mut SyntaxTrees,
    left: ExpressionHandle,
    operator: BinaryOperator,
    right: ExpressionHandle,
    policy: ArithmeticDomain,
    negation: bool,
) -> ExpressionHandle {
    syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left,
            operator,
            right,
            policy,
            negation,
        }))
}

fn exact_binary(
    syntax: &mut SyntaxTrees,
    left: ExpressionHandle,
    operator: BinaryOperator,
    right: ExpressionHandle,
) -> ExpressionHandle {
    binary_expression(
        syntax,
        left,
        operator,
        right,
        ArithmeticDomain::Exact,
        false,
    )
}

fn array_literal(syntax: &mut SyntaxTrees, elements: &[ExpressionHandle]) -> ExpressionHandle {
    let element_span = syntax
        .expressions
        .insert_expression_handles(elements.iter().copied());
    syntax
        .expressions
        .insert(ExpressionNode::ArrayLiteral(element_span))
}

fn struct_literal(
    syntax: &mut SyntaxTrees,
    constructor_name: &str,
    fields: &[(&str, ExpressionHandle)],
) -> ExpressionHandle {
    let field_span =
        syntax
            .expressions
            .insert_struct_fields(fields.iter().map(|&(field_name, value)| {
                TableStructLiteralField {
                    qualifier: None,
                    name: Identifier::generated(field_name),
                    value,
                }
            }));
    syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            zero_omitted_fields: false,
            application_type: Default::default(),
            constructor_name: Identifier::generated(constructor_name),
            fields: field_span,
        },
        Default::default(),
    )
}

fn member_access(
    syntax: &mut SyntaxTrees,
    receiver: ExpressionHandle,
    member_name: &str,
) -> ExpressionHandle {
    syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver,
            access_source_span: Default::default(),
            qualifier: None,
            member: Identifier::generated(member_name),
            position: None,
            case_variant: None,
        },
        Default::default(),
    )
}

fn indexed_access(
    syntax: &mut SyntaxTrees,
    collection: ExpressionHandle,
    index: ExpressionHandle,
) -> ExpressionHandle {
    syntax
        .expressions
        .insert(ExpressionNode::Indexed(TableIndexedExpression {
            collection,
            index,
        }))
}

fn named_type(syntax: &mut SyntaxTrees, name: &str) -> TypeReferenceHandle {
    syntax
        .type_references
        .insert_named(Identifier::generated(name))
}

fn push_constant(
    syntax: &mut SyntaxTrees,
    name: &str,
    initializer: ExpressionHandle,
) -> ItemHandle {
    syntax.push_root_item(Item::Const(ConstDefinition::from(ConstSyntax {
        name: Identifier::generated(name),
        initializer,
        ..Default::default()
    })))
}

fn push_plain_data(
    syntax: &mut SyntaxTrees,
    name: &str,
    members: HandleSpan<DataMember>,
) -> ItemHandle {
    syntax.push_root_item(Item::Data(DataDefinition {
        name: Identifier::generated(name),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        properties: Default::default(),
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members,
    }))
}

fn push_plain_trait(
    syntax: &mut SyntaxTrees,
    name: &str,
    type_parameters: HandleSpan<TypeParameter>,
    machines: HandleSpan<StateSignatureHandle>,
) -> ItemHandle {
    syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: false,
        is_public: false,
        name: Identifier::generated(name),
        lifetime_parameters: Vec::new(),
        type_parameters,
        parents: Default::default(),
        requires: Default::default(),
        machines,
        fields: Default::default(),
        requires_facts: Default::default(),
        refines: None,
        refinement_clauses: Vec::new(),
    }))
}

fn type_parameter(name: &str) -> TypeParameter {
    TypeParameter {
        name: Identifier::generated(name),
        ..Default::default()
    }
}

fn const_type_parameter(name: &str, type_reference: TypeReferenceHandle) -> TypeParameter {
    TypeParameter {
        name: Identifier::generated(name),
        kind: TypeParameterKind::Const { type_reference },
        bounds: Default::default(),
    }
}

fn push_type_parameters(
    syntax: &mut SyntaxTrees,
    parameters: impl IntoIterator<Item = TypeParameter>,
) -> HandleSpan<TypeParameter> {
    let mut first_handle = None;
    let mut count = 0u32;
    for parameter in parameters {
        let handle = syntax.items.append_type_parameter(parameter);
        first_handle.get_or_insert(handle);
        count += 1;
    }
    first_handle.map_or_else(HandleSpan::empty, |start| {
        HandleSpan::from_parts(start, count)
    })
}

fn static_argument(name: &str) -> StaticMachineArgument {
    StaticMachineArgument {
        path: Arc::from([argument_identifier(name)]),
        ..Default::default()
    }
}

fn static_type_argument(type_reference: TypeReferenceHandle) -> StaticMachineArgument {
    StaticMachineArgument {
        type_reference,
        ..Default::default()
    }
}

fn bare_call(target: Identifier) -> TableCallExpression {
    TableCallExpression {
        callee: ExpressionHandle::invalid(),
        receiver: ExpressionHandle::invalid(),
        target,
        target_is_static: false,
        is_runtime_invoke: false,
        lifetime_arguments: Arc::from([]),
        machine_arguments: Arc::from([]),
        arguments: HandleSpan::empty(),
        evidence_arguments: HandleSpan::empty(),
        operational_acknowledgement: Default::default(),
    }
}

fn insert_call(syntax: &mut SyntaxTrees, call: TableCallExpression) -> ExpressionHandle {
    syntax.expressions.insert(ExpressionNode::Call(
        syntax_trees::expression::CallRow::new(call),
    ))
}

fn static_call(
    syntax: &mut SyntaxTrees,
    target_name: &str,
    machine_arguments: impl Into<Arc<[StaticMachineArgument]>>,
) -> ExpressionHandle {
    insert_call(
        syntax,
        TableCallExpression {
            machine_arguments: machine_arguments.into(),
            ..bare_call(Identifier::generated(target_name))
        },
    )
}

fn method_call(
    syntax: &mut SyntaxTrees,
    receiver: ExpressionHandle,
    method_name: &str,
) -> ExpressionHandle {
    insert_call(
        syntax,
        TableCallExpression {
            receiver,
            ..bare_call(Identifier::generated(method_name))
        },
    )
}

fn expressions_body(
    syntax: &mut SyntaxTrees,
    state_name: &str,
    expressions: &[ExpressionHandle],
) -> HandleSpan<StateHandle> {
    let mut first_statement = None;
    for &expression in expressions {
        let statement = syntax
            .statements
            .insert(StatementNode::Expression(expression));
        let statement_handle = syntax.items.append_statement_handle(statement);
        first_statement.get_or_insert(statement_handle);
    }
    let statements = first_statement.map_or_else(HandleSpan::empty, |start| {
        HandleSpan::from_parts(start, expressions.len() as u32)
    });
    let state = syntax.items.insert_state(&State {
        name: Identifier::generated(state_name),
        statements,
        ..Default::default()
    });
    HandleSpan::from_parts(syntax.items.append_state_handle(state), 1)
}

fn expression_body(
    syntax: &mut SyntaxTrees,
    state_name: &str,
    expression: ExpressionHandle,
) -> HandleSpan<StateHandle> {
    expressions_body(syntax, state_name, &[expression])
}

fn empty_state_span(syntax: &mut SyntaxTrees, state_name: &str) -> HandleSpan<StateHandle> {
    let state = syntax.items.insert_state(&State {
        name: Identifier::generated(state_name),
        ..Default::default()
    });
    HandleSpan::from_parts(syntax.items.append_state_handle(state), 1)
}

fn push_expression_machine(
    syntax: &mut SyntaxTrees,
    machine_name: &str,
    type_parameters: HandleSpan<TypeParameter>,
    state_name: &str,
    body_expression: ExpressionHandle,
) -> ItemHandle {
    let states = expression_body(syntax, state_name, body_expression);
    syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated(machine_name),
        type_parameters,
        states,
        ..Default::default()
    }))
}

fn push_inspect_record_fields_machine(syntax: &mut SyntaxTrees) -> ItemHandle {
    let type_parameters = push_type_parameters(
        syntax,
        [
            type_parameter("T"),
            type_parameter("Visitor"),
            type_parameter("Context"),
        ],
    );
    let context_inner = named_type(syntax, "Context");
    let context_reference = syntax
        .type_references
        .insert_reference(context_inner, ReferenceAccess::Mutable);
    let parameter_node = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("context"),
            type_reference: context_reference,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let parameter_slot = syntax.items.append_state_parameter_handle(parameter_node);
    let state = syntax.items.insert_state(&State {
        name: Identifier::generated("inspect_record_fields"),
        parameters: HandleSpan::from_parts(parameter_slot, 1),
        ..Default::default()
    });
    let state_slot = syntax.items.append_state_handle(state);
    syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("inspect_record_fields"),
        type_parameters,
        states: HandleSpan::from_parts(state_slot, 1),
        ..Default::default()
    }))
}

fn build_typed_side_table(syntax: &SyntaxTrees, symbol_count: usize) -> TypedSideTable {
    let counts = syntax.table_counts();
    TypedSideTable::from_counts(TypedSideTableCounts {
        expression_count: counts.expression_count,
        type_reference_count: counts.type_reference_count,
        item_count: counts.item_count,
        statement_count: counts.statement_count,
        symbol_count,
    })
}

struct PreparationFixture {
    syntax: SyntaxTrees,
    dense_index: DenseSyntaxIndex,
    resolved: ResolvedSideTable,
    typed: TypedSideTable,
}

impl PreparationFixture {
    fn from_syntax(syntax: SyntaxTrees, symbol_count: usize) -> Self {
        let dense_index = syntax.dense_index();
        let resolved = ResolvedSideTable::from_dense_index(&dense_index);
        let typed = build_typed_side_table(&syntax, symbol_count);
        Self {
            syntax,
            dense_index,
            resolved,
            typed,
        }
    }

    fn bind_item(&mut self, item: ItemHandle, symbol: SymbolId) {
        self.resolved
            .bind_item_symbol(&self.dense_index, item, symbol);
    }

    fn bind_items(&mut self, pairs: &[(ItemHandle, SymbolId)]) {
        for &(item, symbol) in pairs {
            self.bind_item(item, symbol);
        }
    }

    fn bind_expression_symbol(&mut self, expression: ExpressionHandle, symbol: SymbolId) {
        self.resolved
            .bind_expression_symbol(&self.dense_index, expression, symbol);
    }

    fn bind_type_symbol(&mut self, type_reference: TypeReferenceHandle, symbol: SymbolId) {
        self.resolved
            .bind_type_symbol(&self.dense_index, type_reference, symbol);
    }

    fn bind_type_ref(&mut self, type_reference: TypeReferenceHandle, type_id: TypeId) {
        let slot = self
            .dense_index
            .type_reference_slot(type_reference)
            .unwrap();
        self.typed.bind_type_reference_type(slot, type_id);
    }

    fn bind_expression_type(&mut self, expression: ExpressionHandle, type_id: TypeId) {
        let slot = self.expression_slot(expression);
        self.typed.bind_expression_type(slot, type_id);
    }

    fn bind_item_type(&mut self, item: ItemHandle, type_id: TypeId) {
        let slot = self.dense_index.item_slot(item).unwrap();
        self.typed.bind_item_type(slot, type_id);
    }

    fn bind_static_descriptor(&mut self, name: &str, descriptor: StaticDescriptor) {
        assert!(
            self.resolved
                .bind_static_descriptor(argument_identifier(name).source_span(), descriptor)
        );
    }

    fn expression_slot(&self, expression: ExpressionHandle) -> u32 {
        self.dense_index.expression_slot(expression).unwrap()
    }

    fn prepare(&self) -> PreparedSideTable {
        prepare_syntax_side_table(&self.syntax, &self.dense_index, &self.resolved, &self.typed)
    }

    fn prepare_with(&self, options: PreparationOptions<'_>) -> PreparedSideTable {
        prepare_syntax_side_table_with_options(
            &self.syntax,
            &self.dense_index,
            &self.resolved,
            &self.typed,
            options,
        )
    }
}

fn assert_prepared_ok(prepared: &PreparedSideTable, context: &str) {
    assert!(
        prepared.is_ok(),
        "{context}, got: {:?}",
        prepared.refusals()
    );
}

fn assert_refuses_kind(
    prepared: &PreparedSideTable,
    expected_kind: PrepareRefusalKind,
    context: &str,
) {
    assert!(
        prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == expected_kind),
        "{context}, got: {:?}",
        prepared.refusals()
    );
}

fn find_first_specialization(
    prepared: &PreparedSideTable,
    symbol: SymbolId,
    context: &str,
) -> SpecId {
    prepared
        .specs
        .iter()
        .enumerate()
        .find(|(_, entry)| entry.declaration_symbol_id == symbol.raw())
        .map(|(slot, _)| SpecId::from_zero_based(slot))
        .expect(context)
}

fn closed_call_target_for(
    prepared: &PreparedSideTable,
    dense_index: &DenseSyntaxIndex,
    caller_spec: SpecId,
    call_expression: ExpressionHandle,
) -> Option<PreparedCallTarget> {
    let local_index = prepared
        .local_expression_index(
            caller_spec,
            dense_index.expression_slot(call_expression).unwrap(),
        )
        .unwrap();
    prepared.closed_call_target(caller_spec, local_index)
}

fn expect_closed_machine_spec(
    prepared: &PreparedSideTable,
    dense_index: &DenseSyntaxIndex,
    caller_spec: SpecId,
    call_expression: ExpressionHandle,
    context: &str,
) -> SpecId {
    match closed_call_target_for(prepared, dense_index, caller_spec, call_expression) {
        Some(PreparedCallTarget::Machine { spec_id }) => spec_id,
        other => panic!("{context}, got {other:?}"),
    }
}

#[test]
fn evaluates_dependent_constants_and_refuses_cycles_and_div_by_zero() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // const A = 6;
    let literal_six = integer(&mut syntax, 6);
    let const_a_item = push_constant(&mut syntax, "A", literal_six);

    // const B = A * 7;
    let reference_a = name_reference(&mut syntax);
    let literal_seven = integer(&mut syntax, 7);
    let multiply_expression = exact_binary(
        &mut syntax,
        reference_a,
        BinaryOperator::Multiply,
        literal_seven,
    );
    let const_b_item = push_constant(&mut syntax, "B", multiply_expression);

    // const DIV_ZERO = 10 / 0;
    let literal_ten = integer(&mut syntax, 10);
    let literal_zero = integer(&mut syntax, 0);
    let divide_expression = exact_binary(
        &mut syntax,
        literal_ten,
        BinaryOperator::Divide,
        literal_zero,
    );
    let const_divide_item = push_constant(&mut syntax, "DIV_ZERO", divide_expression);

    // const CYCLE = CYCLE;
    let reference_cycle = name_reference(&mut syntax);
    let const_cycle_item = push_constant(&mut syntax, "CYCLE", reference_cycle);

    let mut fixture = PreparationFixture::from_syntax(syntax, 20);
    let symbol_a = SymbolId::from_zero_based(10);
    let symbol_b = SymbolId::from_zero_based(11);
    let symbol_divide = SymbolId::from_zero_based(12);
    let symbol_cycle = SymbolId::from_zero_based(13);
    fixture.bind_items(&[
        (const_a_item, symbol_a),
        (const_b_item, symbol_b),
        (const_divide_item, symbol_divide),
        (const_cycle_item, symbol_cycle),
    ]);
    fixture.bind_expression_symbol(reference_a, symbol_a);
    fixture.bind_expression_symbol(reference_cycle, symbol_cycle);

    let prepared = fixture.prepare();
    assert_eq!(
        prepared.symbol_const_value(symbol_a.raw()),
        Some(PreparedConstValue::Uint(6))
    );
    assert_eq!(
        prepared.symbol_const_value(symbol_b.raw()),
        Some(PreparedConstValue::Uint(42))
    );
    assert_eq!(
        prepared.const_eval_state(symbol_b.raw()),
        ConstEvalState::Evaluated
    );
    assert_eq!(prepared.symbol_const_value(symbol_divide.raw()), None);
    assert_eq!(prepared.symbol_const_value(symbol_cycle.raw()), None);
    assert!(!prepared.is_ok());
    assert_refuses_kind(
        &prepared,
        PrepareRefusalKind::DivisionByZero,
        "10 / 0 must refuse",
    );
    assert_refuses_kind(
        &prepared,
        PrepareRefusalKind::ConstCycle,
        "cyclic const must refuse",
    );
}

#[test]
fn specializes_generic_machine_without_cloning_syntax_trees_and_closes_calls() {
    let mut syntax = SyntaxTrees::new(SourceId(2));

    // Generic template `identity<T>(x)`: body has one expression of GenericParam(1) and one coercion.
    let generic_parameters = push_type_parameters(&mut syntax, [type_parameter("T")]);
    let template_body_expression = name_reference(&mut syntax);
    let template_item = push_expression_machine(
        &mut syntax,
        "identity",
        generic_parameters,
        "entry",
        template_body_expression,
    );

    // Monomorphic caller `main` calling `identity::<u32>()`, `identity::<u64>()`,
    // a boundary provider trait, and a selection route.
    let argument_u32_ref = syntax.type_references.insert_unit();
    let argument_u64_ref = syntax.type_references.insert_unit();
    let call_u32 = static_call(
        &mut syntax,
        "identity",
        [static_type_argument(argument_u32_ref)],
    );
    let call_u64 = static_call(
        &mut syntax,
        "identity",
        [static_type_argument(argument_u64_ref)],
    );
    let call_provider = insert_call(&mut syntax, bare_call(Identifier::generated("Clock")));
    let call_selection = insert_call(&mut syntax, bare_call(Identifier::generated("select")));

    let main_states = expressions_body(
        &mut syntax,
        "entry",
        &[call_u32, call_u64, call_provider, call_selection],
    );
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("main"),
        states: main_states,
        ..Default::default()
    }));
    let boundary_trait_item = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        is_public: false,
        name: Identifier::generated("Clock"),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        parents: Default::default(),
        requires: Default::default(),
        machines: Default::default(),
        fields: Default::default(),
        requires_facts: Default::default(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));

    let expression_count_before = syntax.table_counts().expression_count;
    let mut fixture = PreparationFixture::from_syntax(syntax, 30);
    let symbol_template = SymbolId::from_zero_based(20);
    let symbol_main = SymbolId::from_zero_based(22);
    let symbol_clock = SymbolId::from_zero_based(23);
    fixture.bind_items(&[
        (template_item, symbol_template),
        (main_item, symbol_main),
        (boundary_trait_item, symbol_clock),
    ]);
    fixture.bind_expression_symbol(call_u32, symbol_template);
    fixture.bind_expression_symbol(call_u64, symbol_template);
    fixture.bind_expression_symbol(call_provider, symbol_clock);
    fixture.resolved.record_call_route(
        &fixture.dense_index,
        call_selection,
        CallRoute {
            kind: CallRouteKind::Product,
            operation: 5,
        },
    );

    let generic_param_type = fixture
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, 1, 0, 0);
    let template_body_slot = fixture.expression_slot(template_body_expression);
    fixture
        .typed
        .bind_expression_type(template_body_slot, generic_param_type);
    fixture.typed.record_coercion(CoercionEntry {
        expression_slot: template_body_slot,
        kind: CoercionKind::UntypedIntMaterialize,
        source_type: generic_param_type,
        target_type: TypeId::U64,
    });
    fixture.bind_type_ref(argument_u32_ref, TypeId::U32);
    fixture.bind_type_ref(argument_u64_ref, TypeId::U64);

    let prepared = fixture.prepare();

    // Zero SyntaxTrees cloning occurred.
    assert_eq!(
        fixture.syntax.table_counts().expression_count,
        expression_count_before
    );
    assert!(prepared.is_ok());

    let main_spec = prepared
        .find_monomorphic_specialization(symbol_main.raw())
        .expect("monomorphic main registered");
    let spec_u32 = prepared
        .find_specialization(symbol_template.raw(), &[TypeId::U32.raw()])
        .expect("identity<u32> specialized");
    let spec_u64 = prepared
        .find_specialization(symbol_template.raw(), &[TypeId::U64.raw()])
        .expect("identity<u64> specialized");
    assert!(
        spec_u32.raw() < spec_u64.raw(),
        "applications close in source order"
    );
    assert_eq!(prepared.metrics.generic_specializations_count, 2);

    // Independent per-specialization dense slices for the exact same frozen body expression!
    let local_index_u32 = prepared
        .local_expression_index(spec_u32, template_body_slot)
        .unwrap();
    let local_index_u64 = prepared
        .local_expression_index(spec_u64, template_body_slot)
        .unwrap();
    assert_eq!(local_index_u32, 0);
    assert_eq!(local_index_u64, 0);
    assert_eq!(
        prepared.specialized_type(spec_u32, local_index_u32),
        Some(TypeId::U32.raw())
    );
    assert_eq!(
        prepared.specialized_type(spec_u64, local_index_u64),
        Some(TypeId::U64.raw())
    );
    assert!(
        prepared.spec_expr_coercions.is_empty(),
        "Stage 04 avoids duplicating TypedSideTable coercions per specialization"
    );

    // Closed call targets in `main`.
    for (call_expression, expected_target) in [
        (call_u32, PreparedCallTarget::Machine { spec_id: spec_u32 }),
        (call_u64, PreparedCallTarget::Machine { spec_id: spec_u64 }),
        (
            call_provider,
            PreparedCallTarget::Provider { binding_index: 0 },
        ),
        (
            call_selection,
            PreparedCallTarget::Selection { request_id: 5 },
        ),
    ] {
        assert_eq!(
            closed_call_target_for(&prepared, &fixture.dense_index, main_spec, call_expression),
            Some(expected_target)
        );
    }
    assert_eq!(
        prepared
            .provider_binding(symbol_clock.raw(), None)
            .map(|entry| entry.kind),
        Some(ProviderBindingKind::BoundaryRequirement)
    );
}

#[test]
fn explicit_specialization_request_refuses_static_arity_mismatch() {
    let mut syntax = SyntaxTrees::new(SourceId(3));
    let generic_parameters = push_type_parameters(&mut syntax, [type_parameter("T")]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("generic_fn"),
        type_parameters: generic_parameters,
        ..Default::default()
    }));

    let mut fixture = PreparationFixture::from_syntax(syntax, 10);
    let symbol_machine = SymbolId::from_zero_based(5);
    fixture.bind_item(machine_item, symbol_machine);

    let prepared = fixture.prepare_with(PreparationOptions {
        specialization_requests: &[SpecializationRequest {
            declaration_symbol_id: symbol_machine.raw(),
            type_args: vec![TypeId::U32.raw(), TypeId::U64.raw()],
        }],
        ..Default::default()
    });

    assert!(!prepared.is_ok());
    assert_eq!(prepared.refusals().len(), 1);
    assert_eq!(
        prepared.refusals()[0].kind,
        PrepareRefusalKind::StaticArityMismatch
    );
}

#[test]
fn folds_arithmetic_policies_projections_blocks_zero_values_and_narrowing_casts() {
    let mut syntax = SyntaxTrees::new(SourceId(4));

    let literal_250 = integer(&mut syntax, 250);
    let literal_10 = integer(&mut syntax, 10);
    let wrap_add = binary_expression(
        &mut syntax,
        literal_250,
        BinaryOperator::Add,
        literal_10,
        ArithmeticDomain::Wrapping,
        false,
    );
    let const_wrap = push_constant(&mut syntax, "WRAP_U8", wrap_add);

    let sat_add = binary_expression(
        &mut syntax,
        literal_250,
        BinaryOperator::Add,
        literal_10,
        ArithmeticDomain::Saturating,
        false,
    );
    let const_sat = push_constant(&mut syntax, "SAT_U8", sat_add);

    let negated_compare = binary_expression(
        &mut syntax,
        literal_10,
        BinaryOperator::Equal,
        literal_10,
        ArithmeticDomain::Exact,
        true,
    );
    let const_negated_compare = push_constant(&mut syntax, "NEG_CMP", negated_compare);

    let array_expression = array_literal(&mut syntax, &[literal_10, literal_250]);
    let literal_one = integer(&mut syntax, 1);
    let indexed_ok = indexed_access(&mut syntax, array_expression, literal_one);
    let const_array_projection = push_constant(&mut syntax, "ARR_PROJ", indexed_ok);

    let point_literal = struct_literal(
        &mut syntax,
        "Point",
        &[("x", literal_10), ("y", literal_250)],
    );
    let member_projection = member_access(&mut syntax, point_literal, "y");
    let const_struct_projection = push_constant(&mut syntax, "STRUCT_PROJ", member_projection);

    let block_expression = syntax
        .expressions
        .insert(ExpressionNode::Block(TableBlockExpression {
            statements: HandleSpan::empty(),
            tail: literal_250,
        }));
    let const_block = push_constant(&mut syntax, "BLOCK_VAL", block_expression);

    let bool_type_ref = syntax.type_references.insert_unit();
    let zero_bool = syntax
        .expressions
        .insert(ExpressionNode::ZeroValue(bool_type_ref));
    let const_zero = push_constant(&mut syntax, "ZERO_BOOL", zero_bool);

    let literal_300 = integer(&mut syntax, 300);
    let u8_type_ref = syntax.type_references.insert_unit();
    let bad_cast = syntax.expressions.insert_cast_expression(
        TableCastExpression {
            value: literal_300,
            target_type: u8_type_ref,
            target_label: HandleSpan::empty(),
            domain: ArithmeticDomain::Exact,
            semantic_domain: HandleSpan::empty(),
            semantic_domain_arguments: HandleSpan::empty(),
            form: Default::default(),
        },
        Default::default(),
    );
    let const_bad_cast = push_constant(&mut syntax, "NARROW_OVERFLOW", bad_cast);

    let mut fixture = PreparationFixture::from_syntax(syntax, 16);
    let [
        symbol_wrap,
        symbol_sat,
        symbol_negated,
        array_projection_symbol,
        symbol_struct,
        symbol_block,
        symbol_zero,
        symbol_bad_cast,
    ] = [1, 2, 3, 4, 5, 6, 7, 8].map(SymbolId::from_zero_based);
    fixture.bind_items(&[
        (const_wrap, symbol_wrap),
        (const_sat, symbol_sat),
        (const_negated_compare, symbol_negated),
        (const_array_projection, array_projection_symbol),
        (const_struct_projection, symbol_struct),
        (const_block, symbol_block),
        (const_zero, symbol_zero),
        (const_bad_cast, symbol_bad_cast),
    ]);
    fixture.bind_expression_type(wrap_add, TypeId::U8);
    fixture.bind_expression_type(sat_add, TypeId::U8);
    fixture.bind_type_ref(bool_type_ref, TypeId::BOOL);
    fixture.bind_type_ref(u8_type_ref, TypeId::U8);

    let prepared = fixture.prepare();
    for (symbol, expected_value) in [
        (symbol_wrap, PreparedConstValue::Uint(4)),
        (symbol_sat, PreparedConstValue::Uint(255)),
        (symbol_negated, PreparedConstValue::Bool(false)),
        (array_projection_symbol, PreparedConstValue::Uint(250)),
        (symbol_struct, PreparedConstValue::Uint(250)),
        (symbol_block, PreparedConstValue::Uint(250)),
        (symbol_zero, PreparedConstValue::Bool(false)),
    ] {
        assert_eq!(
            prepared.symbol_const_value(symbol.raw()),
            Some(expected_value)
        );
    }
    assert_eq!(prepared.metrics.projection_folded_count, 2);
    assert_eq!(prepared.symbol_const_value(symbol_bad_cast.raw()), None);
    assert!(prepared.refusals().iter().any(|refusal| {
        refusal.kind == PrepareRefusalKind::ConstOverflow
            && refusal.related_symbol_id == symbol_bad_cast.raw()
    }));
}

#[test]
fn explicit_provider_binding_closes_provider_machine_and_substitutes_compound_reference() {
    let mut syntax = SyntaxTrees::new(SourceId(5));

    // Generic provider realization machine `impl_op<T>`: body expression has type `@T`.
    let generic_parameters = push_type_parameters(&mut syntax, [type_parameter("T")]);
    let provider_body_expression = name_reference(&mut syntax);
    let provider_item = push_expression_machine(
        &mut syntax,
        "impl_op",
        generic_parameters,
        "entry",
        provider_body_expression,
    );

    // Caller `main` invokes boundary requirement `Req::<u32>()`.
    let argument_u32_ref = syntax.type_references.insert_unit();
    let call_requirement =
        static_call(&mut syntax, "Req", [static_type_argument(argument_u32_ref)]);
    let main_item = push_expression_machine(
        &mut syntax,
        "main",
        HandleSpan::empty(),
        "entry",
        call_requirement,
    );

    let mut fixture = PreparationFixture::from_syntax(syntax, 40);
    let symbol_provider = SymbolId::from_zero_based(30);
    let symbol_main = SymbolId::from_zero_based(31);
    let symbol_requirement = SymbolId::from_zero_based(32);
    fixture.bind_items(&[(provider_item, symbol_provider), (main_item, symbol_main)]);
    fixture.bind_expression_symbol(call_requirement, symbol_requirement);

    let generic_t = fixture
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, 1, 0, 0);
    let reference_generic_t = fixture.typed.type_pool.intern_reference(generic_t, 0);
    let reference_u32 = fixture.typed.type_pool.intern_reference(TypeId::U32, 0);
    let provider_body_slot = fixture.expression_slot(provider_body_expression);
    fixture
        .typed
        .bind_expression_type(provider_body_slot, reference_generic_t);
    fixture.bind_type_ref(argument_u32_ref, TypeId::U32);

    let prepared = fixture.prepare_with(PreparationOptions {
        specialization_requests: &[],
        explicit_provider_bindings: &[ExplicitProviderBinding {
            requirement_symbol_id: symbol_requirement.raw(),
            provider_symbol_id: symbol_provider.raw(),
            kind: ProviderBindingKind::HostService,
        }],
        ..Default::default()
    });

    assert!(prepared.is_ok());
    let main_spec = prepared
        .find_monomorphic_specialization(symbol_main.raw())
        .expect("main registered");
    assert_eq!(
        closed_call_target_for(&prepared, &fixture.dense_index, main_spec, call_requirement),
        Some(PreparedCallTarget::Provider { binding_index: 0 })
    );
    // Provider realization `impl_op::<u32>` was automatically closed and its `@T` substituted to `@u32`!
    let provider_spec = prepared
        .find_specialization(symbol_provider.raw(), &[TypeId::U32.raw()])
        .expect("provider realization closed");
    let provider_local = prepared
        .local_expression_index(provider_spec, provider_body_slot)
        .unwrap();
    assert_eq!(
        prepared.specialized_type(provider_spec, provider_local),
        Some(reference_u32.raw())
    );
}

#[test]
fn indexes_conformance_methods_dispatches_by_receiver_and_prepares_domain_predicates() {
    let mut syntax = SyntaxTrees::new(SourceId(6));

    // Conformance for `u32` implementing `score` with a body expression `10 + 5`.
    let literal_ten = integer(&mut syntax, 10);
    let literal_five = integer(&mut syntax, 5);
    let method_add = exact_binary(&mut syntax, literal_ten, BinaryOperator::Add, literal_five);
    let method_states = expression_body(&mut syntax, "entry", method_add);
    let conformance_member = syntax
        .items
        .append_conformance_member(ConformanceMember::Machine(Machine {
            name: Identifier::generated("score"),
            states: method_states,
            ..Default::default()
        }));
    let u32_argument_ref = syntax.type_references.insert_unit();
    let trait_arguments = syntax
        .type_references
        .insert_type_reference_handles([u32_argument_ref]);
    let conformance_item = syntax.push_root_item(Item::Conformance(ConformanceItem {
        is_public: true,
        trait_name: Identifier::generated("Scorable"),
        trait_arguments,
        members: HandleSpan::from_parts(conformance_member, 1),
        ..Default::default()
    }));

    // Caller `main` calls `receiver.score()` where `receiver: u32`.
    let receiver_expression = name_reference(&mut syntax);
    let score_call = method_call(&mut syntax, receiver_expression, "score");
    let main_item = push_expression_machine(
        &mut syntax,
        "main",
        HandleSpan::empty(),
        "entry",
        score_call,
    );

    // Domain `Bounded::u32` with predicate `self > (2 + 3)`.
    let domain_carrier_ref = syntax.type_references.insert_unit();
    let self_reference = name_reference(&mut syntax);
    let literal_two = integer(&mut syntax, 2);
    let literal_three = integer(&mut syntax, 3);
    let bound_add = exact_binary(&mut syntax, literal_two, BinaryOperator::Add, literal_three);
    let predicate_compare = exact_binary(
        &mut syntax,
        self_reference,
        BinaryOperator::Greater,
        bound_add,
    );
    let fact_handle = syntax
        .items
        .append_proof_fact(ProofFact::Expression(predicate_compare));
    let domain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
        name: Identifier::generated("Bounded"),
        target_type: domain_carrier_ref,
        facts: HandleSpan::from_parts(fact_handle, 1),
        ..Default::default()
    }));

    let mut fixture = PreparationFixture::from_syntax(syntax, 50);
    let symbol_conformance = SymbolId::from_zero_based(40);
    let symbol_main = SymbolId::from_zero_based(41);
    let symbol_requirement = SymbolId::from_zero_based(42);
    let symbol_domain = SymbolId::from_zero_based(43);
    fixture.bind_items(&[
        (conformance_item, symbol_conformance),
        (main_item, symbol_main),
        (domain_item, symbol_domain),
    ]);
    fixture.bind_expression_symbol(score_call, symbol_requirement);
    fixture.bind_type_ref(u32_argument_ref, TypeId::U32);
    fixture.bind_type_ref(domain_carrier_ref, TypeId::U32);
    fixture.bind_expression_type(receiver_expression, TypeId::U32);

    let prepared = fixture.prepare();
    assert!(prepared.is_ok());

    let main_spec = prepared
        .find_monomorphic_specialization(symbol_main.raw())
        .expect("main registered");
    let method_spec = expect_closed_machine_spec(
        &prepared,
        &fixture.dense_index,
        main_spec,
        score_call,
        "expected conformance method call to close to a machine specialization",
    );
    let add_local = prepared
        .local_expression_index(method_spec, fixture.expression_slot(method_add))
        .unwrap();
    let folded_id = prepared
        .specialized_const_id(method_spec, add_local)
        .expect("conformance method body const folded");
    assert_eq!(
        prepared.const_value(folded_id),
        Some(PreparedConstValue::Uint(15))
    );

    assert_eq!(
        prepared.expression_const_value(fixture.expression_slot(bound_add)),
        Some(PreparedConstValue::Uint(5))
    );
    assert!(prepared.metrics.domain_checks_count >= 2);
}

#[test]
fn closes_path_based_static_type_arguments_across_nested_generic_calls() {
    check_forwarded_type("u64");
    check_forwarded_type("Record");
}

fn check_forwarded_type(argument: &str) {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    let same_parameters = push_type_parameters(&mut syntax, [type_parameter("T")]);
    let same_body = boolean(&mut syntax, false);
    let same_item =
        push_expression_machine(&mut syntax, "same", same_parameters, "entry", same_body);

    let compare_parameters = push_type_parameters(
        &mut syntax,
        [TypeParameter {
            name: argument_identifier("T"),
            ..Default::default()
        }],
    );
    let call_same = static_call(&mut syntax, "same", [static_argument("T")]);
    let compare_item = push_expression_machine(
        &mut syntax,
        "compare",
        compare_parameters,
        "entry",
        call_same,
    );

    let call_compare = static_call(&mut syntax, "compare", [static_argument(argument)]);
    let main_item = push_expression_machine(
        &mut syntax,
        "main",
        HandleSpan::empty(),
        "entry",
        call_compare,
    );

    // Two exported types share a spelling. Resolution selected the later one.
    let other_record = push_plain_data(&mut syntax, "Record", Default::default());
    let selected_record = push_plain_data(&mut syntax, "Record", Default::default());

    let mut fixture = PreparationFixture::from_syntax(syntax, 10);
    let [
        symbol_same,
        symbol_compare,
        symbol_main,
        parameter_symbol,
        selected_symbol,
        other_symbol,
    ] = [1, 2, 3, 4, 5, 6].map(SymbolId::from_zero_based);
    fixture.bind_items(&[
        (same_item, symbol_same),
        (compare_item, symbol_compare),
        (main_item, symbol_main),
    ]);
    fixture.bind_expression_symbol(call_same, symbol_same);
    fixture.bind_expression_symbol(call_compare, symbol_compare);
    let occurrence = argument_identifier("T").source_span();
    fixture
        .resolved
        .parameter_symbols
        .push((occurrence, parameter_symbol));
    fixture.bind_static_descriptor("T", StaticDescriptor::Declaration(parameter_symbol));

    for (item, symbol) in [
        (other_record, other_symbol),
        (selected_record, selected_symbol),
    ] {
        fixture.bind_item(item, symbol);
        let record_type = fixture
            .typed
            .type_pool
            .intern(TypeKind::Data, symbol.raw(), 0, 0);
        fixture.bind_item_type(item, record_type);
    }
    let expected = if argument == "Record" {
        fixture.bind_static_descriptor(argument, StaticDescriptor::Data(selected_symbol));
        fixture
            .typed
            .item_type(fixture.dense_index.item_slot(selected_record).unwrap())
            .unwrap()
    } else {
        fixture.typed.set_builtin_operands(vec![(
            argument_identifier(argument).source_span(),
            TypeId::U64,
        )]);
        TypeId::U64
    };

    let prepared = fixture.prepare();
    assert_prepared_ok(
        &prepared,
        "expected path-based static type arguments to close cleanly",
    );

    let main_spec = prepared
        .find_monomorphic_specialization(symbol_main.raw())
        .expect("main registered");
    let compare_spec = expect_closed_machine_spec(
        &prepared,
        &fixture.dense_index,
        main_spec,
        call_compare,
        &format!("expected compare::<{argument}>() to close to a concrete machine specialization"),
    );
    assert_eq!(
        prepared.specialization_type_args(compare_spec),
        &[expected.raw()]
    );

    let same_spec = expect_closed_machine_spec(
        &prepared,
        &fixture.dense_index,
        compare_spec,
        call_same,
        &format!(
            "expected same::<T>() inside compare::<{argument}>() to close to same::<{argument}>"
        ),
    );
    assert_eq!(
        prepared.specialization_type_args(same_spec),
        &[expected.raw()]
    );
}

#[test]
fn folds_compound_struct_and_array_constants_and_const_symbol_projections() {
    let mut syntax = SyntaxTrees::new(SourceId(12));

    let literal_true = boolean(&mut syntax, true);
    let inner_literal = struct_literal(&mut syntax, "Inner", &[("flag", literal_true)]);
    let literal_24 = integer(&mut syntax, 24);
    let outer_literal = struct_literal(
        &mut syntax,
        "Outer",
        &[("count", literal_24), ("inner", inner_literal)],
    );
    let const_outer = push_constant(&mut syntax, "OUTER", outer_literal);

    let reference_outer = name_reference(&mut syntax);
    let outer_count = member_access(&mut syntax, reference_outer, "count");
    let const_count = push_constant(&mut syntax, "COUNT", outer_count);

    let literal_ten = integer(&mut syntax, 10);
    let literal_twenty = integer(&mut syntax, 20);
    let items_array = array_literal(&mut syntax, &[literal_ten, literal_twenty]);
    let const_items = push_constant(&mut syntax, "ITEMS", items_array);

    let reference_items = name_reference(&mut syntax);
    let literal_one = integer(&mut syntax, 1);
    let items_second = indexed_access(&mut syntax, reference_items, literal_one);
    let const_second = push_constant(&mut syntax, "SECOND", items_second);

    let mut fixture = PreparationFixture::from_syntax(syntax, 10);
    let [symbol_outer, symbol_count, symbol_items, symbol_second] =
        [1, 2, 3, 4].map(SymbolId::from_zero_based);
    fixture.bind_items(&[
        (const_outer, symbol_outer),
        (const_count, symbol_count),
        (const_items, symbol_items),
        (const_second, symbol_second),
    ]);
    fixture.bind_expression_symbol(reference_outer, symbol_outer);
    fixture.bind_expression_symbol(reference_items, symbol_items);

    let prepared = fixture.prepare();
    assert_prepared_ok(
        &prepared,
        "expected compound struct/array constants to prepare cleanly",
    );
    assert!(matches!(
        prepared.symbol_const_value(symbol_outer.raw()),
        Some(PreparedConstValue::EvaluatedRef { .. })
    ));
    assert!(matches!(
        prepared.symbol_const_value(symbol_items.raw()),
        Some(PreparedConstValue::EvaluatedRef { .. })
    ));
    assert_eq!(
        prepared.symbol_const_value(symbol_count.raw()),
        Some(PreparedConstValue::Uint(24))
    );
    assert_eq!(
        prepared.symbol_const_value(symbol_second.raw()),
        Some(PreparedConstValue::Uint(20))
    );
}

#[test]
fn closes_builtin_atomic_method_calls_and_refuses_unknown_methods() {
    let run_atomic_call =
        |source_id: usize, machine_name: &str, method_name: &str, as_reference: bool| {
            let mut syntax = SyntaxTrees::new(SourceId(source_id));
            let atomic_type_ref = named_type(&mut syntax, "AtomicU32");
            let receiver = name_reference(&mut syntax);
            let call_expression = method_call(&mut syntax, receiver, method_name);
            let machine_item = push_expression_machine(
                &mut syntax,
                machine_name,
                HandleSpan::empty(),
                "entry",
                call_expression,
            );

            let mut fixture = PreparationFixture::from_syntax(syntax, 10);
            let symbol_atomic = SymbolId::from_zero_based(1);
            let symbol_machine = SymbolId::from_zero_based(2);
            fixture.bind_type_symbol(atomic_type_ref, symbol_atomic);
            fixture.bind_item(machine_item, symbol_machine);

            let atomic_data_type =
                fixture
                    .typed
                    .type_pool
                    .intern(TypeKind::Data, symbol_atomic.raw(), 0, 0);
            let receiver_type = if as_reference {
                fixture
                    .typed
                    .type_pool
                    .intern(TypeKind::Reference, atomic_data_type.raw(), 0, 0)
            } else {
                atomic_data_type
            };
            fixture.bind_expression_type(receiver, receiver_type);
            let prepared = fixture.prepare();
            (fixture, prepared, symbol_machine, call_expression)
        };

    let (good_fixture, prepared, symbol_good, good_call) =
        run_atomic_call(13, "good_atomic", "fetch_or", true);
    assert_prepared_ok(
        &prepared,
        "expected builtin AtomicU32::fetch_or to close cleanly",
    );
    let good_spec = prepared
        .find_monomorphic_specialization(symbol_good.raw())
        .expect("good_atomic registered");
    assert_eq!(
        closed_call_target_for(&prepared, &good_fixture.dense_index, good_spec, good_call),
        Some(PreparedCallTarget::Boundary { application_id: 0 })
    );

    // Negative twin: unknown method on AtomicU32 must fail closed with UnresolvedCallTarget.
    let (_, bad_prepared, _, _) = run_atomic_call(14, "bad_atomic", "not_an_atomic_op", false);
    assert_refuses_kind(
        &bad_prepared,
        PrepareRefusalKind::UnresolvedCallTarget,
        "unknown method on AtomicU32 must fail closed with UnresolvedCallTarget",
    );
}

#[test]
fn float_constant_rounds_the_anonymous_expression_once() {
    let fold = |format, large_text: &str, small_text: &str| {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let large = syntax
            .expressions
            .insert(ExpressionNode::Float(FloatSpelling::generated(large_text)));
        let unit = syntax
            .expressions
            .insert(ExpressionNode::Float(FloatSpelling::generated(small_text)));
        let sum = exact_binary(&mut syntax, large, BinaryOperator::Add, unit);
        let other = syntax
            .expressions
            .insert(ExpressionNode::Float(FloatSpelling::generated(large_text)));
        let result = exact_binary(&mut syntax, sum, BinaryOperator::Subtract, other);
        let item = push_constant(&mut syntax, "OFFSET", result);
        let mut fixture = PreparationFixture::from_syntax(syntax, 4);
        let symbol = SymbolId::from_zero_based(1);
        fixture.bind_item(item, symbol);
        fixture.bind_expression_type(result, format);
        fixture.prepare().symbol_const_value(symbol.raw())
    };
    // Rounding either sum before subtraction loses the unit.
    for (format, large_text) in [
        (TypeId::F32, "16777216.0"),
        (TypeId::F64, "9007199254740992.0"),
    ] {
        assert_eq!(
            fold(format, large_text, "1.0"),
            Some(PreparedConstValue::FloatBits(1.0f64.to_bits()))
        );
    }
    assert_eq!(
        fold(TypeId::F32, "1.0", "0.1"),
        Some(PreparedConstValue::FloatBits(f64::from(0.1f32).to_bits()))
    );
}

#[test]
fn side_table_const_division_accepts_exact_untyped_quotient_and_refuses_fractional_intermediate() {
    let build_const_division = |numerator: i64, denominator: i64| {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let left_operand = integer(&mut syntax, numerator);
        let right_operand = integer(&mut syntax, denominator);
        let divide_expression = exact_binary(
            &mut syntax,
            left_operand,
            BinaryOperator::Divide,
            right_operand,
        );
        let two = integer(&mut syntax, 2);
        let multiply_expression = exact_binary(
            &mut syntax,
            divide_expression,
            BinaryOperator::Multiply,
            two,
        );
        let const_item = push_constant(&mut syntax, "X", multiply_expression);
        let mut fixture = PreparationFixture::from_syntax(syntax, 4);
        fixture.bind_item(const_item, SymbolId::from_zero_based(1));
        let prepared = fixture.prepare();
        let folded = prepared
            .expression_const_id(fixture.expression_slot(multiply_expression))
            .and_then(|const_id| prepared.const_value(const_id));
        (prepared, folded)
    };

    // Positive twin: `(6 / 2) * 2` has an exact integer quotient (6 % 2 == 0) -> folds to 6.
    let (exact_prepared, folded_exact) = build_const_division(6, 2);
    assert_prepared_ok(
        &exact_prepared,
        "exact untyped division `(6 / 2) * 2` must fold cleanly",
    );
    assert_eq!(folded_exact, Some(PreparedConstValue::Uint(6)));

    // Negative twin: `(5 / 2) * 2` has a fractional intermediate (5 % 2 != 0) -> must refuse.
    let (fractional_prepared, _) = build_const_division(5, 2);
    assert_refuses_kind(
        &fractional_prepared,
        PrepareRefusalKind::NonConstExpression,
        "untyped division with fractional intermediate `(5 / 2) * 2` must fail closed",
    );
}

#[test]
fn implicit_integer_landing_checks_intermediate_steps_outside_const_initializers() {
    use BinaryOperator::{Add, Divide, Multiply};

    for (values, operators, destination, expected) in [
        ([5, 2, 2], [Divide, Multiply], TypeId::U8, None),
        ([6, 2, 2], [Divide, Multiply], TypeId::U8, Some(6)),
        ([260, 97, 98], [Add, Add], TypeId::U32, Some(455)),
        ([250, 6, 1], [Add, Add], TypeId::U8, None),
    ] {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let [first, second, third] = values.map(|value| integer(&mut syntax, value));
        let intermediate = exact_binary(&mut syntax, first, operators[0], second);
        let expression = exact_binary(&mut syntax, intermediate, operators[1], third);
        let mut fixture = PreparationFixture::from_syntax(syntax, 0);
        for operand in [first, second, third, intermediate] {
            fixture.bind_expression_type(operand, TypeId::UNTYPED_INT);
        }
        let expression_slot = fixture.expression_slot(expression);
        fixture
            .typed
            .bind_expression_type(expression_slot, destination);
        fixture.typed.record_coercion(CoercionEntry {
            expression_slot,
            kind: CoercionKind::UntypedIntMaterialize,
            source_type: TypeId::UNTYPED_INT,
            target_type: destination,
        });
        let index = super::DeclarationIndex::build(
            &fixture.syntax,
            &fixture.dense_index,
            &fixture.resolved,
            &fixture.typed,
        );
        let inputs = super::IndexedPreparationInputs {
            syntax: &fixture.syntax,
            dense_index: &fixture.dense_index,
            resolved: &fixture.resolved,
            typed: &fixture.typed,
            index: &index,
        };
        let mut prepared = PreparedSideTable::new();
        let folded = super::evaluate_const_expression(inputs, &mut prepared, expression, false, 0)
            .and_then(|const_id| prepared.const_value(const_id));
        assert_eq!(folded, expected.map(PreparedConstValue::Uint), "{values:?}");
        if expected.is_some() {
            assert!(prepared.is_ok(), "{:?}", prepared.refusals());
        } else if operators[0] == Add {
            assert_eq!(prepared.refusals().len(), 1);
            assert_eq!(
                prepared.refusals()[0].kind,
                PrepareRefusalKind::ConstOverflow
            );
        } else {
            assert_eq!(prepared.refusals().len(), 1);
            assert_eq!(
                prepared.refusals()[0].kind,
                PrepareRefusalKind::NonConstExpression
            );
            assert!(
                prepared
                    .refusal_detail(0)
                    .unwrap()
                    .contains("integral arithmetic at every step")
            );
        }
    }
}

#[test]
fn side_table_closes_atomic_once_callable_fields_evidence_args_and_partial_generics() {
    use super::is_builtin_atomic_method;

    // 1. Atomic `compare_exchange_once` / `try_exchange_once` close cleanly.
    assert!(is_builtin_atomic_method("compare_exchange_once"));
    assert!(is_builtin_atomic_method("try_exchange_once"));
    assert!(!is_builtin_atomic_method("not_an_atomic_op"));

    // 2. Indirect callable expression (`(s.step)(s.state)`) closes cleanly;
    //    non-callable expression fails closed with UnresolvedCallTarget.
    let build_indirect_call = |callee_is_callable: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let callee_expression = name_reference(&mut syntax);
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                callee: callee_expression,
                ..bare_call(Default::default())
            },
        );
        let main_item = push_expression_machine(
            &mut syntax,
            "main",
            HandleSpan::empty(),
            "entry",
            call_expression,
        );
        let mut fixture = PreparationFixture::from_syntax(syntax, 4);
        fixture.bind_item(main_item, SymbolId::from_zero_based(1));
        let callee_type = if callee_is_callable {
            fixture.typed.type_pool.intern(TypeKind::Machine, 0, 0, 0)
        } else {
            TypeId::U32
        };
        fixture.bind_expression_type(callee_expression, callee_type);
        fixture.prepare()
    };
    assert_prepared_ok(
        &build_indirect_call(true),
        "callable-typed expression call must close cleanly",
    );
    assert_refuses_kind(
        &build_indirect_call(false),
        PrepareRefusalKind::UnresolvedCallTarget,
        "non-callable expression call must fail closed with UnresolvedCallTarget",
    );

    // 3. Evidence-projection static argument preserves arity, partial explicit args close cleanly,
    //    and excess explicit args fail closed with StaticArityMismatch.
    let build_generic_call = |explicit_argument_count: usize, use_evidence_projection: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        let type_parameters = if use_evidence_projection {
            push_type_parameters(&mut syntax, [type_parameter("T")])
        } else {
            push_type_parameters(
                &mut syntax,
                [type_parameter("T"), type_parameter("Context")],
            )
        };
        let callee_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("helper"),
            type_parameters,
            ..Default::default()
        }));
        let callee_expression = name_reference(&mut syntax);
        let value_argument = integer(&mut syntax, 1);
        let arguments = syntax
            .expressions
            .insert_expression_handles([value_argument]);
        let machine_arguments: Vec<StaticMachineArgument> = if use_evidence_projection {
            vec![StaticMachineArgument {
                evidence_projection: Some(EvidenceProjection {
                    term: Identifier::generated("held"),
                    member: Identifier::generated("count"),
                }),
                ..Default::default()
            }]
        } else {
            (0..explicit_argument_count)
                .map(|_| StaticMachineArgument {
                    path: Arc::from([Identifier::generated("u32")]),
                    ..Default::default()
                })
                .collect()
        };
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                callee: callee_expression,
                machine_arguments: machine_arguments.into(),
                arguments,
                ..bare_call(Default::default())
            },
        );
        let main_item = push_expression_machine(
            &mut syntax,
            "main",
            HandleSpan::empty(),
            "entry",
            call_expression,
        );
        let mut fixture = PreparationFixture::from_syntax(syntax, 4);
        let symbol_helper = SymbolId::from_zero_based(1);
        let symbol_main = SymbolId::from_zero_based(2);
        fixture.bind_items(&[(callee_item, symbol_helper), (main_item, symbol_main)]);
        fixture.bind_expression_symbol(callee_expression, symbol_helper);
        fixture.typed.set_builtin_operands(vec![(
            Identifier::generated("u32").source_span(),
            TypeId::U32,
        )]);
        fixture.prepare()
    };
    assert_prepared_ok(
        &build_generic_call(1, true),
        "evidence-projection static argument must preserve arity",
    );
    assert_prepared_ok(
        &build_generic_call(1, false),
        "partial explicit static arguments with inferred trailing parameter must close cleanly",
    );
    assert_refuses_kind(
        &build_generic_call(3, false),
        PrepareRefusalKind::StaticArityMismatch,
        "excess explicit static arguments must fail closed with StaticArityMismatch",
    );
}

#[test]
fn prepares_build_facet_method_calls_and_refuses_unknown_build_facet_method() {
    let run_facet_call = |facet_name: &str, method_name: &str, installed: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let facet_data_item = push_plain_data(&mut syntax, facet_name, Default::default());
        let receiver_expression = name_reference(&mut syntax);
        let call_expression = method_call(&mut syntax, receiver_expression, method_name);
        let main_item = push_expression_machine(
            &mut syntax,
            "build",
            HandleSpan::empty(),
            "build",
            call_expression,
        );

        let mut fixture = PreparationFixture::from_syntax(syntax, 4);
        let symbol_facet = SymbolId::from_zero_based(1);
        let symbol_main = SymbolId::from_zero_based(2);
        fixture.bind_items(&[(facet_data_item, symbol_facet), (main_item, symbol_main)]);
        let facet_type =
            fixture
                .typed
                .type_pool
                .intern(TypeKind::Data, symbol_facet.raw(), 0, TypeId::NONE);
        fixture.bind_expression_type(receiver_expression, facet_type);
        if installed
            && let Some(method) = language_core::build_operations::BuildFacet::installed(facet_name)
                .and_then(|facet| facet.method(method_name))
        {
            fixture
                .typed
                .record_build_method(fixture.expression_slot(call_expression), method);
        }
        fixture.prepare()
    };

    for (facet, method) in [
        ("BuildLog", "write_line"),
        ("BuildTests", "group"),
        ("BuildDeclarations", "entry"),
    ] {
        assert_prepared_ok(
            &run_facet_call(facet, method, true),
            &format!("{facet}::{method} facet method must prepare cleanly"),
        );
    }
    for (facet, method, installed, context) in [
        (
            "BuildTests",
            "group",
            false,
            "a same-named user record cannot register tests",
        ),
        (
            "BuildLog",
            "nonexistent",
            true,
            "unknown BuildLog method must fail closed with UnresolvedCallTarget",
        ),
        (
            "OrdinaryData",
            "write_line",
            true,
            "ordinary non-facet Data receiver must still fail closed with UnresolvedCallTarget",
        ),
    ] {
        assert_refuses_kind(
            &run_facet_call(facet, method, installed),
            PrepareRefusalKind::UnresolvedCallTarget,
            context,
        );
    }
}

fn layout_query(
    syntax: &mut SyntaxTrees,
    query: &str,
    name: &str,
    type_reference: TypeReferenceHandle,
) -> ExpressionHandle {
    let argument = if type_reference.is_valid() {
        static_type_argument(type_reference)
    } else {
        StaticMachineArgument {
            path: Arc::from([Identifier::generated(name)]),
            ..Default::default()
        }
    };
    static_call(syntax, query, [argument])
}

#[test]
fn preparation_requires_a_layout_route_and_one_type_operand() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let direct = layout_query(&mut syntax, "size_of", "u24", Default::default());
    let ExpressionNode::Call(mut duplicate) = syntax.expressions.expression(direct).clone() else {
        unreachable!()
    };
    let argument = duplicate.machine_arguments[0].clone();
    duplicate.update(|call| call.machine_arguments = Arc::from([argument.clone(), argument]));
    let extra = syntax
        .expressions
        .insert_spanned(ExpressionNode::Call(duplicate), Default::default());
    let items = [
        push_constant(&mut syntax, "ORDINARY", direct),
        push_constant(&mut syntax, "EXTRA", extra),
    ];

    let mut fixture = PreparationFixture::from_syntax(syntax, 3);
    for (index, item) in items.into_iter().enumerate() {
        fixture.bind_item(item, SymbolId::from_zero_based(index + 1));
    }
    fixture.resolved.record_call_route(
        &fixture.dense_index,
        extra,
        CallRoute {
            kind: CallRouteKind::DataLayout(DataLayoutQueryKind::Size),
            operation: 0,
        },
    );
    let prepared = fixture.prepare();
    for kind in [
        PrepareRefusalKind::NonConstExpression,
        PrepareRefusalKind::StaticArityMismatch,
    ] {
        assert_refuses_kind(
            &prepared,
            kind,
            "expected layout route / static arity refusal",
        );
    }
}

#[test]
fn layout_queries_distinguish_extent_from_alignment_for_named_and_typed_operands() {
    for (name, bits, size, alignment) in [
        ("Unit", 0, 0, 1),
        ("bool1", 1, 1, 1),
        ("bool24", 24, 3, 4),
        ("bool128", 128, 16, 8),
        ("bool4096", 4096, 512, 8),
        ("u1", 1, 1, 1),
        ("u24", 24, 3, 4),
        ("i33", 33, 5, 8),
        ("u128", 128, 16, 8),
        ("i4096", 4096, 512, 8),
    ] {
        for (query, expected) in [("size_of", size), ("align_of", alignment)] {
            let mut syntax = SyntaxTrees::new(SourceId(1));
            let reference = syntax.type_references.insert_unit();
            let named_query = layout_query(&mut syntax, query, name, Default::default());
            let typed_query = layout_query(&mut syntax, query, name, reference);
            let named_item = push_constant(&mut syntax, "NAMED", named_query);
            let typed_item = push_constant(&mut syntax, "TYPED", typed_query);

            let mut fixture = PreparationFixture::from_syntax(syntax, 3);
            let query_kind = DataLayoutQueryKind::from_target_name(query).unwrap();
            for query_expression in [named_query, typed_query] {
                fixture.resolved.record_call_route(
                    &fixture.dense_index,
                    query_expression,
                    CallRoute {
                        kind: CallRouteKind::DataLayout(query_kind),
                        operation: 0,
                    },
                );
            }
            let symbols = [SymbolId::from_zero_based(1), SymbolId::from_zero_based(2)];
            fixture.bind_items(&[(named_item, symbols[0]), (typed_item, symbols[1])]);

            let value_type = if bits == 0 {
                TypeId::UNIT
            } else if name.starts_with("bool") {
                fixture
                    .typed
                    .type_pool
                    .intern_boolean(u64::from(bits))
                    .unwrap()
            } else {
                fixture.typed.type_pool.intern(
                    TypeKind::Int,
                    u32::from(name.starts_with('i')),
                    bits,
                    TypeId::NONE,
                )
            };
            fixture.typed.record_applied_call_argument(
                fixture.expression_slot(named_query),
                0,
                value_type,
            );
            fixture.bind_type_ref(reference, value_type);

            let prepared = fixture.prepare();
            for symbol in symbols {
                let const_id = prepared.symbol_const_id(symbol.raw()).unwrap();
                assert_eq!(
                    prepared.const_value(const_id),
                    Some(PreparedConstValue::Uint(expected)),
                    "{query}::<{name}>()"
                );
            }
        }
    }
}

#[test]
fn layout_of_a_boolean_constant_uses_the_carrier_row() {
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    // Truth-only boolean constants have no storage width and must not invent a 1-byte layout.
    let truth_only = typed.type_pool.intern_const_bool(true);
    assert!(
        super::layout_queries::primitive(
            &typed,
            truth_only,
            layout_planning::standalone_integer_geometry,
        )
        .is_none()
    );
    // Constants with an explicit sized Boolean carrier unwrap to that carrier row's geometry.
    for (width, expected) in [(8u64, (1u64, 1u64)), (24u64, (3u64, 4u64))] {
        let carrier = typed.type_pool.intern_boolean(width).unwrap();
        let sized_const = typed
            .type_pool
            .intern(TypeKind::ConstInteger, carrier.raw(), 1, 0);
        let geometry = super::layout_queries::primitive(
            &typed,
            sized_const,
            layout_planning::standalone_integer_geometry,
        )
        .unwrap();
        assert_eq!((geometry.byte_size, geometry.byte_alignment), expected);
    }
}

#[test]
fn boolean_fields_use_field_alignment_and_never_truncate_widths() {
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let flag = typed.type_pool.intern_boolean(128).unwrap();
    let field =
        super::layout_queries::primitive(&typed, flag, layout_planning::field_integer_geometry)
            .unwrap();
    assert_eq!((field.byte_size, field.byte_alignment), (16, 16));
    for width in [4097, 65536 + 8, (1 << 32) + 8, u64::MAX] {
        let flag = typed.type_pool.intern_boolean(width).unwrap();
        assert!(
            super::layout_queries::primitive(
                &typed,
                flag,
                layout_planning::standalone_integer_geometry
            )
            .is_none()
        );
    }
}

#[test]
fn evaluates_const_layout_queries_and_refuses_non_const_runtime_call() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    let size_u8_call = layout_query(&mut syntax, "size_of", "u8", Default::default());
    let literal_one_a = integer(&mut syntax, 1);
    let add_u8 = exact_binary(
        &mut syntax,
        size_u8_call,
        BinaryOperator::Add,
        literal_one_a,
    );
    let const_u8_item = push_constant(&mut syntax, "BYTE_PLUS_ONE", add_u8);

    let size_main_call = layout_query(&mut syntax, "size_of", "Main", Default::default());
    let literal_one_b = integer(&mut syntax, 1);
    let add_main = exact_binary(
        &mut syntax,
        size_main_call,
        BinaryOperator::Add,
        literal_one_b,
    );
    let const_main_item = push_constant(&mut syntax, "MAIN_PLUS_ONE", add_main);

    let mut fixture = PreparationFixture::from_syntax(syntax, 4);
    let symbol_u8 = SymbolId::from_zero_based(1);
    let symbol_main = SymbolId::from_zero_based(2);
    for query_expression in [size_u8_call, size_main_call] {
        fixture.resolved.record_call_route(
            &fixture.dense_index,
            query_expression,
            CallRoute {
                kind: CallRouteKind::DataLayout(DataLayoutQueryKind::Size),
                operation: 0,
            },
        );
    }
    fixture.bind_items(&[(const_u8_item, symbol_u8), (const_main_item, symbol_main)]);
    fixture.typed.record_applied_call_argument(
        fixture.expression_slot(size_u8_call),
        0,
        TypeId::U8,
    );

    let prepared = fixture.prepare();
    assert_prepared_ok(&prepared, "const layout queries should prepare cleanly");
    let u8_const_id = prepared.symbol_const_id(symbol_u8.raw()).unwrap();
    assert_eq!(
        prepared.const_value(u8_const_id),
        Some(PreparedConstValue::Uint(2))
    );
    assert!(prepared.symbol_const_id(symbol_main.raw()).is_some());

    // Negative twin: ordinary runtime call in const initializer must still fail closed.
    let mut bad_syntax = SyntaxTrees::new(SourceId(1));
    let bad_call = insert_call(
        &mut bad_syntax,
        bare_call(Identifier::generated("runtime_fn")),
    );
    let bad_const = push_constant(&mut bad_syntax, "BAD", bad_call);
    let mut bad_fixture = PreparationFixture::from_syntax(bad_syntax, 2);
    bad_fixture.bind_item(bad_const, SymbolId::from_zero_based(1));
    assert_refuses_kind(
        &bad_fixture.prepare(),
        PrepareRefusalKind::NonConstExpression,
        "runtime call in const initializer must fail closed with NonConstExpression",
    );
}

#[test]
fn validates_conformance_implementation_binder_bounds() {
    let build_and_prepare = |supplied_reader_alias: &str| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        let reading_trait = push_plain_trait(
            &mut syntax,
            "Reading",
            Default::default(),
            Default::default(),
        );
        let loose_trait =
            push_plain_trait(&mut syntax, "Loose", Default::default(), Default::default());
        let seven_conformance = syntax.push_root_item(Item::Conformance(ConformanceItem {
            trait_name: Identifier::generated("Reading"),
            alias: Some(Identifier::generated("Seven")),
            ..Default::default()
        }));
        let other_conformance = syntax.push_root_item(Item::Conformance(ConformanceItem {
            trait_name: Identifier::generated("Loose"),
            alias: Some(Identifier::generated("Other")),
            ..Default::default()
        }));

        let carrier_parameters = push_type_parameters(
            &mut syntax,
            [
                type_parameter("Mark"),
                TypeParameter {
                    name: argument_identifier("Reader"),
                    kind: TypeParameterKind::Implementation,
                    bounds: Default::default(),
                },
                type_parameter("Tag"),
            ],
        );
        let carrier_trait = push_plain_trait(
            &mut syntax,
            "Carrier",
            carrier_parameters,
            Default::default(),
        );

        let mark_argument = named_type(&mut syntax, "u64");
        let reader_argument = named_type(&mut syntax, supplied_reader_alias);
        let tag_argument = named_type(&mut syntax, "i32");
        let trait_arguments = syntax.type_references.insert_type_reference_handles([
            mark_argument,
            reader_argument,
            tag_argument,
        ]);
        let chosen_conformance = syntax.push_root_item(Item::Conformance(ConformanceItem {
            trait_name: Identifier::generated("Carrier"),
            trait_arguments,
            alias: Some(Identifier::generated("Chosen")),
            ..Default::default()
        }));

        let mut fixture = PreparationFixture::from_syntax(syntax, 8);
        let [reading, loose, seven, other, carrier, chosen, reader] =
            [1, 2, 3, 4, 5, 6, 7].map(SymbolId::from_zero_based);
        fixture.bind_items(&[
            (reading_trait, reading),
            (loose_trait, loose),
            (seven_conformance, seven),
            (other_conformance, other),
            (carrier_trait, carrier),
            (chosen_conformance, chosen),
        ]);
        fixture.resolved.conformance_traits.extend([
            (seven, reading),
            (other, loose),
            (chosen, carrier),
        ]);
        fixture
            .resolved
            .parameter_symbols
            .push((argument_identifier("Reader").source_span(), reader));
        fixture.resolved.parameter_bounds.push((reader, reading));
        fixture.bind_type_symbol(
            reader_argument,
            match supplied_reader_alias {
                "Seven" => seven,
                "Other" => other,
                _ => unreachable!(),
            },
        );
        fixture.prepare()
    };

    assert_prepared_ok(
        &build_and_prepare("Seven"),
        "conformance passing `Seven satisfies Reading` must prepare cleanly",
    );
    assert_refuses_kind(
        &build_and_prepare("Other"),
        PrepareRefusalKind::ConformanceMismatch,
        "conformance passing `Other satisfies Loose` for `Reading` must fail closed with ConformanceMismatch",
    );
}

#[test]
fn validates_nominal_machine_parameter_satisfies_contract() {
    let build_and_prepare = |supplied_callback: &str| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        let signature = syntax.items.insert_state_signature(&StateSignature {
            name: Identifier::generated("step"),
            ..Default::default()
        });
        let signature_slot = syntax.items.append_state_signature_handle(signature);
        let contract_item = push_plain_trait(
            &mut syntax,
            "StepContract",
            Default::default(),
            HandleSpan::from_parts(signature_slot, 1),
        );
        let bump_satisfies_handle = syntax.items.append_satisfies_clause(SatisfiesClause {
            trait_name: Identifier::generated("StepContract"),
            requirement: Some(Identifier::generated("step")),
            ..Default::default()
        });
        let bump_satisfies = HandleSpan::from_parts(bump_satisfies_handle, 1);
        let bump_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("bump"),
            satisfies: bump_satisfies,
            ..Default::default()
        }));
        let noise_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("noise"),
            ..Default::default()
        }));

        let requirement_path = syntax.items.insert_identifier_path_members([
            Identifier::generated("StepContract"),
            Identifier::generated("step"),
        ]);
        let walk_parameters = push_type_parameters(
            &mut syntax,
            [TypeParameter {
                name: argument_identifier("Step"),
                kind: TypeParameterKind::Machine {
                    contract: Some(MachineParameterContract::Nominal {
                        requirement: requirement_path,
                        trait_arguments: Default::default(),
                    }),
                },
                bounds: Default::default(),
            }],
        );
        let walk_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("walk"),
            type_parameters: walk_parameters,
            ..Default::default()
        }));

        let call_expression =
            static_call(&mut syntax, "walk", [static_argument(supplied_callback)]);
        let main_item = push_expression_machine(
            &mut syntax,
            "main",
            HandleSpan::empty(),
            "main",
            call_expression,
        );

        let mut fixture = PreparationFixture::from_syntax(syntax, 8);
        let [
            symbol_bump,
            symbol_noise,
            symbol_walk,
            symbol_main,
            contract,
            member,
            parameter,
        ] = [1, 2, 3, 4, 5, 6, 7].map(SymbolId::from_zero_based);
        fixture.bind_items(&[
            (contract_item, contract),
            (bump_item, symbol_bump),
            (noise_item, symbol_noise),
            (walk_item, symbol_walk),
            (main_item, symbol_main),
        ]);
        fixture.resolved.trait_members.push((member, contract, 0));
        fixture
            .resolved
            .parameter_symbols
            .push((argument_identifier("Step").source_span(), parameter));
        fixture.resolved.nominal_contracts.push((parameter, member));
        let satisfies_span = fixture.syntax.items.satisfies_clauses(bump_satisfies)[0]
            .trait_name
            .source_span();
        fixture
            .resolved
            .satisfied_traits
            .push((satisfies_span, contract));
        fixture.bind_expression_symbol(call_expression, symbol_walk);
        let callback = match supplied_callback {
            "bump" => symbol_bump,
            "noise" => symbol_noise,
            _ => unreachable!(),
        };
        fixture.bind_static_descriptor(supplied_callback, StaticDescriptor::Machine(callback));
        fixture.prepare()
    };

    assert_prepared_ok(
        &build_and_prepare("bump"),
        "nominal callback `bump` with `satisfies StepContract::step` must prepare cleanly",
    );
    assert_refuses_kind(
        &build_and_prepare("noise"),
        PrepareRefusalKind::BinderContract,
        "nominal callback `noise` without `satisfies StepContract::step` must fail closed with BinderContract",
    );
}

#[test]
fn infers_trailing_borrowed_context_type_argument_and_refuses_arity_overflow() {
    let build_and_prepare = |extra_static_arg: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let subject_item = push_plain_data(&mut syntax, "Subject", Default::default());
        let counts_item = push_plain_data(&mut syntax, "Counts", Default::default());
        let inspect_item = push_inspect_record_fields_machine(&mut syntax);

        let argument_expression = name_reference(&mut syntax);
        let arguments = syntax
            .expressions
            .insert_expression_handles([argument_expression]);
        let mut static_arguments = vec![static_argument("Subject"), static_argument("describe")];
        if extra_static_arg {
            static_arguments.push(static_argument("Counts"));
            static_arguments.push(static_argument("Counts"));
        }
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                machine_arguments: static_arguments.into(),
                arguments,
                ..bare_call(Identifier::generated("inspect_record_fields"))
            },
        );
        let main_item = push_expression_machine(
            &mut syntax,
            "main",
            HandleSpan::empty(),
            "main",
            call_expression,
        );
        let describe_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("describe"),
            ..Default::default()
        }));

        let mut fixture = PreparationFixture::from_syntax(syntax, 8);
        let [
            symbol_subject,
            symbol_counts,
            symbol_inspect,
            symbol_main,
            symbol_describe,
        ] = [1, 2, 3, 4, 5].map(SymbolId::from_zero_based);
        fixture.bind_items(&[
            (subject_item, symbol_subject),
            (counts_item, symbol_counts),
            (inspect_item, symbol_inspect),
            (main_item, symbol_main),
            (describe_item, symbol_describe),
        ]);
        fixture.bind_static_descriptor("Subject", StaticDescriptor::Data(symbol_subject));
        fixture.bind_static_descriptor("Counts", StaticDescriptor::Data(symbol_counts));
        fixture.bind_static_descriptor("describe", StaticDescriptor::Machine(symbol_describe));
        fixture.resolved.intrinsics.push((
            symbol_inspect,
            symbol_resolved_trees::side_table::IntrinsicDeclaration::InspectRecordFields,
        ));
        fixture.bind_expression_symbol(call_expression, symbol_inspect);

        let subject_type =
            fixture
                .typed
                .type_pool
                .intern(TypeKind::Data, symbol_subject.raw(), 0, 0);
        let counts_type = fixture
            .typed
            .type_pool
            .intern(TypeKind::Data, symbol_counts.raw(), 0, 0);
        let ref_counts_type =
            fixture
                .typed
                .type_pool
                .intern(TypeKind::Reference, counts_type.raw(), 1, 0);
        fixture.bind_item_type(subject_item, subject_type);
        fixture.bind_item_type(counts_item, counts_type);
        fixture.bind_expression_type(argument_expression, ref_counts_type);

        (
            fixture.prepare(),
            symbol_inspect,
            subject_type,
            counts_type,
            ref_counts_type,
        )
    };

    let (positive, symbol_inspect, subject_type, counts_type, ref_counts_type) =
        build_and_prepare(false);
    assert_prepared_ok(
        &positive,
        "trailing `Context` inference from `@mutable Counts` must prepare cleanly",
    );
    let inspect_spec = find_first_specialization(
        &positive,
        symbol_inspect,
        "specialized inspect_record_fields",
    );
    let spec_arguments = positive.specialization_type_args(inspect_spec);
    assert_eq!(spec_arguments.len(), 3);
    assert_eq!(spec_arguments[0], subject_type.raw());
    assert_eq!(
        spec_arguments[2],
        counts_type.raw(),
        "inferred `Context` must peel `@mutable` to `Counts` (not `@mutable Counts` = {})",
        ref_counts_type.raw()
    );

    let (negative, _, _, _, _) = build_and_prepare(true);
    assert_refuses_kind(
        &negative,
        PrepareRefusalKind::StaticArityMismatch,
        "excess explicit static arguments must fail closed with StaticArityMismatch",
    );
}

#[test]
fn reflection_visitor_requires_clause_admits_matching_fields_and_refuses_excluded_field() {
    let build_and_prepare = |allow_bool_field: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        let u64_ref = named_type(&mut syntax, "u64");
        let bool_ref = named_type(&mut syntax, "bool");
        let first_field = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: Identifier::generated("first"),
                type_reference: u64_ref,
                ..Default::default()
            }));
        let _second_field = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: Identifier::generated("second"),
                type_reference: bool_ref,
                ..Default::default()
            }));
        let subject_item = push_plain_data(
            &mut syntax,
            "Subject",
            HandleSpan::from_parts(first_field, 2),
        );

        let kind_parameters = push_type_parameters(&mut syntax, [type_parameter("Kind")]);
        let kind_expr_a = named_expression(&mut syntax, "Kind");
        let u64_expr = named_expression(&mut syntax, "u64");
        let equal_u64 = exact_binary(&mut syntax, kind_expr_a, BinaryOperator::Equal, u64_expr);
        let requires_expression = if allow_bool_field {
            let kind_expr_b = named_expression(&mut syntax, "Kind");
            let bool_expr = named_expression(&mut syntax, "bool");
            let equal_bool =
                exact_binary(&mut syntax, kind_expr_b, BinaryOperator::Equal, bool_expr);
            exact_binary(&mut syntax, equal_u64, BinaryOperator::Or, equal_bool)
        } else {
            equal_u64
        };
        let fact_handle = syntax
            .items
            .append_proof_fact(ProofFact::Expression(requires_expression));
        let contract_handle = syntax.items.append_capability_contract(CapabilityContract {
            kind: CapabilityContractKind::Requires,
            facts: HandleSpan::from_parts(fact_handle, 1),
            ..Default::default()
        });
        let describe_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("describe"),
            type_parameters: kind_parameters,
            contracts: HandleSpan::from_parts(contract_handle, 1),
            ..Default::default()
        }));

        let inspect_item = push_inspect_record_fields_machine(&mut syntax);
        let argument_expression = name_reference(&mut syntax);
        let arguments = syntax
            .expressions
            .insert_expression_handles([argument_expression]);
        let call_expression = insert_call(
            &mut syntax,
            TableCallExpression {
                machine_arguments: Arc::from([
                    static_argument("Subject"),
                    static_argument("describe"),
                ]),
                arguments,
                ..bare_call(Identifier::generated("inspect_record_fields"))
            },
        );
        let main_item = push_expression_machine(
            &mut syntax,
            "main",
            HandleSpan::empty(),
            "main",
            call_expression,
        );

        let mut fixture = PreparationFixture::from_syntax(syntax, 8);
        let [symbol_subject, symbol_describe, symbol_inspect, symbol_main] =
            [1, 2, 3, 4].map(SymbolId::from_zero_based);
        fixture.bind_items(&[
            (subject_item, symbol_subject),
            (describe_item, symbol_describe),
            (inspect_item, symbol_inspect),
            (main_item, symbol_main),
        ]);
        fixture.bind_static_descriptor("Subject", StaticDescriptor::Data(symbol_subject));
        fixture.bind_static_descriptor("describe", StaticDescriptor::Machine(symbol_describe));
        fixture.resolved.intrinsics.push((
            symbol_inspect,
            symbol_resolved_trees::side_table::IntrinsicDeclaration::InspectRecordFields,
        ));
        fixture.bind_expression_symbol(call_expression, symbol_inspect);

        let subject_type =
            fixture
                .typed
                .type_pool
                .intern(TypeKind::Data, symbol_subject.raw(), 0, 0);
        let ref_u64 = fixture
            .typed
            .type_pool
            .intern(TypeKind::Reference, TypeId::U64.raw(), 1, 0);
        fixture.bind_item_type(subject_item, subject_type);
        fixture.bind_expression_type(argument_expression, ref_u64);
        fixture.prepare()
    };

    assert_prepared_ok(
        &build_and_prepare(true),
        "visitor covering all subject field types must prepare cleanly",
    );
    assert_refuses_kind(
        &build_and_prepare(false),
        PrepareRefusalKind::BinderContract,
        "visitor excluding Subject.second: bool8 must fail closed with BinderContract",
    );
}

#[test]
fn encodes_composite_array_and_record_const_spec_args_and_refuses_conformance_mismatch() {
    use prepared_source::side_table::decode_spec_const_value;

    let run_case = |supplied_offset: i64| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        let u64_ref = named_type(&mut syntax, "u64");
        let array_ref = syntax.type_references.insert_fixed_array(u64_ref, 2usize);
        let trait_parameters =
            push_type_parameters(&mut syntax, [const_type_parameter("Required", array_ref)]);
        let trait_item =
            push_plain_trait(&mut syntax, "Reading", trait_parameters, Default::default());

        let conformance_parameters =
            push_type_parameters(&mut syntax, [const_type_parameter("Setting", array_ref)]);
        let setting_ref = named_type(&mut syntax, "Setting");
        let conformance_trait_args = syntax
            .type_references
            .insert_type_reference_handles([setting_ref]);
        let conformance_item = syntax.push_root_item(Item::Conformance(ConformanceItem {
            alias: Some(Identifier::generated("Selected")),
            trait_name: Identifier::generated("Reading"),
            trait_arguments: conformance_trait_args,
            type_parameters: conformance_parameters,
            ..Default::default()
        }));

        let required_named = named_type(&mut syntax, "Required");
        let required_args = syntax
            .type_references
            .insert_type_reference_handles([required_named]);
        let reading_required = syntax.type_references.insert(TypeReferenceNode::Generic {
            base_name: Identifier::generated("Reading"),
            lifetime_arguments: Vec::new(),
            arguments: required_args,
        });
        let selected_parameters = push_type_parameters(
            &mut syntax,
            [
                const_type_parameter("Required", array_ref),
                TypeParameter {
                    name: argument_identifier("Implementation"),
                    kind: TypeParameterKind::Const {
                        type_reference: reading_required,
                    },
                    bounds: Default::default(),
                },
            ],
        );
        let selected_states = empty_state_span(&mut syntax, "selected");
        let selected_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("selected"),
            type_parameters: selected_parameters,
            states: selected_states,
            ..Default::default()
        }));

        let literal_3a = integer(&mut syntax, 3);
        let literal_7a = integer(&mut syntax, 7);
        let required_array_expression = array_literal(&mut syntax, &[literal_3a, literal_7a]);
        let required_array_type_ref =
            syntax
                .type_references
                .insert(TypeReferenceNode::ConstExpression(
                    required_array_expression,
                ));

        let literal_3b = integer(&mut syntax, 3);
        let literal_3c = integer(&mut syntax, 3);
        let literal_offset = integer(&mut syntax, supplied_offset);
        let offset_sum = exact_binary(&mut syntax, literal_3c, BinaryOperator::Add, literal_offset);
        let supplied_array_expression = array_literal(&mut syntax, &[literal_3b, offset_sum]);
        let supplied_array_type_ref =
            syntax
                .type_references
                .insert(TypeReferenceNode::ConstExpression(
                    supplied_array_expression,
                ));

        let call_expression = static_call(
            &mut syntax,
            "selected",
            [
                static_type_argument(required_array_type_ref),
                StaticMachineArgument {
                    path: Arc::from([argument_identifier("Selected")]),
                    application: Some(Arc::new(StaticSymbolApplication {
                        member: Default::default(),
                        lifetime_arguments: Arc::from([]),
                        arguments: Arc::from([static_type_argument(supplied_array_type_ref)]),
                    })),
                    ..Default::default()
                },
            ],
        );
        let main_item = push_expression_machine(
            &mut syntax,
            "main",
            HandleSpan::empty(),
            "main",
            call_expression,
        );

        let mut fixture = PreparationFixture::from_syntax(syntax, 8);
        let [
            symbol_trait,
            symbol_conformance,
            symbol_selected,
            symbol_main,
            symbol_impl_param,
        ] = [1, 2, 3, 4, 5].map(SymbolId::from_zero_based);
        fixture.bind_items(&[
            (trait_item, symbol_trait),
            (conformance_item, symbol_conformance),
            (selected_item, symbol_selected),
            (main_item, symbol_main),
        ]);
        fixture.bind_expression_symbol(call_expression, symbol_selected);
        fixture.bind_static_descriptor(
            "Selected",
            StaticDescriptor::Conformance {
                symbol: symbol_conformance,
                implemented_trait: Some(symbol_trait),
            },
        );
        fixture
            .resolved
            .conformance_traits
            .push((symbol_conformance, symbol_trait));
        fixture.bind_type_symbol(reading_required, symbol_trait);
        fixture.resolved.parameter_symbols.push((
            argument_identifier("Implementation").source_span(),
            symbol_impl_param,
        ));

        let descriptor = fixture
            .typed
            .type_pool
            .intern_data(symbol_conformance.raw());
        assert!(
            fixture
                .typed
                .bind_symbol_type(symbol_conformance.zero_based_index() as u32, descriptor)
        );
        (fixture.prepare(), symbol_selected)
    };

    let (positive, symbol_selected) = run_case(4);
    assert_prepared_ok(
        &positive,
        "matching composite array const arg [3, 7] must prepare cleanly",
    );
    let selected_spec =
        find_first_specialization(&positive, symbol_selected, "specialized selected");
    let spec_arguments = positive.specialization_type_args(selected_spec);
    let const_id = decode_spec_const_value(spec_arguments[0]).expect("encoded ConstValueId");
    assert_eq!(
        positive.const_array_element(const_id, 0),
        Some(PreparedConstValue::Uint(3))
    );
    assert_eq!(
        positive.const_array_element(const_id, 1),
        Some(PreparedConstValue::Uint(7))
    );

    let (negative, _) = run_case(3);
    assert_refuses_kind(
        &negative,
        PrepareRefusalKind::ConformanceMismatch,
        "mismatched applied conformance const arg [3, 6] != [3, 7] must fail closed with ConformanceMismatch",
    );
}

#[test]
fn nested_machines_inside_generic_parent_inherit_enclosing_specialization_args() {
    let build_program = |pass_wrong_arity: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(0));

        let up_states = empty_state_span(&mut syntax, "up");
        let up_item = syntax.items.append_item(Item::Machine(Machine {
            name: Identifier::generated("up"),
            states: up_states,
            ..Default::default()
        }));

        let call_up = insert_call(&mut syntax, bare_call(Identifier::generated("up")));
        let place_states = expression_body(&mut syntax, "place", call_up);
        let place_item = syntax.items.append_item(Item::Machine(Machine {
            name: Identifier::generated("place"),
            states: place_states,
            ..Default::default()
        }));

        let call_place = insert_call(&mut syntax, bare_call(Identifier::generated("place")));
        let push_states = expression_body(&mut syntax, "push_heap", call_place);
        let type_parameters = push_type_parameters(&mut syntax, [type_parameter("T")]);
        let push_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("push_heap"),
            type_parameters,
            states: push_states,
            nested_machines: HandleSpan::from_parts(up_item, 2),
            ..Default::default()
        }));

        let u64_arg = StaticMachineArgument {
            path: Arc::from([Identifier::generated("u64")]),
            ..Default::default()
        };
        let static_arguments = if pass_wrong_arity {
            Arc::from([u64_arg.clone(), u64_arg])
        } else {
            Arc::from([u64_arg])
        };
        let call_push = static_call(&mut syntax, "push_heap", static_arguments);
        let main_item =
            push_expression_machine(&mut syntax, "main", HandleSpan::empty(), "main", call_push);

        let mut fixture = PreparationFixture::from_syntax(syntax, 8);
        let [symbol_up, symbol_place, symbol_push, symbol_main] =
            [1, 2, 3, 4].map(SymbolId::from_zero_based);
        fixture.bind_items(&[
            (up_item, symbol_up),
            (place_item, symbol_place),
            (push_item, symbol_push),
            (main_item, symbol_main),
        ]);
        fixture.bind_expression_symbol(call_up, symbol_up);
        fixture.bind_expression_symbol(call_place, symbol_place);
        fixture.bind_expression_symbol(call_push, symbol_push);
        fixture.typed.set_builtin_operands(vec![(
            Identifier::generated("u64").source_span(),
            TypeId::U64,
        )]);
        (fixture.prepare(), symbol_place, symbol_up)
    };

    let (prepared, symbol_place, symbol_up) = build_program(false);
    assert_prepared_ok(
        &prepared,
        "nested machines inside generic parent must specialize cleanly",
    );
    assert!(
        prepared
            .find_monomorphic_specialization(symbol_place.raw())
            .is_none(),
        "nested machine inside generic parent must not be seeded as monomorphic"
    );
    let place_spec = find_first_specialization(
        &prepared,
        symbol_place,
        "nested `place` must receive a specialization inheriting `[u64]`",
    );
    assert_eq!(
        prepared.specialization_type_args(place_spec),
        &[TypeId::U64.raw()]
    );
    let up_spec = find_first_specialization(
        &prepared,
        symbol_up,
        "transitively called nested `up` must also inherit `[u64]`",
    );
    assert_eq!(
        prepared.specialization_type_args(up_spec),
        &[TypeId::U64.raw()]
    );

    // Negative twin: wrong static arity on the generic parent fails closed.
    let (bad_prepared, _, _) = build_program(true);
    assert_refuses_kind(
        &bad_prepared,
        PrepareRefusalKind::StaticArityMismatch,
        "mismatched static arity on generic parent must fail closed with StaticArityMismatch",
    );
}

#[test]
fn pure_machine_const_init_defers_while_effectful_machine_refuses_fail_closed() {
    let run_case = |has_reaches: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let reach_ref = named_type(&mut syntax, "Io");
        let reach_span = if has_reaches {
            syntax
                .type_references
                .insert_type_reference_handles([reach_ref])
        } else {
            HandleSpan::empty()
        };
        let states = empty_state_span(&mut syntax, "make_entry");
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("make_entry"),
            service_reaches: reach_span,
            states,
            ..Default::default()
        }));
        let call_expression =
            insert_call(&mut syntax, bare_call(Identifier::generated("make_entry")));
        let const_item = push_constant(&mut syntax, "ENTRY", call_expression);

        let mut fixture = PreparationFixture::from_syntax(syntax, 4);
        let symbol_machine = SymbolId::from_zero_based(1);
        let symbol_const = SymbolId::from_zero_based(2);
        fixture.bind_items(&[(machine_item, symbol_machine), (const_item, symbol_const)]);
        fixture.bind_expression_symbol(call_expression, symbol_machine);
        fixture.prepare()
    };

    let pure_prepared = run_case(false);
    assert!(
        !pure_prepared
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == PrepareRefusalKind::NonConstExpression),
        "pure reaches-none machine call in const initializer must defer cleanly: {:?}",
        pure_prepared.refusals()
    );
    assert_refuses_kind(
        &run_case(true),
        PrepareRefusalKind::NonConstExpression,
        "effectful machine call in const initializer must fail closed with NonConstExpression",
    );
}

#[test]
fn const_literal_static_arg_encodes_via_spec_const_value_without_type_id_collision() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_ref = named_type(&mut syntax, "u64");
    let count_parameters =
        push_type_parameters(&mut syntax, [const_type_parameter("Count", u64_ref)]);
    let kernel_states = empty_state_span(&mut syntax, "kernel");
    let kernel_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("kernel"),
        type_parameters: count_parameters,
        states: kernel_states,
        ..Default::default()
    }));

    // Call `kernel::<5>()` where raw `5` would collide with `TypeId::U8` if not encoded.
    let call_expression = static_call(
        &mut syntax,
        "kernel",
        [StaticMachineArgument {
            const_literal: Some(IntegerLiteral::from_value(5)),
            ..Default::default()
        }],
    );
    let main_item = push_expression_machine(
        &mut syntax,
        "main",
        HandleSpan::empty(),
        "main",
        call_expression,
    );

    let mut fixture = PreparationFixture::from_syntax(syntax, 4);
    let symbol_kernel = SymbolId::from_zero_based(1);
    let symbol_main = SymbolId::from_zero_based(2);
    fixture.bind_items(&[(kernel_item, symbol_kernel), (main_item, symbol_main)]);
    fixture.bind_expression_symbol(call_expression, symbol_kernel);

    let prepared = fixture.prepare();
    assert_prepared_ok(
        &prepared,
        "const literal static arg `5` must prepare cleanly",
    );
    let kernel_spec = find_first_specialization(&prepared, symbol_kernel, "specialized kernel");
    let spec_arguments = prepared.specialization_type_args(kernel_spec);
    let const_id = prepared_source::side_table::decode_spec_const_value(spec_arguments[0])
        .expect("const literal `5` must encode via encode_spec_const_value, not raw TypeId");
    assert_eq!(
        prepared.const_value(const_id),
        Some(PreparedConstValue::Uint(5))
    );
}

#[test]
fn specialization_depth_is_independent_of_root_and_sibling_count() {
    use super::{MAX_SPECIALIZATION_DEPTH, SpecializationWorklist};

    let width = MAX_SPECIALIZATION_DEPTH + 1;
    let mut work = SpecializationWorklist::with_capacity(width);
    for slot in 0..width {
        work.push(SpecId::from_zero_based(slot));
    }
    assert_eq!(
        work.pop().unwrap().unwrap(),
        SpecId::from_zero_based(width - 1)
    );
    for slot in width..2 * width {
        work.push(SpecId::from_zero_based(slot));
    }
    for slot in (width..2 * width).rev().chain((0..width - 1).rev()) {
        assert_eq!(work.pop().unwrap().unwrap(), SpecId::from_zero_based(slot));
    }
    assert!(work.pop().is_none());
}

#[test]
fn specialization_depth_refuses_the_first_excessive_descendant() {
    use super::{MAX_SPECIALIZATION_DEPTH, SpecializationWorklist};

    let mut work = SpecializationWorklist::with_capacity(1);
    for slot in 0..MAX_SPECIALIZATION_DEPTH {
        let id = SpecId::from_zero_based(slot);
        work.push(id);
        assert_eq!(work.pop().unwrap().unwrap(), id);
    }
    let excess = SpecId::from_zero_based(MAX_SPECIALIZATION_DEPTH);
    work.push(excess);
    let refusal = work.pop().unwrap().unwrap_err();
    assert_eq!(refusal.kind, PrepareRefusalKind::SpecializationDepthLimit);
    assert_eq!(refusal.specialization, Some(excess));
}

#[test]
fn inferred_fixed_array_const_extent_encodes_as_spec_const_value() {
    use super::unify_type_param_from_reference;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let element_ref = named_type(&mut syntax, "u8");
    let array_ref = syntax
        .type_references
        .insert(TypeReferenceNode::FixedArray {
            element_type: element_ref,
            length: FixedArrayLength::ConstParameter(Identifier::generated("N")),
        });
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let actual_array = typed
        .type_pool
        .intern_array(TypeId::U8, FixedArrayExtent::Literal(2))
        .expect("intern [u8; 2]");
    let mut prepared = PreparedSideTable::new();

    let encoded = unify_type_param_from_reference(
        &syntax,
        &typed,
        &mut super::CallTable::Commit(
            &mut prepared,
            &mut super::SpecializationWorklist::with_capacity(0),
        ),
        "N",
        array_ref,
        actual_array.raw(),
        0,
    )
    .expect("fixed-array const parameter must infer from literal extent");
    let const_id = prepared_source::side_table::decode_spec_const_value(encoded)
        .expect("inferred fixed-array extent `2` must encode via encode_spec_const_value");
    assert_eq!(
        prepared.const_value(const_id),
        Some(PreparedConstValue::Uint(2))
    );
}

#[test]
fn exact_unsigned_overflow_preserves_the_mathematical_result_and_carrier() {
    for (operator, left, right, expected) in [
        (BinaryOperator::Add, u64::MAX, 1, "18446744073709551616"),
        (BinaryOperator::Subtract, 0, 1, "-1"),
        (
            BinaryOperator::Multiply,
            u64::MAX,
            2,
            "36893488147419103230",
        ),
    ] {
        let mut prepared = PreparedSideTable::new();
        let result = super::evaluate_binary_const(
            super::BinaryConstOperation {
                operator,
                policy: ArithmeticDomain::Exact,
                negation: false,
                bit_width: Some(64),
                untyped_division: false,
            },
            PreparedConstValue::Uint(left),
            PreparedConstValue::Uint(right),
            super::ConstDiagnosticSite {
                span_start: 4,
                span_end: 9,
                owner_symbol_id: 1,
                require_const: true,
            },
            &mut prepared,
        );
        assert!(result.is_none());
        assert_eq!(
            prepared.refusals()[0].kind,
            PrepareRefusalKind::ConstOverflow
        );
        let detail = prepared.refusal_detail(0).expect("overflow bounds");
        assert!(
            detail.contains(&format!(
                "bounds [{expected}, {expected}] lie outside [0, {}]",
                u64::MAX
            )),
            "{detail}"
        );
    }
}

#[test]
fn build_spec_const_env_ignores_untagged_type_ids() {
    let syntax = SyntaxTrees::default();
    let parameter = TypeParameter {
        name: argument_identifier("Base"),
        kind: TypeParameterKind::Const {
            type_reference: Default::default(),
        },
        bounds: Default::default(),
    };
    let mut fixture = PreparationFixture::from_syntax(syntax, 0);
    let parameter_symbol = SymbolId::from_zero_based(7);
    fixture
        .resolved
        .parameter_symbols
        .push((parameter.name.source_span(), parameter_symbol));
    let generic_param_type = fixture
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, 0, 0, 0);
    let mut prepared = PreparedSideTable::new();
    let mut env = Vec::new();
    let parameters = [parameter];
    for (raw_type, message) in [
        (
            TypeId::U64.raw(),
            "untagged TypeId::U64 must not bind as a const integer",
        ),
        (
            generic_param_type.raw(),
            "untagged GenericParam TypeId must not bind as a const integer",
        ),
    ] {
        super::static_arguments::build_spec_const_env(
            &mut env,
            &fixture.resolved,
            &fixture.typed,
            &mut prepared,
            &[],
            &parameters,
            &[raw_type],
        );
        assert!(env.is_empty(), "{message}");
    }
}

#[test]
fn applied_generic_conformance_static_call_uses_receiver_type_arguments() {
    let mut syntax = SyntaxTrees::new(SourceId(6));

    let body_literal = integer(&mut syntax, 1);
    let plan_states = expression_body(&mut syntax, "entry", body_literal);
    let plan_member = syntax
        .items
        .append_conformance_member(ConformanceMember::Machine(Machine {
            name: Identifier::generated("plan"),
            states: plan_states,
            ..Default::default()
        }));
    let conformance_parameters = push_type_parameters(&mut syntax, [type_parameter("T")]);
    let conformance_item = syntax.push_root_item(Item::Conformance(ConformanceItem {
        is_public: true,
        alias: Some(Identifier::generated("Policy")),
        type_parameters: conformance_parameters,
        trait_name: Identifier::generated("Layout"),
        members: HandleSpan::from_parts(plan_member, 1),
        ..Default::default()
    }));

    let u32_argument_ref = named_type(&mut syntax, "u32");
    let receiver_arguments = syntax
        .type_references
        .insert_type_reference_handles([u32_argument_ref]);
    let receiver_type_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: Identifier::generated("Policy"),
        lifetime_arguments: Vec::new(),
        arguments: receiver_arguments,
    });
    let receiver_expression = syntax
        .expressions
        .insert(ExpressionNode::TypeExpression(receiver_type_ref));
    let argument_expression = integer(&mut syntax, 9);
    let call_arguments = syntax
        .expressions
        .insert_expression_handles([argument_expression]);
    let call_expression = insert_call(
        &mut syntax,
        TableCallExpression {
            receiver: receiver_expression,
            target_is_static: true,
            arguments: call_arguments,
            ..bare_call(Identifier::generated("plan"))
        },
    );
    let wrapper_item = push_expression_machine(
        &mut syntax,
        "wrapper",
        HandleSpan::empty(),
        "entry",
        call_expression,
    );

    let mut fixture = PreparationFixture::from_syntax(syntax, 20);
    let policy_symbol = SymbolId::from_zero_based(10);
    let wrapper_symbol = SymbolId::from_zero_based(12);
    let expected_plan_symbol = super::synthesized_conformance_method_symbol(policy_symbol.raw(), 0);
    fixture.bind_items(&[
        (conformance_item, policy_symbol),
        (wrapper_item, wrapper_symbol),
    ]);
    fixture.bind_expression_symbol(receiver_expression, policy_symbol);
    // Leave `call_expression` unresolved on the call node to verify fallback to `receiver_expression`.
    fixture.bind_type_ref(u32_argument_ref, TypeId::U32);
    fixture.bind_expression_type(argument_expression, TypeId::U64);

    let prepared = fixture.prepare();
    assert_prepared_ok(&prepared, "unexpected refusals");
    let wrapper_spec = prepared
        .find_monomorphic_specialization(wrapper_symbol.raw())
        .expect("wrapper monomorphic specialization");
    let spec_id = expect_closed_machine_spec(
        &prepared,
        &fixture.dense_index,
        wrapper_spec,
        call_expression,
        "expected closed Machine target",
    );
    let callee_spec = prepared
        .specialization(spec_id)
        .expect("plan specialization");
    assert_eq!(callee_spec.declaration_symbol_id, expected_plan_symbol);
    assert_eq!(
        prepared.specialization_type_args(spec_id),
        &[TypeId::U32.raw()],
        "conformance static call must use receiver type arg `u32`, not value arg `u64`"
    );
}

#[test]
fn body_columns_keep_holes_and_fold_across_tiles() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let left = integer(&mut syntax, 5);
    let hole = boolean(&mut syntax, false);
    let right = integer(&mut syntax, 7);
    let sum = exact_binary(&mut syntax, left, BinaryOperator::Add, right);
    let mut body_expressions = Vec::with_capacity(super::specialization::TILE_ROWS);
    body_expressions.push(sum);
    // Put a tile boundary between the parent and its operands.
    for _ in 1..super::specialization::TILE_ROWS {
        body_expressions.push(boolean(&mut syntax, true));
    }
    let states = expressions_body(&mut syntax, "", &body_expressions);
    let root = syntax.push_root_item(Item::Machine(Machine {
        states,
        ..Default::default()
    }));

    let mut fixture = PreparationFixture::from_syntax(syntax, 5);
    let machine = SymbolId::from_zero_based(3);
    fixture.bind_item(root, machine);
    fixture.bind_expression_symbol(hole, machine);
    let left_slot = fixture.expression_slot(left);
    let hole_slot = fixture.expression_slot(hole);
    fixture.typed.bind_expression_type(hole_slot, TypeId::U64);
    fixture.typed.bind_expression_type(left_slot, TypeId::U32);
    for kind in [
        CoercionKind::UntypedIntMaterialize,
        CoercionKind::DomainCarrier,
    ] {
        fixture.typed.record_coercion(CoercionEntry {
            expression_slot: left_slot,
            kind,
            source_type: TypeId::U32,
            target_type: TypeId::U64,
        });
    }

    let prepared = fixture.prepare();
    assert!(prepared.is_ok());
    let spec = prepared
        .find_monomorphic_specialization(machine.raw())
        .unwrap();
    let local = |slot| prepared.local_expression_index(spec, slot).unwrap();
    assert_eq!(prepared.specialized_type(spec, local(left_slot)), None);
    assert_eq!(prepared.specialized_coercion(spec, local(left_slot)), None);
    assert_eq!(prepared.specialized_type(spec, local(hole_slot)), None);
    assert_eq!(prepared.specialized_symbol(spec, local(hole_slot)), None);
    assert_eq!(prepared.specialized_const_id(spec, local(hole_slot)), None);
    assert_eq!(
        prepared.specialized_const_value(spec, local(fixture.expression_slot(sum))),
        Some(PreparedConstValue::Uint(12))
    );
    assert!(prepared.spec_expr_symbols.is_empty());
    assert!(prepared.spec_expr_coercions.is_empty());
    assert!(prepared.spec_expr_types.is_empty());
}

#[test]
fn skips_const_slice_allocation_for_constant_free_monomorphic_body() {
    let mut syntax = SyntaxTrees::new(SourceId(99));
    let body_expression = name_reference(&mut syntax);
    let states = expression_body(&mut syntax, "", body_expression);
    let root = syntax.push_root_item(Item::Machine(Machine {
        states,
        ..Default::default()
    }));

    let mut fixture = PreparationFixture::from_syntax(syntax, 2);
    let symbol = SymbolId::from_zero_based(1);
    fixture.bind_item(root, symbol);
    fixture.bind_expression_type(body_expression, TypeId::U64);

    let prepared = fixture.prepare();
    assert!(prepared.is_ok());
    let spec = prepared
        .find_monomorphic_specialization(symbol.raw())
        .expect("monomorphic specialization registered");
    assert!(prepared.spec_expr_types.is_empty());
    assert!(prepared.spec_expr_symbols.is_empty());
    assert!(prepared.spec_expr_coercions.is_empty());
    assert!(prepared.spec_expr_consts.is_empty());
    assert!(prepared.specialized_consts_slice(spec).is_empty());
}

#[test]
fn parallel_specialization_determinism_twins() {
    fn package(syntax: &mut SyntaxTrees, source: usize, name: &str) {
        let identifier = Identifier::new(
            name,
            source_text::SourceSpan::new(
                SourceId(source),
                source_text::Span {
                    start: 0,
                    end: name.len(),
                },
            ),
        );
        let path =
            HandleSpan::from_parts(syntax.items.append_identifier_path_member(identifier), 1);
        syntax.push_root_item(Item::Package(syntax_trees::item::PackageDeclaration {
            path,
        }));
    }
    for invalid in [false, true] {
        let mut syntax = SyntaxTrees::new(SourceId(0));
        package(&mut syntax, 0, "shared");
        let parameters = push_type_parameters(&mut syntax, [type_parameter("Value")]);
        let value = integer(&mut syntax, 7);
        let generic = push_expression_machine(&mut syntax, "identity", parameters, "entry", value);
        let parameters = push_type_parameters(&mut syntax, [type_parameter("Value")]);
        let literal = integer(&mut syntax, 9);
        let second =
            push_expression_machine(&mut syntax, "other_identity", parameters, "entry", literal);
        let boundary = syntax.push_root_item(Item::Machine(Machine {
            name: Identifier::generated("clock"),
            bodyless: true,
            boundary: true,
            ..Default::default()
        }));
        let mut callers = Vec::new();
        for page in 2..=3 {
            syntax.begin_page(page);
            package(
                &mut syntax,
                page as usize - 1,
                if page == 2 { "client" } else { "other" },
            );
            for ordinal in 0..48 {
                let argument = syntax.type_references.insert_unit();
                let call = if invalid && ordinal % 5 == 0 {
                    static_call(
                        &mut syntax,
                        "identity",
                        [
                            static_type_argument(argument),
                            static_type_argument(argument),
                        ],
                    )
                } else {
                    static_call(&mut syntax, "identity", [static_type_argument(argument)])
                };
                let name = format!("caller{page}_{ordinal}");
                let start = 32 * ordinal + 16;
                let identifier = Identifier::new(
                    &name,
                    source_text::SourceSpan::new(
                        SourceId(page as usize - 1),
                        source_text::Span {
                            start,
                            end: start + name.len(),
                        },
                    ),
                );
                let clock = insert_call(&mut syntax, bare_call(Identifier::generated("clock")));
                let folded = integer(&mut syntax, ordinal as i64 + 11);
                let states = expressions_body(&mut syntax, "entry", &[call, folded, clock]);
                let item = syntax.push_root_item(Item::Machine(Machine {
                    name: identifier,
                    states,
                    ..Default::default()
                }));
                callers.push((item, call, argument, clock, folded));
            }
        }
        let mut fixture = PreparationFixture::from_syntax(syntax, callers.len() + 3);
        let target = SymbolId::from_zero_based(0);
        fixture.bind_item(generic, target);
        let clock_symbol = SymbolId::from_zero_based(1);
        let other = SymbolId::from_zero_based(2);
        fixture.bind_item(boundary, clock_symbol);
        fixture.bind_item(second, other);
        for (ordinal, &(item, call, argument, clock, _)) in callers.iter().enumerate() {
            fixture.bind_expression_symbol(clock, clock_symbol);
            fixture.bind_item(item, SymbolId::from_zero_based(ordinal + 3));
            fixture.bind_expression_symbol(call, target);
            fixture.bind_type_ref(
                argument,
                if ordinal % 2 == 0 {
                    TypeId::U32
                } else {
                    TypeId::U64
                },
            );
        }
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    fixture.prepare_with(PreparationOptions {
                        specialization_requests: &[target, other].map(|symbol| {
                            SpecializationRequest {
                                declaration_symbol_id: symbol.raw(),
                                type_args: vec![TypeId::U32.raw()],
                            }
                        }),
                        ..Default::default()
                    })
                })
        };
        let single = run(1);
        let parallel = run(16);
        assert_eq!(single.is_ok(), !invalid, "{:?}", single.prepare_refusals);
        assert_eq!(single.metrics.generic_specializations_count, 3);
        let seeded = single
            .find_specialization(target.raw(), &[TypeId::U32.raw()])
            .unwrap();
        let discovered = single
            .find_specialization(target.raw(), &[TypeId::U64.raw()])
            .unwrap();
        assert!(seeded.raw() < discovered.raw());
        for (ordinal, &(_, call, _, clock, folded)) in callers.iter().enumerate() {
            let caller = single
                .find_monomorphic_specialization(SymbolId::from_zero_based(ordinal + 3).raw())
                .unwrap();
            assert_eq!(
                closed_call_target_for(&single, &fixture.dense_index, caller, clock),
                Some(PreparedCallTarget::Boundary {
                    application_id: clock_symbol.raw()
                })
            );
            let local = single
                .local_expression_index(caller, fixture.expression_slot(folded))
                .unwrap();
            assert_eq!(
                single.specialized_const_value(caller, local),
                Some(PreparedConstValue::Uint((ordinal % 48) as u64 + 11))
            );
            if invalid && ordinal % 48 % 5 == 0 {
                assert_eq!(
                    closed_call_target_for(&single, &fixture.dense_index, caller, call),
                    None
                );
            } else {
                assert_eq!(
                    closed_call_target_for(&single, &fixture.dense_index, caller, call),
                    Some(PreparedCallTarget::Machine {
                        spec_id: if ordinal % 2 == 0 { seeded } else { discovered }
                    })
                );
            }
        }
        if invalid {
            assert_eq!(single.prepare_refusals.len(), 20);
            assert!(
                single
                    .prepare_refusals
                    .iter()
                    .all(|refusal| refusal.kind == PrepareRefusalKind::StaticArityMismatch)
            );
        }
        assert_eq!(single, parallel);
        assert_eq!(format!("{single:?}"), format!("{parallel:?}"));
    }
}
