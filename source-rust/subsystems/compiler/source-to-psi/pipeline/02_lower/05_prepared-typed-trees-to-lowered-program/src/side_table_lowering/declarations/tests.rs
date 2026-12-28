// Unit tests for declaration and signature lowering: lazy imported layouts, builtin atomics, multi-parameter generic borrows, trailing value parameters, overload call targets, and `ClosedCallEdges` CSR.

use super::*;
use crate::side_table_lowering::{SideTableLoweringInput, lower_from_side_tables};
use arena::HandleSpan;
use prepared_source::side_table::PreparedSideTable;
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    DataDefinition, DataField, DataMember, DataProperties, DataVariant, StateParameterNode,
};
use syntax_trees::statement::StatementNode;
use typed_trees::side_table::{TypeKind, TypedSideTable, TypedSideTableCounts};

fn test_ident_in(name: &str, source_id: SourceId) -> Identifier {
    Identifier::new(
        name,
        SourceSpan {
            source_id,
            span: source_text::Span {
                start: 0,
                end: name.len(),
            },
        },
    )
}

fn test_ident(name: &str) -> Identifier {
    test_ident_in(name, SourceId(1))
}

fn data_item(name: Identifier, members: HandleSpan<DataMember>) -> Item {
    Item::Data(DataDefinition {
        name,
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties::default(),
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members,
    })
}

#[test]
fn imported_layouts_follow_fields_and_first_use() {
    use super::super::context::SideTableContext;
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let field_type = syntax.type_references.insert_named(test_ident("Payload"));
    let field = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: test_ident("payload"),
            type_reference: field_type,
            ..Default::default()
        }));
    let primary = syntax.push_root_item(data_item(
        test_ident("Packet"),
        HandleSpan::from_parts(field, 1),
    ));
    let payload = syntax.push_root_item(data_item(
        test_ident_in("Payload", SourceId(2)),
        Default::default(),
    ));
    let extra = syntax.push_root_item(data_item(
        test_ident_in("Extra", SourceId(2)),
        Default::default(),
    ));
    let dense = syntax.dense_index();
    let primary_symbol = SymbolId::from_zero_based(1);
    let payload_symbol = SymbolId::from_zero_based(2);
    let extra_symbol = SymbolId::from_zero_based(3);
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    resolved.bind_item_symbol(&dense, primary, primary_symbol);
    resolved.bind_item_symbol(&dense, payload, payload_symbol);
    resolved.bind_item_symbol(&dense, extra, extra_symbol);
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 4,
    });
    let payload_type = typed.type_pool.intern_data(payload_symbol.raw());
    let extra_type = typed.type_pool.intern_data(extra_symbol.raw());
    typed.bind_type_reference_type(dense.type_reference_slot(field_type).unwrap(), payload_type);
    let prepared = PreparedSideTable::new();
    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    lower_declarations_and_signatures(&mut context, DeclarationLoweringOptions::default()).unwrap();
    let dependency = context.record_for_symbol(payload_symbol.raw()).unwrap();
    let owner = context.record_for_symbol(primary_symbol.raw()).unwrap();
    assert!(dependency < owner);
    assert!(context.record_for_symbol(extra_symbol.raw()).is_none());

    let machine = MachineId::new(1).unwrap();
    let first = context.lower_type(machine, extra_type, &[]).unwrap();
    let record = context.record_for_symbol(extra_symbol.raw()).unwrap();
    assert_eq!(first, Some(crate::body::ValueType::record(record)));
    assert_eq!(context.lower_type(machine, extra_type, &[]).unwrap(), first);
    assert_eq!(context.records.len(), 3);
}

#[test]
fn builtin_atomic_names_unit_param_elision_and_skipped_recursive_lemmas_lower_cleanly() {
    assert_eq!(
        builtin_atomic_cell_for_name("AtomicBool"),
        Some(AtomicCellType::Boolean)
    );
    assert!(builtin_atomic_cell_for_name("AtomicU32").is_some());
    assert!(builtin_atomic_cell_for_name("AtomicI64").is_some());
    assert!(builtin_atomic_cell_for_name("NotAtomic").is_none());

    let mut syntax = SyntaxTrees::new(SourceId(1));

    let nat_ref = syntax.type_references.insert_named(test_ident("Nat"));
    let prev_field = syntax.items.append_data_payload_field(DataField {
        name: test_ident("prev"),
        type_reference: nat_ref,
        ..Default::default()
    });
    let zero_case = syntax
        .items
        .append_data_member(DataMember::Variant(DataVariant {
            name: test_ident("Zero"),
            payload: Default::default(),
            ..Default::default()
        }));
    let _succ_case = syntax
        .items
        .append_data_member(DataMember::Variant(DataVariant {
            name: test_ident("Succ"),
            payload: HandleSpan::from_parts(prev_field, 1),
            ..Default::default()
        }));
    let nat_item = syntax.push_root_item(data_item(
        test_ident("Nat"),
        HandleSpan::from_parts(zero_case, 2),
    ));

    let atomic_ref = syntax
        .type_references
        .insert_named(test_ident("AtomicBool"));
    let cell_field = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: test_ident("value"),
            type_reference: atomic_ref,
            ..Default::default()
        }));
    let cell_item = syntax.push_root_item(data_item(
        test_ident("Cell"),
        HandleSpan::from_parts(cell_field, 1),
    ));

    let nat_ret_ref = syntax.type_references.insert_named(test_ident("Nat"));
    let lemma_state = syntax.items.insert_state(&State {
        name: test_ident_in("zero", SourceId(2)),
        return_type: nat_ret_ref,
        ..Default::default()
    });
    let lemma_state_ref = syntax.items.append_state_handle(lemma_state);
    let lemma_item = syntax.push_root_item(Item::Machine(Machine {
        name: test_ident_in("zero", SourceId(2)),
        states: HandleSpan::from_parts(lemma_state_ref, 1),
        ..Default::default()
    }));

    let unit_ref = syntax.type_references.insert_named(test_ident("()"));
    let u32_ref = syntax.type_references.insert_named(test_ident("u32"));
    let unit_param_node = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: test_ident("declaration"),
            type_reference: unit_ref,
            ..Default::default()
        });
    let unit_parameter = syntax.items.append_state_parameter_handle(unit_param_node);
    let lit_seven = syntax
        .expressions
        .insert(syntax_trees::expression::ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(7),
        ));
    let return_statement = syntax
        .statements
        .insert(StatementNode::Expression(lit_seven));
    let return_statement_handle = syntax.items.append_statement_handle(return_statement);
    let helper_state = syntax.items.insert_state(&State {
        name: test_ident("helper"),
        parameters: HandleSpan::from_parts(unit_parameter, 1),
        return_type: u32_ref,
        statements: HandleSpan::from_parts(return_statement_handle, 1),
        ..Default::default()
    });
    let helper_state_ref = syntax.items.append_state_handle(helper_state);
    let helper_item = syntax.push_root_item(Item::Machine(Machine {
        name: test_ident("helper"),
        states: HandleSpan::from_parts(helper_state_ref, 1),
        ..Default::default()
    }));

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let symbol_nat = SymbolId::from_zero_based(1);
    let symbol_cell = SymbolId::from_zero_based(2);
    let symbol_atomic = SymbolId::from_zero_based(3);
    let symbol_lemma = SymbolId::from_zero_based(4);
    let symbol_helper = SymbolId::from_zero_based(5);
    resolved.bind_item_symbol(&dense, nat_item, symbol_nat);
    resolved.bind_item_symbol(&dense, cell_item, symbol_cell);
    resolved.bind_item_symbol(&dense, lemma_item, symbol_lemma);
    resolved.bind_item_symbol(&dense, helper_item, symbol_helper);

    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 8,
    });
    let natural_number_type = typed
        .type_pool
        .intern(TypeKind::Data, symbol_nat.raw(), 0, 0);
    let atomic_type = typed
        .type_pool
        .intern(TypeKind::Data, symbol_atomic.raw(), 0, 0);
    typed.bind_type_reference_type(
        dense.type_reference_slot(nat_ref).unwrap(),
        natural_number_type,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(nat_ret_ref).unwrap(),
        natural_number_type,
    );
    typed.bind_type_reference_type(dense.type_reference_slot(atomic_ref).unwrap(), atomic_type);
    typed.bind_type_reference_type(dense.type_reference_slot(unit_ref).unwrap(), TypeId::UNIT);
    typed.bind_type_reference_type(dense.type_reference_slot(u32_ref).unwrap(), TypeId::U32);
    typed.bind_expression_type(dense.expression_slot(lit_seven).unwrap(), TypeId::U32);

    let prepared = PreparedSideTable::new();
    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("should skip Nat lemma, preregister AtomicBool, and elide () parameter");
    assert_eq!(
        elaboration.module.machines.len(),
        1,
        "only runtime `helper` machine should be emitted (Nat lemma skipped)"
    );
}

#[test]
fn resolves_multi_param_generic_borrowed_formal_by_declared_ordinal() {
    use prepared_source::side_table::PreparedSideTable;
    use source_text::SourceId;
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::SyntaxTrees;
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{
        DataDefinition, DataField, DataMember, Item, Machine, State, StateParameterNode,
        TypeParameter, TypeParameterKind,
    };
    use typed_trees::side_table::{TypeId, TypeKind, TypedSideTable, TypedSideTableCounts};

    use super::super::context::SideTableContext;
    use super::lower_declarations_and_signatures;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // data Subject { x: u64; }
    let u64_ref_a = syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let subj_field = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: Identifier::generated("x"),
            type_reference: u64_ref_a,
            ..Default::default()
        }));
    let subject_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: Identifier::generated("Subject"),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: Default::default(),
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: arena::HandleSpan::from_parts(subj_field, 1),
    }));

    // data Counts { n: u32; }
    let u32_ref_a = syntax
        .type_references
        .insert_named(Identifier::generated("u32"));
    let counts_field = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: Identifier::generated("n"),
            type_reference: u32_ref_a,
            ..Default::default()
        }));
    let counts_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: Identifier::generated("Counts"),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: Default::default(),
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: arena::HandleSpan::from_parts(counts_field, 1),
    }));

    // machine visit<T, Visitor, Context>(value: @T, context: @mutable Context) {}
    let tp_t = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("T"),
        kind: TypeParameterKind::Type,
        bounds: Default::default(),
    });
    let _tp_v = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("Visitor"),
        kind: TypeParameterKind::Type,
        bounds: Default::default(),
    });
    let _tp_ctx = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("Context"),
        kind: TypeParameterKind::Type,
        bounds: Default::default(),
    });
    let t_named = syntax
        .type_references
        .insert_named(Identifier::generated("T"));
    let t_ref = syntax
        .type_references
        .insert_reference(t_named, language_core::ReferenceAccess::Shared);
    let ctx_named = syntax
        .type_references
        .insert_named(Identifier::generated("Context"));
    let ctx_ref = syntax
        .type_references
        .insert_reference(ctx_named, language_core::ReferenceAccess::Mutable);
    let p0 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("value"),
            type_reference: t_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p1 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("context"),
            type_reference: ctx_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p_start = syntax.items.append_state_parameter_handle(p0);
    let _ = syntax.items.append_state_parameter_handle(p1);
    let visit_state = syntax.items.insert_state(&State {
        name: Identifier::generated("visit"),
        parameters: arena::HandleSpan::from_parts(p_start, 2),
        ..Default::default()
    });
    let visit_state_h = syntax.items.append_state_handle(visit_state);
    let visit_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("visit"),
        type_parameters: arena::HandleSpan::from_parts(tp_t, 3),
        states: arena::HandleSpan::from_parts(visit_state_h, 1),
        ..Default::default()
    }));

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let symbol_subject = SymbolId::from_zero_based(1);
    let symbol_counts = SymbolId::from_zero_based(2);
    let symbol_visit = SymbolId::from_zero_based(3);
    resolved.bind_item_symbol(&dense, subject_item, symbol_subject);
    resolved.bind_item_symbol(&dense, counts_item, symbol_counts);
    resolved.bind_item_symbol(&dense, visit_item, symbol_visit);

    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 8,
    });
    let subject_type = typed
        .type_pool
        .intern(TypeKind::Data, symbol_subject.raw(), 0, 0);
    let counts_type = typed
        .type_pool
        .intern(TypeKind::Data, symbol_counts.raw(), 0, 0);
    // Mirror Stage 03: both `T` and `Context` have `data_second = 0` with distinct symbol ids.
    let gp_t = typed.type_pool.intern(TypeKind::GenericParam, 100, 0, 0);
    let gp_ctx = typed.type_pool.intern(TypeKind::GenericParam, 102, 0, 0);
    let ref_gp_t = typed
        .type_pool
        .intern(TypeKind::Reference, gp_t.raw(), 0, 0);
    let ref_gp_ctx = typed
        .type_pool
        .intern(TypeKind::Reference, gp_ctx.raw(), 1, 0);
    typed.bind_type_reference_type(dense.type_reference_slot(u64_ref_a).unwrap(), TypeId::U64);
    typed.bind_type_reference_type(dense.type_reference_slot(u32_ref_a).unwrap(), TypeId::U32);
    typed.bind_type_reference_type(dense.type_reference_slot(t_named).unwrap(), gp_t);
    typed.bind_type_reference_type(dense.type_reference_slot(t_ref).unwrap(), ref_gp_t);
    typed.bind_type_reference_type(dense.type_reference_slot(ctx_named).unwrap(), gp_ctx);
    typed.bind_type_reference_type(dense.type_reference_slot(ctx_ref).unwrap(), ref_gp_ctx);

    let mut prepared = PreparedSideTable::new();
    let spec_id = prepared
        .register_specialization(
            symbol_visit.raw(),
            0,
            false,
            &[subject_type.raw(), 0x4123_4567, counts_type.raw()],
            0,
            0,
        )
        .expect("register specialization");

    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let (signatures, _) = lower_declarations_and_signatures(
        &mut context,
        super::DeclarationLoweringOptions {
            entry_specialization: Some(spec_id),
            ..Default::default()
        },
    )
    .expect("multi-param generic specialization must lower cleanly");

    let (_, signature) = signatures.iter().next().expect("lowered visit machine");
    assert_eq!(signature.parameters.len(), 2);
    assert_ne!(
        signature.parameters[0], signature.parameters[1],
        "`value: @T` (Subject) and `context: @mutable Context` (Counts) must lower to distinct record types"
    );
    assert_eq!(signature.borrowed.len(), 2);
    assert_eq!(
        signature.borrowed[0].access,
        language_core::ReferenceAccess::Shared
    );
    assert_eq!(
        signature.borrowed[1].access,
        language_core::ReferenceAccess::Mutable
    );
}

#[test]
fn appends_runtime_value_type_parameter_as_trailing_formal() {
    use prepared_source::side_table::PreparedSideTable;
    use source_text::SourceId;
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::SyntaxTrees;
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{
        Item, Machine, State, StateParameterNode, TypeParameter, TypeParameterKind,
    };
    use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

    use super::super::context::SideTableContext;
    use super::lower_declarations_and_signatures;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // machine read_at<Index: u32>(limit: u64) -> u32 {}
    let u32_ref = syntax
        .type_references
        .insert_named(Identifier::generated("u32"));
    let u64_ref = syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let ret_ref = syntax
        .type_references
        .insert_named(Identifier::generated("u32"));
    let tp_index = syntax.items.append_type_parameter(TypeParameter {
        name: Identifier::generated("Index"),
        kind: TypeParameterKind::Value {
            type_reference: u32_ref,
        },
        bounds: Default::default(),
    });
    let p0 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("limit"),
            type_reference: u64_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p0_list = syntax.items.append_state_parameter_handle(p0);
    let state = syntax.items.insert_state(&State {
        name: Identifier::generated("read_at"),
        parameters: arena::HandleSpan::from_parts(p0_list, 1),
        return_type: ret_ref,
        ..Default::default()
    });
    let state_h = syntax.items.append_state_handle(state);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("read_at"),
        type_parameters: arena::HandleSpan::from_parts(tp_index, 1),
        states: arena::HandleSpan::from_parts(state_h, 1),
        ..Default::default()
    }));

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let symbol_read_at = SymbolId::from_zero_based(1);
    resolved.bind_item_symbol(&dense, machine_item, symbol_read_at);

    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 4,
    });
    typed.bind_type_reference_type(dense.type_reference_slot(u32_ref).unwrap(), TypeId::U32);
    typed.bind_type_reference_type(dense.type_reference_slot(u64_ref).unwrap(), TypeId::U64);
    typed.bind_type_reference_type(dense.type_reference_slot(ret_ref).unwrap(), TypeId::U32);

    let mut prepared = PreparedSideTable::new();
    let spec_id = prepared
        .register_specialization(symbol_read_at.raw(), 0, false, &[0x4123_4567], 0, 0)
        .expect("register specialization");

    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let (signatures, _) = lower_declarations_and_signatures(
        &mut context,
        super::DeclarationLoweringOptions {
            entry_specialization: Some(spec_id),
            ..Default::default()
        },
    )
    .expect("value type parameter machine must lower cleanly");

    let (_, signature) = signatures.iter().next().expect("lowered read_at signature");
    assert_eq!(
        signature.parameters.len(),
        2,
        "runtime value type parameter `Index: u32` must be appended as trailing formal"
    );
    assert_ne!(
        signature.parameters[0], signature.parameters[1],
        "`limit: u64` and trailing `Index: u32` must have distinct scalar types"
    );
}

#[test]
fn collect_machine_refs_prefers_stage03_overload_call_target() {
    use syntax_trees::expression::{ExpressionNode, TableCallExpression};

    // The typed call target takes precedence over the resolved overload group.
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let call_expression = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: syntax_trees::expression::ExpressionHandle::invalid(),
                receiver: syntax_trees::expression::ExpressionHandle::invalid(),
                target: Identifier::generated("add"),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: arena::HandleSpan::empty(),
                evidence_arguments: arena::HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let plain_expression = syntax.expressions.insert(ExpressionNode::Name {
        members: arena::HandleSpan::empty(),
        application: None,
    });
    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let stage02_two_arg = SymbolId::from_zero_based(10);
    let stage03_three_arg = SymbolId::from_zero_based(11);
    resolved.bind_expression_symbol(&dense, call_expression, stage02_two_arg);
    resolved.bind_expression_symbol(&dense, plain_expression, stage02_two_arg);

    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 16,
    });
    typed.record_call_target(
        dense.expression_slot(call_expression).unwrap(),
        stage03_three_arg.raw(),
    );
    let prepared = PreparedSideTable::new();
    let context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);

    let mut syms = Vec::new();
    collect_machine_refs_in_expr(&context, call_expression, &mut syms);
    assert_eq!(syms, vec![stage03_three_arg.raw()]);
    assert!(!syms.contains(&stage02_two_arg.raw()));

    // Negative twin: without a Stage 03 overload override, falls back to Stage 02 symbol.
    syms.clear();
    collect_machine_refs_in_expr(&context, plain_expression, &mut syms);
    assert_eq!(syms, vec![stage02_two_arg.raw()]);
}

#[test]
fn build_prelude_does_not_publish_a_synthetic_service_boundary() {
    use syntax_trees::item::{StateSignature, TraitDefinition};

    // Build::service lowers through prepare and describe_service. Importing
    // the request protocol must not invent a third callable.
    let mut build_syntax = SyntaxTrees::new(SourceId(1));
    let plan_item = build_syntax.push_root_item(Item::Data(DataDefinition {
        name: Identifier::generated("BuildPlan"),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: Default::default(),
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: HandleSpan::empty(),
    }));
    let svc_item = build_syntax.push_root_item(Item::Data(DataDefinition {
        name: Identifier::generated("BoundaryServiceReference"),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: Default::default(),
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: HandleSpan::empty(),
    }));
    let plan_ref = build_syntax
        .type_references
        .insert_named(Identifier::generated("BuildPlan"));
    let builder_ref = build_syntax
        .type_references
        .insert_reference(plan_ref, language_core::ReferenceAccess::Shared);
    let prior_ref = build_syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let svc_ref = build_syntax
        .type_references
        .insert_named(Identifier::generated("BoundaryServiceReference"));
    let p0 = build_syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("builder"),
            type_reference: builder_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p1 = build_syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("prior"),
            type_reference: prior_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p2 = build_syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("service"),
            type_reference: svc_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p_start = build_syntax.items.append_state_parameter_handle(p0);
    let _ = build_syntax.items.append_state_parameter_handle(p1);
    let _ = build_syntax.items.append_state_parameter_handle(p2);
    let extend_signature = build_syntax.items.insert_state_signature(&StateSignature {
        name: Identifier::generated("extend_reach"),
        parameters: arena::HandleSpan::from_parts(p_start, 3),
        return_type: prior_ref,
        ..Default::default()
    });
    let sig_h = build_syntax
        .items
        .append_state_signature_handle(extend_signature);
    let _trait_item = build_syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        is_public: true,
        name: Identifier::generated("BuildRequestOperations"),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::from_parts(sig_h, 1),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));
    let entry_state = build_syntax.items.insert_state(&State {
        name: Identifier::generated("build"),
        ..Default::default()
    });
    let entry_state_h = build_syntax.items.append_state_handle(entry_state);
    let _entry_machine = build_syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("build"),
        states: HandleSpan::from_parts(entry_state_h, 1),
        ..Default::default()
    }));

    let build_dense = build_syntax.dense_index();
    let mut build_resolved = ResolvedSideTable::from_dense_index(&build_dense);
    let plan_sym = SymbolId::from_zero_based(1);
    let svc_sym = SymbolId::from_zero_based(2);
    build_resolved.bind_item_symbol(&build_dense, plan_item, plan_sym);
    build_resolved.bind_item_symbol(&build_dense, svc_item, svc_sym);

    let mut build_typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: build_dense.items.len(),
        expression_count: build_dense.expressions.len(),
        statement_count: build_dense.statements.len(),
        type_reference_count: build_dense.type_references.len(),
        symbol_count: 8,
    });
    let plan_type = build_typed.type_pool.intern_data(plan_sym.raw());
    let builder_type = build_typed
        .type_pool
        .intern_reference(plan_type, typed_trees::side_table::REFERENCE_ACCESS_SHARED);
    let svc_type = build_typed.type_pool.intern_data(svc_sym.raw());
    build_typed.bind_type_reference_type(
        build_dense.type_reference_slot(builder_ref).unwrap(),
        builder_type,
    );
    build_typed.bind_type_reference_type(
        build_dense.type_reference_slot(prior_ref).unwrap(),
        TypeId::U64,
    );
    build_typed
        .bind_type_reference_type(build_dense.type_reference_slot(svc_ref).unwrap(), svc_type);

    let build_prepared = PreparedSideTable::new();
    let mut build_ctx = SideTableContext::new(
        &build_syntax,
        &build_dense,
        &build_resolved,
        &build_typed,
        &build_prepared,
    );
    let _ =
        lower_declarations_and_signatures(&mut build_ctx, DeclarationLoweringOptions::default())
            .expect("build prelude declarations must lower cleanly");
    assert!(build_ctx.boundary_for_name("Build::service").is_none());
    let request = build_ctx
        .boundary_for_name("BuildRequestOperations::extend_reach")
        .expect("the declared requirement remains available");
    assert!(
        build_ctx
            .boundary_for_application(request.get() as u32)
            .is_none(),
        "a coincidentally equal application identifier cannot select a host boundary"
    );
}

#[test]
fn borrowed_slice_parameters_record_slice_referent_and_exclude_owned_arrays() {
    use prepared_source::side_table::PreparedSideTable;
    use source_text::SourceId;
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::SyntaxTrees;
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{Item, Machine, State, StateParameterNode};
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};
    use typed_trees::side_table::{
        REFERENCE_ACCESS_MUTABLE, REFERENCE_ACCESS_SHARED, TypeId, TypedSideTable,
        TypedSideTableCounts,
    };

    use super::super::context::SideTableContext;
    use super::lower_declarations_and_signatures;
    use crate::body::BorrowedReferent;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    let elem_ref = syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let slice_ref = syntax.type_references.insert(TypeReferenceNode::Slice {
        element_type: elem_ref,
    });
    let shared_slice_ref = syntax.type_references.insert(TypeReferenceNode::Reference {
        access: language_core::ReferenceAccess::Shared,
        referee: slice_ref,
        lifetime: None,
    });
    let mutable_slice_ref = syntax.type_references.insert(TypeReferenceNode::Reference {
        access: language_core::ReferenceAccess::Mutable,
        referee: slice_ref,
        lifetime: None,
    });
    let owned_array_ref = syntax
        .type_references
        .insert(TypeReferenceNode::FixedArray {
            element_type: elem_ref,
            length: FixedArrayLength::Literal(2),
        });

    let p0 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("records"),
            type_reference: shared_slice_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p1 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("scratch"),
            type_reference: mutable_slice_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p2 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: Identifier::generated("owned"),
            type_reference: owned_array_ref,
            is_const: false,
            is_mutable: false,
            relevance: Default::default(),
        });
    let p0_list = syntax.items.append_state_parameter_handle(p0);
    let _ = syntax.items.append_state_parameter_handle(p1);
    let _ = syntax.items.append_state_parameter_handle(p2);
    let state = syntax.items.insert_state(&State {
        name: Identifier::generated("bound"),
        parameters: arena::HandleSpan::from_parts(p0_list, 3),
        ..Default::default()
    });
    let state_h = syntax.items.append_state_handle(state);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: Identifier::generated("bound"),
        states: arena::HandleSpan::from_parts(state_h, 1),
        ..Default::default()
    }));

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let symbol_bound = SymbolId::from_zero_based(1);
    resolved.bind_item_symbol(&dense, machine_item, symbol_bound);

    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 4,
    });
    let slice_type = typed.type_pool.intern_slice(TypeId::U64);
    let shared_slice_type = typed
        .type_pool
        .intern_reference(slice_type, REFERENCE_ACCESS_SHARED);
    let mutable_slice_type = typed
        .type_pool
        .intern_reference(slice_type, REFERENCE_ACCESS_MUTABLE);
    let owned_array_type = typed
        .type_pool
        .intern_array(TypeId::U64, typed_trees::FixedArrayExtent::Literal(2))
        .expect("intern fixed array");
    typed.bind_type_reference_type(
        dense.type_reference_slot(shared_slice_ref).unwrap(),
        shared_slice_type,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(mutable_slice_ref).unwrap(),
        mutable_slice_type,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(owned_array_ref).unwrap(),
        owned_array_type,
    );

    let mut prepared = PreparedSideTable::new();
    let spec_id = prepared
        .register_monomorphic_specialization(symbol_bound.raw(), 0, false, 0, 0)
        .expect("register specialization");

    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let (signatures, _) = lower_declarations_and_signatures(
        &mut context,
        super::DeclarationLoweringOptions {
            entry_specialization: Some(spec_id),
            ..Default::default()
        },
    )
    .expect("borrowed slice signature must lower cleanly");

    let (_, signature) = signatures.iter().next().expect("lowered bound signature");
    assert_eq!(signature.parameters.len(), 3);
    assert_eq!(
        signature.borrowed.len(),
        2,
        "shared and mutable slice formals must be borrowed while owned fixed arrays are not"
    );
    assert_eq!(signature.borrowed[0].position, 0);
    assert_eq!(
        signature.borrowed[0].access,
        language_core::ReferenceAccess::Shared
    );
    assert_eq!(signature.borrowed[0].referent, BorrowedReferent::Slice);
    assert_eq!(signature.borrowed[1].position, 1);
    assert_eq!(
        signature.borrowed[1].access,
        language_core::ReferenceAccess::Mutable
    );
    assert_eq!(signature.borrowed[1].referent, BorrowedReferent::Slice);
}

#[test]
fn imported_entry_machine_does_not_prune_primary_source_machines_without_main() {
    use prepared_source::side_table::PreparedSideTable;
    use source_text::{SourceId, SourceSpan};
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::SyntaxTrees;
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{Item, Machine, State};
    use typed_trees::side_table::{TypedSideTable, TypedSideTableCounts};

    use super::super::context::SideTableContext;
    use super::lower_declarations_and_signatures;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Primary user file (SourceId(1)) has only `write_past_top` (no `main`/`entry`).
    let user_ident = Identifier::new(
        "write_past_top",
        SourceSpan::new(SourceId(1), source_text::Span::new(0, 14)),
    );
    let user_state = syntax.items.insert_state(&State {
        name: user_ident.clone(),
        ..Default::default()
    });
    let user_state_h = syntax.items.append_state_handle(user_state);
    let user_item = syntax.push_root_item(Item::Machine(Machine {
        name: user_ident,
        states: arena::HandleSpan::from_parts(user_state_h, 1),
        ..Default::default()
    }));

    // Imported/toolchain file (SourceId(2)) has a machine named `entry`.
    let imported_ident = Identifier::new(
        "entry",
        SourceSpan::new(SourceId(2), source_text::Span::new(0, 5)),
    );
    let imported_state = syntax.items.insert_state(&State {
        name: imported_ident.clone(),
        ..Default::default()
    });
    let imported_state_h = syntax.items.append_state_handle(imported_state);
    let imported_item = syntax.push_root_item(Item::Machine(Machine {
        name: imported_ident,
        states: arena::HandleSpan::from_parts(imported_state_h, 1),
        ..Default::default()
    }));

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let symbol_user = SymbolId::from_zero_based(1);
    let symbol_imported = SymbolId::from_zero_based(2);
    resolved.bind_item_symbol(&dense, user_item, symbol_user);
    resolved.bind_item_symbol(&dense, imported_item, symbol_imported);

    let typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 4,
    });

    let mut prepared = PreparedSideTable::new();
    prepared
        .register_monomorphic_specialization(symbol_user.raw(), 0, false, 0, 0)
        .expect("register user spec");
    prepared
        .register_monomorphic_specialization(symbol_imported.raw(), 0, false, 0, 0)
        .expect("register imported spec");

    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let (signatures, _) = lower_declarations_and_signatures(
        &mut context,
        super::DeclarationLoweringOptions::default(),
    )
    .expect("primary source machine without main must lower cleanly");

    assert_eq!(
        signatures.len(),
        1,
        "only the primary source machine must be planned; imported `entry` must not hijack reachability"
    );
    assert!(
        context.machine_for_symbol(symbol_user.raw()).is_some(),
        "primary source machine `write_past_top` must not be pruned"
    );
    assert!(
        context.machine_for_symbol(symbol_imported.raw()).is_none(),
        "unreferenced imported `entry` machine must not hijack entry selection"
    );
}

#[test]
fn operator_resolution_preserves_order_visibility_and_self_exclusion() {
    use crate::body::ValueType;
    use syntax_trees::expression::BinaryOperator;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let carrier = syntax.type_references.insert_named(test_ident("Pair"));
    let [left, right] = ["left", "right"].map(|name| {
        syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: test_ident(name),
                type_reference: carrier,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            })
    });
    let first = syntax.items.append_state_parameter_handle(left);
    syntax.items.append_state_parameter_handle(right);
    let state = syntax.items.insert_state(&State {
        name: test_ident("entry"),
        parameters: HandleSpan::from_parts(first, 2),
        ..Default::default()
    });
    let states = HandleSpan::from_parts(syntax.items.append_state_handle(state), 1);
    let items = [
        ("local", 1, false),
        ("exported", 2, true),
        ("caller", 1, false),
        ("other", 2, false),
    ]
    .map(|(name, file, is_public)| {
        syntax.push_root_item(Item::Machine(Machine {
            name: test_ident_in(name, SourceId(file)),
            states,
            is_public,
            spelling: matches!(name, "local" | "exported")
                .then_some(language_core::OperatorSpelling::Add),
            ..Default::default()
        }))
    });
    let dense = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense);
    let typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: 0,
        statement_count: 0,
        type_reference_count: dense.type_references.len(),
        symbol_count: 0,
    });
    let prepared = PreparedSideTable::new();
    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let pair = ValueType::record(semantic_vocabulary::StructuralTypeId::new(1).unwrap());
    let mut signatures = IdTable::default();
    let [local, exported, caller, other] = items.map(|item| {
        let mut signature = Signature::unread();
        signature.parameters = std::sync::Arc::from([pair, pair]);
        let machine_id = signatures.push(signature);
        context.push_machine_plan(LoweredMachinePlan {
            machine_id,
            source: MachineSource::Item(item),
            state_index: 0,
            spec_id: None,
            synthetic_spec: None,
            next_slot_for_source: None,
        });
        machine_id
    });
    let resolve = |machine, operator| {
        context.resolve_operator_machine(machine, operator, pair, pair, None, None, &signatures)
    };
    assert_eq!(resolve(caller, BinaryOperator::Add), Some(local));
    assert_eq!(resolve(other, BinaryOperator::Add), Some(exported));
    assert_eq!(resolve(local, BinaryOperator::Add), Some(exported));
    assert_eq!(resolve(exported, BinaryOperator::Add), None);
    assert_eq!(resolve(caller, BinaryOperator::Subtract), None);
}

#[test]
fn reachability_follows_every_application_of_a_source_and_only_its_callbacks() {
    use prepared_source::side_table::{PreparedCallTarget, encode_spec_symbol};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let items = ["apply", "first", "second", "unused", "target"].map(|name| {
        syntax.push_root_item(Item::Machine(Machine {
            name: test_ident(name),
            ..Default::default()
        }))
    });
    let dense = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense);
    let typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: 0,
        statement_count: 0,
        type_reference_count: 0,
        symbol_count: items.len() + 1,
    });
    for with_closed_call in [false, true] {
        let mut prepared = PreparedSideTable::new();
        let entry = prepared
            .register_specialization(1, 0, false, &[encode_spec_symbol(2).unwrap()], 0, 1)
            .unwrap();
        let target = prepared
            .register_monomorphic_specialization(5, 4, false, 0, 0)
            .unwrap();
        let second = prepared
            .register_specialization(1, 0, false, &[encode_spec_symbol(3).unwrap()], 0, 1)
            .unwrap();
        prepared
            .register_specialization(4, 3, false, &[encode_spec_symbol(5).unwrap()], 0, 1)
            .unwrap();
        if with_closed_call {
            assert!(prepared.record_closed_call(
                second,
                0,
                PreparedCallTarget::Machine { spec_id: target }
            ));
        }
        let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
        let mut sources = Vec::new();
        for (position, item) in items.into_iter().enumerate() {
            let symbol = position as u32 + 1;
            context.bind_symbol_item(symbol, item);
            sources.push((symbol, MachineSource::Item(item)));
        }
        let reached = collect_reachable_machine_sources(
            &context,
            &sources,
            ReachabilitySeeds {
                entry_spec: Some(entry),
                ..Default::default()
            },
        );
        for (position, expected) in [true, true, true, false, with_closed_call]
            .into_iter()
            .enumerate()
        {
            assert_eq!(reached.sources.contains_key(sources[position].1), expected);
        }
    }
}

#[test]
fn closed_call_edges_csr_preserves_sparse_fanout_and_inactive_marks() {
    let raw_edges = [(0usize, 2usize), (2, 1), (0, 3), (2, 3)];
    let mut inactive = vec![false; 4];
    let csr = ClosedCallEdges::from_edges(4, raw_edges.into_iter(), &mut inactive);

    assert_eq!(inactive, vec![false, true, true, true]);
    assert_eq!(csr.targets_for(0), &[2, 3]);
    assert_eq!(csr.targets_for(1), &[]);
    assert_eq!(csr.targets_for(2), &[1, 3]);
    assert_eq!(csr.targets_for(3), &[]);
    assert_eq!(csr.targets_for(4), &[]);

    let mut empty_inactive = Vec::new();
    let empty = ClosedCallEdges::from_edges(0, std::iter::empty(), &mut empty_inactive);
    assert_eq!(empty.targets_for(0), &[]);
}

#[test]
fn builtin_atomic_local_only_and_nested_placements_lower_without_data_field() {
    use semantic_vocabulary::{IntegerSign, IntegerType};
    use syntax_trees::statement::TableLocalData;
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Only local variables mention `AtomicU32` and `[AtomicBool; 2]`; no data
    // declaration or machine signature mentions any atomic cell type.
    let atomic_u32_ref = syntax.type_references.insert_named(test_ident("AtomicU32"));
    let atomic_bool_ref = syntax
        .type_references
        .insert_named(test_ident("AtomicBool"));
    let atomic_bool_array_ref = syntax
        .type_references
        .insert(TypeReferenceNode::FixedArray {
            element_type: atomic_bool_ref,
            length: FixedArrayLength::Literal(2),
        });

    let cell_stmt = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: test_ident("cell"),
            type_reference: atomic_u32_ref,
            is_mutable: true,
            ..Default::default()
        });
    let flags_stmt = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: test_ident("flags"),
            type_reference: atomic_bool_array_ref,
            is_mutable: true,
            ..Default::default()
        });
    let first_stmt = syntax.items.append_statement_handle(cell_stmt);
    let _second_stmt = syntax.items.append_statement_handle(flags_stmt);

    let entry_state = syntax.items.insert_state(&State {
        name: test_ident("entry"),
        statements: HandleSpan::from_parts(first_stmt, 2),
        ..Default::default()
    });
    let entry_state_ref = syntax.items.append_state_handle(entry_state);
    let entry_item = syntax.push_root_item(Item::Machine(Machine {
        name: test_ident("entry"),
        states: HandleSpan::from_parts(entry_state_ref, 1),
        ..Default::default()
    }));

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let symbol_entry = SymbolId::from_zero_based(1);
    let sym_atomic_u32 = SymbolId::from_zero_based(2);
    let symbol_atomic_bool = SymbolId::from_zero_based(3);
    resolved.bind_item_symbol(&dense, entry_item, symbol_entry);

    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 6,
    });
    let atomic_u32_ty = typed
        .type_pool
        .intern(TypeKind::Data, sym_atomic_u32.raw(), 0, 0);
    let atomic_bool_type = typed
        .type_pool
        .intern(TypeKind::Data, symbol_atomic_bool.raw(), 0, 0);
    let atomic_bool_array_type = typed
        .type_pool
        .intern_array(
            atomic_bool_type,
            typed_trees::side_table::FixedArrayExtent::Literal(2),
        )
        .unwrap();
    typed.bind_type_reference_type(
        dense.type_reference_slot(atomic_u32_ref).unwrap(),
        atomic_u32_ty,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(atomic_bool_ref).unwrap(),
        atomic_bool_type,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(atomic_bool_array_ref).unwrap(),
        atomic_bool_array_type,
    );

    let prepared = PreparedSideTable::new();
    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("local-only builtin atomic cells must lower cleanly");

    let expected_u32 =
        AtomicCellType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    assert!(
        elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|row| row.shape == terminal_psi::StructuralTypeShape::AtomicCell(expected_u32)),
        "local-only AtomicU32 must materialize an AtomicCell(u32) structural type"
    );
    assert!(
        elaboration.module.types.structural_types.iter().any(|row| {
            row.shape == terminal_psi::StructuralTypeShape::AtomicCell(AtomicCellType::Boolean)
        }),
        "local-only [AtomicBool; 2] must materialize an AtomicCell(bool) structural type"
    );
}

#[test]
fn user_declarations_named_like_builtin_atomics_stay_distinct() {
    use semantic_vocabulary::{IntegerSign, IntegerType};
    use syntax_trees::item::TypeAliasDefinition;
    use syntax_trees::statement::TableLocalData;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // User `data AtomicU32 { value: u32 }` and `type AtomicI64 = u64`.
    let u32_field_ref = syntax.type_references.insert_named(test_ident("u32"));
    let user_field = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: test_ident("value"),
            type_reference: u32_field_ref,
            ..Default::default()
        }));
    let user_data_item = syntax.push_root_item(data_item(
        test_ident("AtomicU32"),
        HandleSpan::from_parts(user_field, 1),
    ));

    let u64_expansion_ref = syntax.type_references.insert_named(test_ident("u64"));
    let user_alias_item = syntax.push_root_item(Item::TypeAlias(TypeAliasDefinition {
        name: test_ident("AtomicI64"),
        is_public: true,
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        conformance_bounds: Vec::new(),
        authored_expansion: u64_expansion_ref,
        expansion: u64_expansion_ref,
        asserted_multiplicity: None,
    }));

    // Locals referencing the user data `AtomicU32`, the user alias `AtomicI64`,
    // and the genuine builtin `AtomicU32` (no user item).
    let user_data_ref = syntax.type_references.insert_named(test_ident("AtomicU32"));
    let user_alias_ref = syntax.type_references.insert_named(test_ident("AtomicI64"));
    let builtin_atomic_ref = syntax.type_references.insert_named(test_ident("AtomicU32"));

    let stmt_user_data = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: test_ident("user_record"),
            type_reference: user_data_ref,
            is_mutable: true,
            ..Default::default()
        });
    let stmt_user_alias = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: test_ident("user_alias"),
            type_reference: user_alias_ref,
            is_mutable: true,
            ..Default::default()
        });
    let stmt_builtin = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: test_ident("builtin_cell"),
            type_reference: builtin_atomic_ref,
            is_mutable: true,
            ..Default::default()
        });
    let first_stmt = syntax.items.append_statement_handle(stmt_user_data);
    let _second_stmt = syntax.items.append_statement_handle(stmt_user_alias);
    let _third_stmt = syntax.items.append_statement_handle(stmt_builtin);

    let entry_state = syntax.items.insert_state(&State {
        name: test_ident("entry"),
        statements: HandleSpan::from_parts(first_stmt, 3),
        ..Default::default()
    });
    let entry_state_ref = syntax.items.append_state_handle(entry_state);
    let entry_item = syntax.push_root_item(Item::Machine(Machine {
        name: test_ident("entry"),
        states: HandleSpan::from_parts(entry_state_ref, 1),
        ..Default::default()
    }));

    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    let symbol_user_data = SymbolId::from_zero_based(1);
    let symbol_user_alias = SymbolId::from_zero_based(2);
    let symbol_builtin_atomic = SymbolId::from_zero_based(3);
    let symbol_entry = SymbolId::from_zero_based(4);
    resolved.bind_item_symbol(&dense, user_data_item, symbol_user_data);
    resolved.bind_item_symbol(&dense, user_alias_item, symbol_user_alias);
    resolved.bind_item_symbol(&dense, entry_item, symbol_entry);

    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts {
        item_count: dense.items.len(),
        expression_count: dense.expressions.len(),
        statement_count: dense.statements.len(),
        type_reference_count: dense.type_references.len(),
        symbol_count: 8,
    });
    let user_data_type = typed
        .type_pool
        .intern(TypeKind::Data, symbol_user_data.raw(), 0, 0);
    let user_alias_type = typed
        .type_pool
        .intern(TypeKind::Data, symbol_user_alias.raw(), 0, 0);
    let builtin_atomic_type =
        typed
            .type_pool
            .intern(TypeKind::Data, symbol_builtin_atomic.raw(), 0, 0);
    typed.bind_type_reference_type(
        dense.type_reference_slot(u32_field_ref).unwrap(),
        TypeId::U32,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(u64_expansion_ref).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(user_data_ref).unwrap(),
        user_data_type,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(user_alias_ref).unwrap(),
        user_alias_type,
    );
    typed.bind_type_reference_type(
        dense.type_reference_slot(builtin_atomic_ref).unwrap(),
        builtin_atomic_type,
    );

    let prepared = PreparedSideTable::new();
    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let _ = lower_declarations_and_signatures(&mut context, DeclarationLoweringOptions::default())
        .expect("user declarations and builtin atomic cells must coexist");

    let expected_u32 =
        AtomicCellType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let builtin_record_id = context
        .record_for_symbol(symbol_builtin_atomic.raw())
        .expect("builtin AtomicU32 must be preregistered");
    assert_eq!(
        context.records.get(builtin_record_id).unwrap().shape,
        StorageShape::AtomicCell(expected_u32, crate::body::Qualification::NONE),
        "builtin AtomicU32 must lower to StorageShape::AtomicCell"
    );

    let user_record_id = context
        .record_for_symbol(symbol_user_data.raw())
        .expect("user data AtomicU32 must lower as a user record");
    assert_ne!(
        user_record_id, builtin_record_id,
        "user data AtomicU32 and builtin AtomicU32 must remain distinct records"
    );
    assert!(
        matches!(
            context.records.get(user_record_id).unwrap().shape,
            StorageShape::Record(_)
        ),
        "user data AtomicU32 must keep its Record shape, not be hijacked as AtomicCell"
    );

    assert!(
        context.record_for_symbol(symbol_user_alias.raw()).is_none(),
        "user type alias AtomicI64 must not be preregistered as a builtin AtomicCell"
    );
    let entry_machine = context.machine_for_symbol(symbol_entry.raw()).unwrap();
    let lowered_alias = context
        .lower_type(entry_machine, user_alias_type, &[])
        .expect("user type alias AtomicI64 must lower to its expansion");
    assert_eq!(
        lowered_alias,
        Some(crate::body::ValueType::Scalar(
            semantic_vocabulary::ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
            ),
            crate::body::Qualification::NONE,
        )),
        "user type alias AtomicI64 must expand to u64"
    );
}

#[test]
fn sized_booleans_cannot_lose_their_width_in_scalar_lowering() {
    use super::super::context::SideTableContext;

    let syntax = SyntaxTrees::new(SourceId(1));
    let dense = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense);
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let flags = [1, 7, 8, 9, 24, (1 << 32) + 8, u64::MAX]
        .map(|width| (width, typed.type_pool.intern_boolean(width).unwrap()));
    let prepared = PreparedSideTable::new();
    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let machine = MachineId::new(1).unwrap();
    assert!(
        context
            .lower_type(machine, TypeId::BOOL, &[])
            .unwrap()
            .is_some()
    );
    for (width, flag) in flags {
        let index = super::super::context::CanonicalGenericArg::Raw(flag.raw());
        assert_eq!(
            context.nominal_index_label(&index),
            Some(format!("bool{width}"))
        );
        let lowered = context.lower_type(machine, flag, &[]);
        if matches!(width, 1 | 7 | 8 | 9 | 24) {
            let scalar = lowered.unwrap().unwrap().scalar().unwrap();
            let semantic_vocabulary::ScalarType::BooleanBits(stored) = scalar else {
                panic!("expected a Boolean scalar for bool{width}");
            };
            assert_eq!(u64::from(stored.bits()), width);
            assert_eq!(
                terminal_semantics::reference_storage_byte_width(scalar).map(u64::from),
                Some(width.div_ceil(8))
            );
        } else {
            assert!(lowered.is_err(), "silently narrowed bool{width}");
        }
    }
}

#[test]
fn boolean_application_uses_its_own_specialized_width() {
    use super::super::context::SideTableContext;
    use prepared_source::side_table::{PreparedConstValue, encode_spec_const_value};
    use symbol_resolved_trees::side_table::IntrinsicDeclaration;
    use syntax_trees::item::{TypeParameter, TypeParameterKind};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let width = test_ident("Width");
    let binder = SymbolId::new(10).unwrap();
    let family = SymbolId::new(11).unwrap();
    let type_reference = syntax.type_references.insert_named(test_ident("u64"));
    let parameter = syntax.items.append_type_parameter(TypeParameter {
        name: width.clone(),
        kind: TypeParameterKind::Const { type_reference },
        bounds: Default::default(),
    });
    let dense = syntax.dense_index();
    let mut resolved = ResolvedSideTable::from_dense_index(&dense);
    resolved
        .parameter_symbols
        .push((width.source_span(), binder));
    resolved
        .intrinsics
        .push((family, IntrinsicDeclaration::Boolean));
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let argument = typed
        .type_pool
        .intern(TypeKind::GenericParam, binder.raw(), 0, 0);
    let result = typed
        .type_pool
        .intern_generic_instance(family.raw(), &[argument.raw()]);
    let byte = typed.type_pool.intern_const_u64(8);
    let mut prepared = PreparedSideTable::new();
    let [eight, wide] = [8, (1 << 32) + 8].map(|bits| {
        encode_spec_const_value(prepared.push_const_value(PreparedConstValue::Uint(bits)))
    });
    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    context.active_type_parameters = Some(HandleSpan::from_parts(parameter, 1));
    let machine = MachineId::new(1).unwrap();

    // The leading argument belongs to the enclosing specialization.
    for width in [byte.raw(), eight] {
        let lowered = context
            .lower_type(machine, result, &[wide, width])
            .unwrap()
            .unwrap();
        assert_eq!(
            lowered.scalar(),
            Some(semantic_vocabulary::ScalarType::Boolean)
        );
    }
    assert!(context.lower_type(machine, result, &[eight, wide]).is_err());
    assert!(context.lower_type(machine, result, &[]).is_err());
}

#[test]
fn checked_float_body_requires_exact_core_revision_and_executable_source() {
    use language_core::bundled_files::BundledFile;
    use language_core::float_operations::CheckedFloatMachine;
    use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;
    use source_symbol_table::source_inputs::SourceMap;
    use std::path::PathBuf;
    let expected = CheckedFloatMachine {
        file: BundledFile::CoreFloatOperations,
        machine: "FloatSoftware::multiply_then_add_f32",
    };
    let core_text = std::str::from_utf8(bundled_declarations::bytes(expected.file))
        .expect("bundled core float_operations source must be UTF-8");
    let core_path = expected.file.core_relative_path();

    let core_id = source_text::SourceId(0);
    let spoof_id = source_text::SourceId(1);
    let build_id = source_text::SourceId(2);
    let sources = SourceMap::from_files(vec![
        SourceFile {
            source_id: core_id,
            path: PathBuf::from("core").join(core_path).into_boxed_path(),
            package_root: std::path::Path::new("core").into(),
            package_identity: None,
            dependency_scope: DependencyScope::Product,
            origin: SourceOrigin::Toolchain,
            resolution_stratum: SourceResolutionStratum::Base,
            source: source_admission::SlabStr::from(core_text),
        },
        SourceFile {
            source_id: spoof_id,
            path: PathBuf::from("core").join(core_path).into_boxed_path(),
            package_root: std::path::Path::new("core").into(),
            package_identity: None,
            dependency_scope: DependencyScope::Product,
            origin: SourceOrigin::User,
            resolution_stratum: SourceResolutionStratum::Base,
            source: source_admission::SlabStr::from("machine add_f32() -> u64 { 0 }"),
        },
        SourceFile {
            source_id: build_id,
            path: PathBuf::from("core").join(core_path).into_boxed_path(),
            package_root: std::path::Path::new("core").into(),
            package_identity: None,
            dependency_scope: DependencyScope::Build,
            origin: SourceOrigin::Toolchain,
            resolution_stratum: SourceResolutionStratum::Base,
            source: source_admission::SlabStr::from(core_text),
        },
    ]);

    assert!(!checked_numeric_body(
        &sources,
        expected,
        core_id,
        build_id,
        expected.machine,
        false
    ));
    assert!(checked_numeric_body(
        &sources,
        expected,
        core_id,
        core_id,
        expected.machine,
        false
    ));
    assert!(!checked_numeric_body(
        &sources,
        expected,
        spoof_id,
        spoof_id,
        expected.machine,
        false
    ));
    assert!(!checked_numeric_body(
        &sources,
        expected,
        core_id,
        core_id,
        expected.machine,
        true
    ));
    assert!(!checked_numeric_body(
        &sources,
        expected,
        core_id,
        core_id,
        "different",
        false
    ));
}
