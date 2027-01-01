// Unit tests for declaration and signature lowering: lazy imported layouts, builtin atomics, multi-parameter generic borrows, trailing value parameters, overload call targets, and `ClosedCallEdges` CSR.

use super::*;
use crate::body::BorrowedReferent;
use crate::side_table_lowering::context::SideTableContext;
use crate::side_table_lowering::test_inputs::{
    SideTableBundle, bare_call, data_definition, expression_body, integer, make_fixed_array_type,
    make_identifier_in, make_local_data, make_named_type, make_reference_type,
    make_state_parameter, push_machine, push_parameters, push_single_field_data,
    push_single_signature_trait, push_statements,
};
use arena::HandleSpan;
use language_core::ReferenceAccess;
use prepared_source::side_table::{
    PreparedCallTarget, PreparedConstValue, PreparedSideTable, encode_spec_const_value,
    encode_spec_symbol,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use source_text::SourceId;
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    DataField, DataMember, DataVariant, StateParameterHandle, StateParameterNode, StateSignature,
    TypeAliasDefinition, TypeParameter, TypeParameterKind,
};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use typed_trees::side_table::{
    FixedArrayExtent, REFERENCE_ACCESS_MUTABLE, REFERENCE_ACCESS_SHARED, TypeId, TypeKind,
};

fn test_ident_in(name: &str, source_id: SourceId) -> Identifier {
    make_identifier_in(name, source_id, 0)
}

fn test_ident(name: &str) -> Identifier {
    test_ident_in(name, SourceId(1))
}

fn push_generated_parameters(
    syntax: &mut SyntaxTrees,
    parameters: &[(&str, TypeReferenceHandle)],
) -> HandleSpan<StateParameterHandle> {
    let handles: Vec<_> = parameters
        .iter()
        .map(|&(name, type_reference)| {
            syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: Identifier::generated(name),
                    type_reference,
                    ..Default::default()
                })
        })
        .collect();
    push_parameters(syntax, &handles)
}

fn push_generated_type_parameters(
    syntax: &mut SyntaxTrees,
    parameters: &[(&str, TypeParameterKind)],
) -> HandleSpan<TypeParameter> {
    let mut span = HandleSpan::empty();
    for (name, kind) in parameters {
        let handle = syntax.items.append_type_parameter(TypeParameter {
            name: Identifier::generated(name),
            kind: kind.clone(),
            bounds: Default::default(),
        });
        span = if span.is_empty() {
            HandleSpan::from_parts(handle, 1)
        } else {
            HandleSpan::from_parts(span.start(), (span.len() as u32) + 1)
        };
    }
    span
}

fn push_bare_machine(
    syntax: &mut SyntaxTrees,
    name: Identifier,
    type_parameters: HandleSpan<TypeParameter>,
    parameters: HandleSpan<StateParameterHandle>,
    return_type: TypeReferenceHandle,
    statements: HandleSpan<syntax_trees::statement::StatementHandle>,
) -> ItemHandle {
    push_machine(
        syntax,
        Machine {
            name,
            type_parameters,
            ..Default::default()
        },
        parameters,
        return_type,
        statements,
    )
}

#[test]
fn imported_layouts_follow_fields_and_first_use() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let field_type = syntax.type_references.insert_named(test_ident("Payload"));
    let primary = push_single_field_data(
        &mut syntax,
        test_ident("Packet"),
        test_ident("payload"),
        field_type,
    );
    let payload = syntax.push_root_item(Item::Data(data_definition(
        test_ident_in("Payload", SourceId(2)),
        HandleSpan::empty(),
    )));
    let extra = syntax.push_root_item(Item::Data(data_definition(
        test_ident_in("Extra", SourceId(2)),
        HandleSpan::empty(),
    )));

    let mut bundle = SideTableBundle::new(&syntax, 4);
    let primary_symbol = SymbolId::from_zero_based(1);
    let payload_symbol = SymbolId::from_zero_based(2);
    let extra_symbol = SymbolId::from_zero_based(3);
    bundle.bind_items(&[
        (primary, primary_symbol),
        (payload, payload_symbol),
        (extra, extra_symbol),
    ]);
    let payload_type = bundle.typed.type_pool.intern_data(payload_symbol.raw());
    let extra_type = bundle.typed.type_pool.intern_data(extra_symbol.raw());
    bundle.bind_type(field_type, payload_type);

    let mut context = bundle.context(&syntax);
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
            payload: HandleSpan::empty(),
            ..Default::default()
        }));
    let _succ_case = syntax
        .items
        .append_data_member(DataMember::Variant(DataVariant {
            name: test_ident("Succ"),
            payload: HandleSpan::from_parts(prev_field, 1),
            ..Default::default()
        }));
    let nat_item = syntax.push_root_item(Item::Data(data_definition(
        test_ident("Nat"),
        HandleSpan::from_parts(zero_case, 2),
    )));

    let atomic_ref = syntax
        .type_references
        .insert_named(test_ident("AtomicBool"));
    let cell_item = push_single_field_data(
        &mut syntax,
        test_ident("Cell"),
        test_ident("value"),
        atomic_ref,
    );

    let nat_ret_ref = syntax.type_references.insert_named(test_ident("Nat"));
    let lemma_item = push_bare_machine(
        &mut syntax,
        test_ident_in("zero", SourceId(2)),
        HandleSpan::empty(),
        HandleSpan::empty(),
        nat_ret_ref,
        HandleSpan::empty(),
    );

    let unit_ref = syntax.type_references.insert_named(test_ident("()"));
    let u32_ref = syntax.type_references.insert_named(test_ident("u32"));
    let unit_parameter = make_state_parameter(&mut syntax, "declaration", 0, unit_ref);
    let helper_parameters = push_parameters(&mut syntax, &[unit_parameter]);
    let literal_seven = integer(&mut syntax, 7);
    let helper_statements = expression_body(&mut syntax, literal_seven);
    let helper_item = push_bare_machine(
        &mut syntax,
        test_ident("helper"),
        HandleSpan::empty(),
        helper_parameters,
        u32_ref,
        helper_statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 8);
    let symbol_nat = SymbolId::from_zero_based(1);
    let symbol_cell = SymbolId::from_zero_based(2);
    let symbol_atomic = SymbolId::from_zero_based(3);
    let symbol_lemma = SymbolId::from_zero_based(4);
    let symbol_helper = SymbolId::from_zero_based(5);
    bundle.bind_items(&[
        (nat_item, symbol_nat),
        (cell_item, symbol_cell),
        (lemma_item, symbol_lemma),
        (helper_item, symbol_helper),
    ]);

    let natural_number_type = bundle
        .typed
        .type_pool
        .intern(TypeKind::Data, symbol_nat.raw(), 0, 0);
    let atomic_type = bundle
        .typed
        .type_pool
        .intern(TypeKind::Data, symbol_atomic.raw(), 0, 0);
    bundle.bind_types(&[
        (nat_ref, natural_number_type),
        (nat_ret_ref, natural_number_type),
        (atomic_ref, atomic_type),
        (unit_ref, TypeId::UNIT),
        (u32_ref, TypeId::U32),
    ]);
    bundle.bind_expression_type(literal_seven, TypeId::U32);

    let elaboration = bundle
        .lower(&syntax, None)
        .expect("should skip Nat lemma, preregister AtomicBool, and elide () parameter");
    assert_eq!(
        elaboration.module.machines.len(),
        1,
        "only runtime `helper` machine should be emitted (Nat lemma skipped)"
    );
}

#[test]
fn resolves_multi_param_generic_borrowed_formal_by_declared_ordinal() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // data Subject { x: u64; }
    let subject_field_type = syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let subject_item = push_single_field_data(
        &mut syntax,
        Identifier::generated("Subject"),
        Identifier::generated("x"),
        subject_field_type,
    );

    // data Counts { n: u32; }
    let counts_field_type = syntax
        .type_references
        .insert_named(Identifier::generated("u32"));
    let counts_item = push_single_field_data(
        &mut syntax,
        Identifier::generated("Counts"),
        Identifier::generated("n"),
        counts_field_type,
    );

    // machine visit<T, Visitor, Context>(value: @T, context: @mutable Context) {}
    let type_parameters = push_generated_type_parameters(
        &mut syntax,
        &[
            ("T", TypeParameterKind::Type),
            ("Visitor", TypeParameterKind::Type),
            ("Context", TypeParameterKind::Type),
        ],
    );
    let value_type_name = syntax
        .type_references
        .insert_named(Identifier::generated("T"));
    let value_type_reference =
        make_reference_type(&mut syntax, value_type_name, ReferenceAccess::Shared);
    let context_type_name = syntax
        .type_references
        .insert_named(Identifier::generated("Context"));
    let context_type_reference =
        make_reference_type(&mut syntax, context_type_name, ReferenceAccess::Mutable);
    let visit_parameters = push_generated_parameters(
        &mut syntax,
        &[
            ("value", value_type_reference),
            ("context", context_type_reference),
        ],
    );
    let visit_item = push_bare_machine(
        &mut syntax,
        Identifier::generated("visit"),
        type_parameters,
        visit_parameters,
        TypeReferenceHandle::invalid(),
        HandleSpan::empty(),
    );

    let mut bundle = SideTableBundle::new(&syntax, 8);
    let symbol_subject = SymbolId::from_zero_based(1);
    let symbol_counts = SymbolId::from_zero_based(2);
    let symbol_visit = SymbolId::from_zero_based(3);
    bundle.bind_items(&[
        (subject_item, symbol_subject),
        (counts_item, symbol_counts),
        (visit_item, symbol_visit),
    ]);

    let subject_type = bundle
        .typed
        .type_pool
        .intern(TypeKind::Data, symbol_subject.raw(), 0, 0);
    let counts_type = bundle
        .typed
        .type_pool
        .intern(TypeKind::Data, symbol_counts.raw(), 0, 0);
    // Mirror Stage 03: both `T` and `Context` have `data_second = 0` with distinct symbol ids.
    let generic_t = bundle
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, 100, 0, 0);
    let generic_context = bundle
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, 102, 0, 0);
    let shared_generic_t =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::Reference, generic_t.raw(), 0, 0);
    let mutable_generic_context =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::Reference, generic_context.raw(), 1, 0);
    bundle.bind_types(&[
        (subject_field_type, TypeId::U64),
        (counts_field_type, TypeId::U32),
        (value_type_name, generic_t),
        (value_type_reference, shared_generic_t),
        (context_type_name, generic_context),
        (context_type_reference, mutable_generic_context),
    ]);

    let specialization = bundle
        .prepared
        .register_specialization(
            symbol_visit.raw(),
            0,
            false,
            &[subject_type.raw(), 0x4123_4567, counts_type.raw()],
            0,
            0,
        )
        .expect("register specialization");

    let mut context = bundle.context(&syntax);
    let (signatures, _) = lower_declarations_and_signatures(
        &mut context,
        DeclarationLoweringOptions {
            entry_specialization: Some(specialization),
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
    assert_eq!(signature.borrowed[0].access, ReferenceAccess::Shared);
    assert_eq!(signature.borrowed[1].access, ReferenceAccess::Mutable);
}

#[test]
fn appends_runtime_value_type_parameter_as_trailing_formal() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // machine read_at<Index: u32>(limit: u64) -> u32 {}
    let index_type = syntax
        .type_references
        .insert_named(Identifier::generated("u32"));
    let limit_type = syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let return_type = syntax
        .type_references
        .insert_named(Identifier::generated("u32"));
    let type_parameters = push_generated_type_parameters(
        &mut syntax,
        &[(
            "Index",
            TypeParameterKind::Value {
                type_reference: index_type,
            },
        )],
    );
    let parameters = push_generated_parameters(&mut syntax, &[("limit", limit_type)]);
    let machine_item = push_bare_machine(
        &mut syntax,
        Identifier::generated("read_at"),
        type_parameters,
        parameters,
        return_type,
        HandleSpan::empty(),
    );

    let mut bundle = SideTableBundle::new(&syntax, 4);
    let symbol_read_at = SymbolId::from_zero_based(1);
    bundle.bind_item(machine_item, symbol_read_at);
    bundle.bind_types(&[
        (index_type, TypeId::U32),
        (limit_type, TypeId::U64),
        (return_type, TypeId::U32),
    ]);

    let specialization = bundle
        .prepared
        .register_specialization(symbol_read_at.raw(), 0, false, &[0x4123_4567], 0, 0)
        .expect("register specialization");

    let mut context = bundle.context(&syntax);
    let (signatures, _) = lower_declarations_and_signatures(
        &mut context,
        DeclarationLoweringOptions {
            entry_specialization: Some(specialization),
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
    // The typed call target takes precedence over the resolved overload group.
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let call_expression = syntax.expressions.insert(ExpressionNode::Call(
        syntax_trees::expression::CallRow::new(bare_call(
            ExpressionHandle::invalid(),
            Identifier::generated("add"),
            HandleSpan::empty(),
        )),
    ));
    let plain_expression = syntax.expressions.insert(ExpressionNode::Name {
        members: HandleSpan::empty(),
        application: None,
    });
    let mut bundle = SideTableBundle::new(&syntax, 16);
    let stage02_two_arg = SymbolId::from_zero_based(10);
    let stage03_three_arg = SymbolId::from_zero_based(11);
    bundle.bind_expression_symbol(call_expression, stage02_two_arg);
    bundle.bind_expression_symbol(plain_expression, stage02_two_arg);
    bundle.typed.record_call_target(
        bundle.dense_index.expression_slot(call_expression).unwrap(),
        stage03_three_arg.raw(),
    );
    let context = bundle.context(&syntax);

    let mut symbols = Vec::new();
    collect_machine_refs_in_expr(&context, call_expression, &mut symbols);
    assert_eq!(symbols, vec![stage03_three_arg.raw()]);
    assert!(!symbols.contains(&stage02_two_arg.raw()));

    // Negative twin: without a Stage 03 overload override, falls back to Stage 02 symbol.
    symbols.clear();
    collect_machine_refs_in_expr(&context, plain_expression, &mut symbols);
    assert_eq!(symbols, vec![stage02_two_arg.raw()]);
}

#[test]
fn build_prelude_does_not_publish_a_synthetic_service_boundary() {
    // Build::service lowers through prepare and describe_service. Importing
    // the request protocol must not invent a third callable.
    let mut build_syntax = SyntaxTrees::new(SourceId(1));
    let plan_item = build_syntax.push_root_item(Item::Data(data_definition(
        Identifier::generated("BuildPlan"),
        HandleSpan::empty(),
    )));
    let service_item = build_syntax.push_root_item(Item::Data(data_definition(
        Identifier::generated("BoundaryServiceReference"),
        HandleSpan::empty(),
    )));
    let plan_ref = build_syntax
        .type_references
        .insert_named(Identifier::generated("BuildPlan"));
    let builder_ref = make_reference_type(&mut build_syntax, plan_ref, ReferenceAccess::Shared);
    let prior_ref = build_syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let service_ref = build_syntax
        .type_references
        .insert_named(Identifier::generated("BoundaryServiceReference"));
    let parameters = push_generated_parameters(
        &mut build_syntax,
        &[
            ("builder", builder_ref),
            ("prior", prior_ref),
            ("service", service_ref),
        ],
    );
    let _trait_item = push_single_signature_trait(
        &mut build_syntax,
        Identifier::generated("BuildRequestOperations"),
        true,
        StateSignature {
            name: Identifier::generated("extend_reach"),
            parameters,
            return_type: prior_ref,
            ..Default::default()
        },
    );
    let _entry_machine = push_bare_machine(
        &mut build_syntax,
        Identifier::generated("build"),
        HandleSpan::empty(),
        HandleSpan::empty(),
        TypeReferenceHandle::invalid(),
        HandleSpan::empty(),
    );

    let mut bundle = SideTableBundle::new(&build_syntax, 8);
    let plan_symbol = SymbolId::from_zero_based(1);
    let service_symbol = SymbolId::from_zero_based(2);
    bundle.bind_items(&[(plan_item, plan_symbol), (service_item, service_symbol)]);

    let plan_type = bundle.typed.type_pool.intern_data(plan_symbol.raw());
    let builder_type = bundle
        .typed
        .type_pool
        .intern_reference(plan_type, REFERENCE_ACCESS_SHARED);
    let service_type = bundle.typed.type_pool.intern_data(service_symbol.raw());
    bundle.bind_types(&[
        (builder_ref, builder_type),
        (prior_ref, TypeId::U64),
        (service_ref, service_type),
    ]);

    let mut build_context = bundle.context(&build_syntax);
    let _ = lower_declarations_and_signatures(
        &mut build_context,
        DeclarationLoweringOptions::default(),
    )
    .expect("build prelude declarations must lower cleanly");
    assert!(build_context.boundary_for_name("Build::service").is_none());
    let request = build_context
        .boundary_for_name("BuildRequestOperations::extend_reach")
        .expect("the declared requirement remains available");
    assert!(
        build_context
            .boundary_for_application(request.get() as u32)
            .is_none(),
        "a coincidentally equal application identifier cannot select a host boundary"
    );
}

#[test]
fn borrowed_slice_parameters_record_slice_referent_and_exclude_owned_arrays() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    let element_ref = syntax
        .type_references
        .insert_named(Identifier::generated("u64"));
    let slice_ref = syntax.type_references.insert(TypeReferenceNode::Slice {
        element_type: element_ref,
    });
    let shared_slice_ref = make_reference_type(&mut syntax, slice_ref, ReferenceAccess::Shared);
    let mutable_slice_ref = make_reference_type(&mut syntax, slice_ref, ReferenceAccess::Mutable);
    let owned_array_ref =
        make_fixed_array_type(&mut syntax, element_ref, FixedArrayLength::Literal(2));

    let parameters = push_generated_parameters(
        &mut syntax,
        &[
            ("records", shared_slice_ref),
            ("scratch", mutable_slice_ref),
            ("owned", owned_array_ref),
        ],
    );
    let machine_item = push_bare_machine(
        &mut syntax,
        Identifier::generated("bound"),
        HandleSpan::empty(),
        parameters,
        TypeReferenceHandle::invalid(),
        HandleSpan::empty(),
    );

    let mut bundle = SideTableBundle::new(&syntax, 4);
    let symbol_bound = SymbolId::from_zero_based(1);
    bundle.bind_item(machine_item, symbol_bound);

    let slice_type = bundle.typed.type_pool.intern_slice(TypeId::U64);
    let shared_slice_type = bundle
        .typed
        .type_pool
        .intern_reference(slice_type, REFERENCE_ACCESS_SHARED);
    let mutable_slice_type = bundle
        .typed
        .type_pool
        .intern_reference(slice_type, REFERENCE_ACCESS_MUTABLE);
    let owned_array_type = bundle
        .typed
        .type_pool
        .intern_array(TypeId::U64, FixedArrayExtent::Literal(2))
        .expect("intern fixed array");
    bundle.bind_types(&[
        (shared_slice_ref, shared_slice_type),
        (mutable_slice_ref, mutable_slice_type),
        (owned_array_ref, owned_array_type),
    ]);

    let specialization = bundle
        .prepared
        .register_monomorphic_specialization(symbol_bound.raw(), 0, false, 0, 0)
        .expect("register specialization");

    let mut context = bundle.context(&syntax);
    let (signatures, _) = lower_declarations_and_signatures(
        &mut context,
        DeclarationLoweringOptions {
            entry_specialization: Some(specialization),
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
    assert_eq!(signature.borrowed[0].access, ReferenceAccess::Shared);
    assert_eq!(signature.borrowed[0].referent, BorrowedReferent::Slice);
    assert_eq!(signature.borrowed[1].position, 1);
    assert_eq!(signature.borrowed[1].access, ReferenceAccess::Mutable);
    assert_eq!(signature.borrowed[1].referent, BorrowedReferent::Slice);
}

#[test]
fn imported_entry_machine_does_not_prune_primary_source_machines_without_main() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Primary user file (SourceId(1)) has only `write_past_top` (no `main`/`entry`).
    let user_item = push_bare_machine(
        &mut syntax,
        test_ident_in("write_past_top", SourceId(1)),
        HandleSpan::empty(),
        HandleSpan::empty(),
        TypeReferenceHandle::invalid(),
        HandleSpan::empty(),
    );
    // Imported/toolchain file (SourceId(2)) has a machine named `entry`.
    let imported_item = push_bare_machine(
        &mut syntax,
        test_ident_in("entry", SourceId(2)),
        HandleSpan::empty(),
        HandleSpan::empty(),
        TypeReferenceHandle::invalid(),
        HandleSpan::empty(),
    );

    let mut bundle = SideTableBundle::new(&syntax, 4);
    let symbol_user = SymbolId::from_zero_based(1);
    let symbol_imported = SymbolId::from_zero_based(2);
    bundle.bind_items(&[(user_item, symbol_user), (imported_item, symbol_imported)]);
    bundle
        .prepared
        .register_monomorphic_specialization(symbol_user.raw(), 0, false, 0, 0)
        .expect("register user spec");
    bundle
        .prepared
        .register_monomorphic_specialization(symbol_imported.raw(), 0, false, 0, 0)
        .expect("register imported spec");

    let mut context = bundle.context(&syntax);
    let (signatures, _) =
        lower_declarations_and_signatures(&mut context, DeclarationLoweringOptions::default())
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

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let carrier = make_named_type(&mut syntax, "Pair");
    let left_parameter = make_state_parameter(&mut syntax, "left", 0, carrier);
    let right_parameter = make_state_parameter(&mut syntax, "right", 0, carrier);
    let parameters = push_parameters(&mut syntax, &[left_parameter, right_parameter]);
    let state = syntax.items.insert_state(&State {
        name: test_ident("entry"),
        parameters,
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
    let bundle = SideTableBundle::new(&syntax, 0);
    let mut context = bundle.context(&syntax);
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
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let items = ["apply", "first", "second", "unused", "target"].map(|name| {
        syntax.push_root_item(Item::Machine(Machine {
            name: test_ident(name),
            ..Default::default()
        }))
    });
    let bundle = SideTableBundle::new(&syntax, items.len() + 1);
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
        let mut context = SideTableContext::new(
            &syntax,
            &bundle.dense_index,
            &bundle.resolved,
            &bundle.typed,
            &prepared,
        );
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
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Only local variables mention `AtomicU32` and `[AtomicBool; 2]`; no data
    // declaration or machine signature mentions any atomic cell type.
    let atomic_u32_ref = syntax.type_references.insert_named(test_ident("AtomicU32"));
    let atomic_bool_ref = syntax
        .type_references
        .insert_named(test_ident("AtomicBool"));
    let atomic_bool_array_ref =
        make_fixed_array_type(&mut syntax, atomic_bool_ref, FixedArrayLength::Literal(2));

    let cell_statement = make_local_data(
        &mut syntax,
        "cell",
        0,
        atomic_u32_ref,
        ExpressionHandle::invalid(),
        true,
    );
    let flags_statement = make_local_data(
        &mut syntax,
        "flags",
        0,
        atomic_bool_array_ref,
        ExpressionHandle::invalid(),
        true,
    );
    let statements = push_statements(&mut syntax, &[cell_statement, flags_statement]);
    let entry_item = push_bare_machine(
        &mut syntax,
        test_ident("entry"),
        HandleSpan::empty(),
        HandleSpan::empty(),
        TypeReferenceHandle::invalid(),
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 6);
    let symbol_entry = SymbolId::from_zero_based(1);
    let symbol_atomic_u32 = SymbolId::from_zero_based(2);
    let symbol_atomic_bool = SymbolId::from_zero_based(3);
    bundle.bind_item(entry_item, symbol_entry);

    let atomic_u32_type =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::Data, symbol_atomic_u32.raw(), 0, 0);
    let atomic_bool_type =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::Data, symbol_atomic_bool.raw(), 0, 0);
    let atomic_bool_array_type = bundle
        .typed
        .type_pool
        .intern_array(atomic_bool_type, FixedArrayExtent::Literal(2))
        .unwrap();
    bundle.bind_types(&[
        (atomic_u32_ref, atomic_u32_type),
        (atomic_bool_ref, atomic_bool_type),
        (atomic_bool_array_ref, atomic_bool_array_type),
    ]);

    let elaboration = bundle
        .lower(&syntax, None)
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
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // User `data AtomicU32 { value: u32 }` and `type AtomicI64 = u64`.
    let u32_field_ref = syntax.type_references.insert_named(test_ident("u32"));
    let user_data_item = push_single_field_data(
        &mut syntax,
        test_ident("AtomicU32"),
        test_ident("value"),
        u32_field_ref,
    );

    let u64_expansion_ref = syntax.type_references.insert_named(test_ident("u64"));
    let user_alias_item = syntax.push_root_item(Item::TypeAlias(TypeAliasDefinition {
        name: test_ident("AtomicI64"),
        is_public: true,
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        authored_expansion: u64_expansion_ref,
        expansion: u64_expansion_ref,
        asserted_multiplicity: None,
    }));

    // Locals referencing the user data `AtomicU32`, the user alias `AtomicI64`,
    // and the genuine builtin `AtomicU32` (no user item).
    let user_data_ref = syntax.type_references.insert_named(test_ident("AtomicU32"));
    let user_alias_ref = syntax.type_references.insert_named(test_ident("AtomicI64"));
    let builtin_atomic_ref = syntax.type_references.insert_named(test_ident("AtomicU32"));

    let statement_user_data = make_local_data(
        &mut syntax,
        "user_record",
        0,
        user_data_ref,
        ExpressionHandle::invalid(),
        true,
    );
    let statement_user_alias = make_local_data(
        &mut syntax,
        "user_alias",
        0,
        user_alias_ref,
        ExpressionHandle::invalid(),
        true,
    );
    let statement_builtin = make_local_data(
        &mut syntax,
        "builtin_cell",
        0,
        builtin_atomic_ref,
        ExpressionHandle::invalid(),
        true,
    );
    let statements = push_statements(
        &mut syntax,
        &[statement_user_data, statement_user_alias, statement_builtin],
    );
    let entry_item = push_bare_machine(
        &mut syntax,
        test_ident("entry"),
        HandleSpan::empty(),
        HandleSpan::empty(),
        TypeReferenceHandle::invalid(),
        statements,
    );

    let mut bundle = SideTableBundle::new(&syntax, 8);
    let symbol_user_data = SymbolId::from_zero_based(1);
    let symbol_user_alias = SymbolId::from_zero_based(2);
    let symbol_builtin_atomic = SymbolId::from_zero_based(3);
    let symbol_entry = SymbolId::from_zero_based(4);
    bundle.bind_items(&[
        (user_data_item, symbol_user_data),
        (user_alias_item, symbol_user_alias),
        (entry_item, symbol_entry),
    ]);

    let user_data_type =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::Data, symbol_user_data.raw(), 0, 0);
    let user_alias_type =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::Data, symbol_user_alias.raw(), 0, 0);
    let builtin_atomic_type =
        bundle
            .typed
            .type_pool
            .intern(TypeKind::Data, symbol_builtin_atomic.raw(), 0, 0);
    bundle.bind_types(&[
        (u32_field_ref, TypeId::U32),
        (u64_expansion_ref, TypeId::U64),
        (user_data_ref, user_data_type),
        (user_alias_ref, user_alias_type),
        (builtin_atomic_ref, builtin_atomic_type),
    ]);

    let mut context = bundle.context(&syntax);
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
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
            crate::body::Qualification::NONE,
        )),
        "user type alias AtomicI64 must expand to u64"
    );
}

#[test]
fn sized_booleans_cannot_lose_their_width_in_scalar_lowering() {
    let syntax = SyntaxTrees::new(SourceId(1));
    let mut bundle = SideTableBundle::new(&syntax, 0);
    let flags = [1, 7, 8, 9, 24, (1 << 32) + 8, u64::MAX]
        .map(|width| (width, bundle.typed.type_pool.intern_boolean(width).unwrap()));
    let mut context = bundle.context(&syntax);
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
            let ScalarType::BooleanBits(stored) = scalar else {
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
    let mut bundle = SideTableBundle::new(&syntax, 0);
    bundle
        .resolved
        .parameter_symbols
        .push((width.source_span(), binder));
    bundle
        .resolved
        .intrinsics
        .push((family, IntrinsicDeclaration::Boolean));
    let argument = bundle
        .typed
        .type_pool
        .intern(TypeKind::GenericParam, binder.raw(), 0, 0);
    let result = bundle
        .typed
        .type_pool
        .intern_generic_instance(family.raw(), &[argument.raw()]);
    let byte = bundle.typed.type_pool.intern_const_u64(8);
    let [eight, wide] = [8, (1 << 32) + 8].map(|bits| {
        encode_spec_const_value(
            bundle
                .prepared
                .push_const_value(PreparedConstValue::Uint(bits)),
        )
    });
    let mut context = bundle.context(&syntax);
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
            Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE
            ))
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

    let make_source = |source_id, dependency_scope, origin, text| SourceFile {
        source_id,
        path: PathBuf::from("core").join(core_path).into_boxed_path(),
        package_root: std::path::Path::new("core").into(),
        package_identity: None,
        dependency_scope,
        origin,
        resolution_stratum: SourceResolutionStratum::Base,
        source: source_admission::SlabStr::from(text),
    };
    let core_id = SourceId(0);
    let spoof_id = SourceId(1);
    let build_id = SourceId(2);
    let sources = SourceMap::from_files(vec![
        make_source(
            core_id,
            DependencyScope::Product,
            SourceOrigin::Toolchain,
            core_text,
        ),
        make_source(
            spoof_id,
            DependencyScope::Product,
            SourceOrigin::User,
            "machine add_f32() -> u64 { 0 }",
        ),
        make_source(
            build_id,
            DependencyScope::Build,
            SourceOrigin::Toolchain,
            core_text,
        ),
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

#[test]
fn unreachable_machine_does_not_perturb_live_generic_specialization_order() {
    use crate::side_table_lowering::test_inputs::{
        make_binary, make_call_with_arguments, make_name_expression,
    };

    let build_and_lower = |include_dead_caller: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(0));

        // Unreachable earlier monomorphic machine in imported source (SourceId(1))
        // that calls `generic_second::<u64>` before `entry` discovers `generic_first::<u64>`.
        let dead_ret = make_named_type(&mut syntax, "u64");
        let dead_arg = integer(&mut syntax, 1);
        let dead_callee = make_name_expression(&mut syntax, &["generic_second"]);
        let dead_call = make_call_with_arguments(
            &mut syntax,
            dead_callee,
            make_identifier_in("generic_second", SourceId(1), 25),
            &[dead_arg],
        );
        let dead_body = expression_body(&mut syntax, dead_call);
        let dead_item = push_bare_machine(
            &mut syntax,
            make_identifier_in("dead_earlier", SourceId(1), 10),
            HandleSpan::empty(),
            HandleSpan::empty(),
            dead_ret,
            dead_body,
        );

        let first_tparams =
            push_generated_type_parameters(&mut syntax, &[("T", TypeParameterKind::Type)]);
        let first_param_ty = make_named_type(&mut syntax, "T");
        let first_params = push_generated_parameters(&mut syntax, &[("value", first_param_ty)]);
        let first_ret = make_named_type(&mut syntax, "u64");
        let first_lit = integer(&mut syntax, 11);
        let first_body = expression_body(&mut syntax, first_lit);
        let first_item = push_bare_machine(
            &mut syntax,
            make_identifier_in("generic_first", SourceId(1), 50),
            first_tparams,
            first_params,
            first_ret,
            first_body,
        );

        let second_tparams =
            push_generated_type_parameters(&mut syntax, &[("T", TypeParameterKind::Type)]);
        let second_param_ty = make_named_type(&mut syntax, "T");
        let second_params = push_generated_parameters(&mut syntax, &[("value", second_param_ty)]);
        let second_ret = make_named_type(&mut syntax, "u64");
        let second_lit = integer(&mut syntax, 22);
        let second_body = expression_body(&mut syntax, second_lit);
        let second_item = push_bare_machine(
            &mut syntax,
            make_identifier_in("generic_second", SourceId(1), 100),
            second_tparams,
            second_params,
            second_ret,
            second_body,
        );

        // Live entry machine in primary source (SourceId(0)) calling
        // `generic_first::<u64>` then `generic_second::<u64>`.
        let entry_ret = make_named_type(&mut syntax, "u64");
        let arg_one = integer(&mut syntax, 1);
        let callee_first = make_name_expression(&mut syntax, &["generic_first"]);
        let call_first = make_call_with_arguments(
            &mut syntax,
            callee_first,
            make_identifier_in("generic_first", SourceId(0), 210),
            &[arg_one],
        );
        let arg_two = integer(&mut syntax, 2);
        let callee_second = make_name_expression(&mut syntax, &["generic_second"]);
        let call_second = make_call_with_arguments(
            &mut syntax,
            callee_second,
            make_identifier_in("generic_second", SourceId(0), 230),
            &[arg_two],
        );
        let sum_expr = make_binary(&mut syntax, BinaryOperator::Add, call_first, call_second);
        let entry_body = expression_body(&mut syntax, sum_expr);
        let entry_item = push_bare_machine(
            &mut syntax,
            make_identifier_in("entry", SourceId(0), 200),
            HandleSpan::empty(),
            HandleSpan::empty(),
            entry_ret,
            entry_body,
        );

        let dead_sym = SymbolId::new(1).expect("dead sym");
        let first_sym = SymbolId::new(2).expect("first sym");
        let second_sym = SymbolId::new(3).expect("second sym");
        let entry_sym = SymbolId::new(4).expect("entry sym");
        let first_t_sym = SymbolId::new(5).expect("first T sym");
        let second_t_sym = SymbolId::new(6).expect("second T sym");

        let mut bundle = SideTableBundle::new(&syntax, 8);
        bundle.bind_items(&[
            (dead_item, dead_sym),
            (first_item, first_sym),
            (second_item, second_sym),
            (entry_item, entry_sym),
        ]);
        bundle.bind_expression_symbol(dead_call, second_sym);
        bundle.bind_expression_symbol(call_first, first_sym);
        bundle.bind_expression_symbol(call_second, second_sym);

        let first_t_ty =
            bundle
                .typed
                .type_pool
                .intern(TypeKind::GenericParam, first_t_sym.raw(), 0, 0);
        let second_t_ty =
            bundle
                .typed
                .type_pool
                .intern(TypeKind::GenericParam, second_t_sym.raw(), 0, 0);

        bundle.bind_types(&[
            (dead_ret, TypeId::U64),
            (first_param_ty, first_t_ty),
            (first_ret, TypeId::U64),
            (second_param_ty, second_t_ty),
            (second_ret, TypeId::U64),
            (entry_ret, TypeId::U64),
        ]);
        bundle.bind_expression_types(&[
            (dead_arg, TypeId::U64),
            (dead_call, TypeId::U64),
            (first_lit, TypeId::U64),
            (second_lit, TypeId::U64),
            (arg_one, TypeId::U64),
            (call_first, TypeId::U64),
            (arg_two, TypeId::U64),
            (call_second, TypeId::U64),
            (sum_expr, TypeId::U64),
        ]);

        let dead_spec = if include_dead_caller {
            bundle.register_monomorphic(dead_sym)
        } else {
            bundle.resolved.deferred_body_symbols.push(dead_sym);
            None
        };
        let entry_spec = bundle
            .register_monomorphic(entry_sym)
            .expect("entry monomorphic spec");

        let first_decl_slot = bundle
            .dense_index
            .item_slot(first_item)
            .expect("first slot");
        let second_decl_slot = bundle
            .dense_index
            .item_slot(second_item)
            .expect("second slot");

        // Simulate Stage 04 discovery order: when `dead_earlier` is eagerly prepared,
        // it registers `generic_second::<u64>` before `entry` registers `generic_first::<u64>`.
        let (first_spec, second_spec) = if include_dead_caller {
            let second_spec = bundle
                .prepared
                .register_specialization(
                    second_sym.raw(),
                    second_decl_slot,
                    false,
                    &[TypeId::U64.raw()],
                    0,
                    0,
                )
                .expect("second spec");
            let first_spec = bundle
                .prepared
                .register_specialization(
                    first_sym.raw(),
                    first_decl_slot,
                    false,
                    &[TypeId::U64.raw()],
                    0,
                    0,
                )
                .expect("first spec");
            assert!(
                second_spec.zero_based_index() < first_spec.zero_based_index(),
                "test setup must register second_spec ahead of first_spec when dead caller is present"
            );
            (first_spec, second_spec)
        } else {
            let first_spec = bundle
                .prepared
                .register_specialization(
                    first_sym.raw(),
                    first_decl_slot,
                    false,
                    &[TypeId::U64.raw()],
                    0,
                    0,
                )
                .expect("first spec");
            let second_spec = bundle
                .prepared
                .register_specialization(
                    second_sym.raw(),
                    second_decl_slot,
                    false,
                    &[TypeId::U64.raw()],
                    0,
                    0,
                )
                .expect("second spec");
            assert!(
                first_spec.zero_based_index() < second_spec.zero_based_index(),
                "test setup must register first_spec ahead of second_spec when dead caller is deferred"
            );
            (first_spec, second_spec)
        };

        if let Some(dead_spec) = dead_spec {
            let dead_call_slot = bundle
                .dense_index
                .expression_slot(dead_call)
                .expect("dead call slot");
            bundle.prepared.specs[dead_spec.zero_based_index()].body_expression_base =
                dead_call_slot;
            bundle.prepared.specs[dead_spec.zero_based_index()].body_expression_count = 1;
            bundle.prepared.record_closed_call(
                dead_spec,
                0,
                PreparedCallTarget::Machine {
                    spec_id: second_spec,
                },
            );
        }

        let first_call_slot = bundle
            .dense_index
            .expression_slot(call_first)
            .expect("first call slot");
        let second_call_slot = bundle
            .dense_index
            .expression_slot(call_second)
            .expect("second call slot");
        let entry_base = first_call_slot.min(second_call_slot);
        let entry_end = first_call_slot.max(second_call_slot) + 1;
        bundle.prepared.specs[entry_spec.zero_based_index()].body_expression_base = entry_base;
        bundle.prepared.specs[entry_spec.zero_based_index()].body_expression_count =
            entry_end - entry_base;
        bundle.prepared.record_closed_call(
            entry_spec,
            first_call_slot - entry_base,
            PreparedCallTarget::Machine {
                spec_id: first_spec,
            },
        );
        bundle.prepared.record_closed_call(
            entry_spec,
            second_call_slot - entry_base,
            PreparedCallTarget::Machine {
                spec_id: second_spec,
            },
        );

        let compilation = bundle
            .lower_compilation(
                &syntax,
                Some(entry_spec),
                super::super::SideTableLoweringRequest::default(),
            )
            .expect("lowering should succeed");
        let first_machine = compilation
            .extra_roots
            .machine_for_spec_index(first_spec.zero_based_index());
        let second_machine = compilation
            .extra_roots
            .machine_for_spec_index(second_spec.zero_based_index());
        let dead_machine = dead_spec.and_then(|spec| {
            compilation
                .extra_roots
                .machine_for_spec_index(spec.zero_based_index())
        });
        (
            compilation.elaboration.module,
            first_machine,
            second_machine,
            dead_machine,
        )
    };

    let (cold_module, cold_first, cold_second, cold_dead) = build_and_lower(true);
    let (deferred_module, deferred_first, deferred_second, deferred_dead) = build_and_lower(false);

    // Negative check: unreachable dead caller must stay unlowered in both modes.
    assert_eq!(cold_dead, None, "unreachable caller must not be lowered");
    assert_eq!(deferred_dead, None);
    assert_eq!(cold_module.machines.len(), 3);
    assert_eq!(deferred_module.machines.len(), 3);

    // Positive check: live generic specializations receive identical canonical
    // MachineIds (`entry -> generic_first -> generic_second`) and identical modules.
    assert_eq!(cold_first, Some(MachineId::new(2).expect("machine 2")));
    assert_eq!(cold_second, Some(MachineId::new(3).expect("machine 3")));
    assert_eq!(deferred_first, cold_first);
    assert_eq!(deferred_second, cold_second);
    assert_eq!(cold_module, deferred_module);
}

#[test]
fn parallel_stage05a_body_lowering_matches_single_worker_bit_for_bit() {
    use crate::side_table_lowering::test_inputs::{
        make_binary, make_call_with_arguments, make_name_expression,
    };

    let mut syntax = SyntaxTrees::new(SourceId(0));
    let helper_count = 40usize;
    let mut helper_items = Vec::with_capacity(helper_count);
    let mut type_bindings = Vec::new();
    let mut expr_bindings = Vec::new();
    for idx in 0..helper_count {
        let param_ty = make_named_type(&mut syntax, "u64");
        let ret_ty = make_named_type(&mut syntax, "u64");
        let params = push_generated_parameters(&mut syntax, &[("input", param_ty)]);
        let arg_expr = make_name_expression(&mut syntax, &["input"]);
        let lit_expr = integer(&mut syntax, (idx as i64) + 1);
        let sum_expr = make_binary(&mut syntax, BinaryOperator::Add, arg_expr, lit_expr);
        let body = expression_body(&mut syntax, sum_expr);
        let item = push_bare_machine(
            &mut syntax,
            make_identifier_in(&format!("helper_{idx}"), SourceId(0), idx * 10 + 1),
            HandleSpan::empty(),
            params,
            ret_ty,
            body,
        );
        type_bindings.push((param_ty, TypeId::U64));
        type_bindings.push((ret_ty, TypeId::U64));
        expr_bindings.push((arg_expr, TypeId::U64));
        expr_bindings.push((lit_expr, TypeId::U64));
        expr_bindings.push((sum_expr, TypeId::U64));
        helper_items.push(item);
    }

    let entry_ret = make_named_type(&mut syntax, "u64");
    type_bindings.push((entry_ret, TypeId::U64));
    let mut entry_calls = Vec::with_capacity(helper_count);
    let mut acc_expr = integer(&mut syntax, 0);
    expr_bindings.push((acc_expr, TypeId::U64));
    for idx in 0..helper_count {
        let helper_name = format!("helper_{idx}");
        let callee_expr = make_name_expression(&mut syntax, &[&helper_name]);
        let call_expr = make_call_with_arguments(
            &mut syntax,
            callee_expr,
            make_identifier_in(&helper_name, SourceId(0), 1000 + idx * 10),
            &[acc_expr],
        );
        expr_bindings.push((call_expr, TypeId::U64));
        entry_calls.push((callee_expr, call_expr));
        acc_expr = call_expr;
    }
    let entry_body = expression_body(&mut syntax, acc_expr);
    let entry_item = push_bare_machine(
        &mut syntax,
        make_identifier_in("entry", SourceId(0), 5000),
        HandleSpan::empty(),
        HandleSpan::empty(),
        entry_ret,
        entry_body,
    );

    let mut bundle = SideTableBundle::new(&syntax, helper_count + 4);
    let entry_sym = SymbolId::new(1).expect("entry sym");
    bundle.bind_item(entry_item, entry_sym);
    for (idx, &item) in helper_items.iter().enumerate() {
        let sym = SymbolId::new((idx as u32) + 2).expect("helper sym");
        bundle.bind_item(item, sym);
        let _ = bundle.register_monomorphic(sym);
    }
    let entry_spec = bundle
        .register_monomorphic(entry_sym)
        .expect("entry monomorphic spec");
    bundle.bind_types(&type_bindings);
    bundle.bind_expression_types(&expr_bindings);
    for (idx, &(callee_expr, call_expr)) in entry_calls.iter().enumerate() {
        let target_sym = SymbolId::new((idx as u32) + 2).expect("target sym");
        bundle.bind_expression_symbol(callee_expr, target_sym);
        bundle.bind_expression_symbol(call_expr, target_sym);
    }

    let serial = worker_budget::ExecutionBudget::with_workers(1)
        .expect("single worker budget")
        .run(|| {
            bundle
                .lower_compilation(
                    &syntax,
                    Some(entry_spec),
                    super::super::SideTableLoweringRequest::default(),
                )
                .expect("1w lowering succeeds")
        });
    let parallel = worker_budget::ExecutionBudget::with_workers(16)
        .expect("sixteen worker budget")
        .run(|| {
            bundle
                .lower_compilation(
                    &syntax,
                    Some(entry_spec),
                    super::super::SideTableLoweringRequest::default(),
                )
                .expect("16w lowering succeeds")
        });

    assert_eq!(serial.elaboration.module.machines.len(), helper_count + 1);
    assert_eq!(serial.elaboration.module, parallel.elaboration.module);
    assert_eq!(
        serial.elaboration.tables.machines.len(),
        parallel.elaboration.tables.machines.len()
    );
}
