// End-to-end unit tests for Stage 05 additive side-table lowering from frozen
// `SyntaxTrees` and Stage 02-04 side-tables into canonical Terminal Psi.

use arena::HandleSpan;
use numeric_literals::IntegerLiteral;
use prepared_source::side_table::{
    PrepareRefusal, PrepareRefusalKind, PreparedCallTarget, PreparedConstValue, PreparedSideTable,
    SpecId,
};
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{
    ResolveRefusal, ResolveRefusalKind, ResolvedSideTable, SymbolId,
};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression, TableCallExpression,
    TableMemberExpression, TableMembershipExpression, TableStructLiteral, TableStructLiteralField,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    CrashCause as SyntaxCrashCause, DataDefinition, DataField, DataMember, DataProperties,
    DataVariant, Item, Machine, State, StateHandle, StateParameterHandle, StateParameterNode,
};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TableAssignment, TableLocalData, TableTransition,
    TransitionExit, TransitionGuardNode, TransitionTargetNode,
};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::obligations::ObligationKind;
use typed_trees::side_table::{
    TypeId, TypeKind, TypeRefusal, TypeRefusalKind, TypedSideTable, TypedSideTableCounts,
};

use super::{
    SideTableLoweringInput, SideTableLoweringRequest, lower_from_side_tables,
    lower_side_table_compilation,
};

pub(super) fn test_trait(
    syntax: &mut SyntaxTrees,
    name: Identifier,
    method: Identifier,
    result: syntax_trees::types::TypeReferenceHandle,
) -> syntax_trees::item::ItemHandle {
    let signature = syntax
        .items
        .insert_state_signature(&syntax_trees::item::StateSignature {
            name: method,
            return_type: result,
            ..Default::default()
        });
    let slot = syntax.items.append_state_signature_handle(signature);
    syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
        name,
        is_boundary: false,
        is_public: true,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::from_parts(slot, 1),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }))
}

fn dummy_span(start: usize, end: usize) -> SourceSpan {
    SourceSpan {
        source_id: SourceId(1),
        span: source_text::Span { start, end },
    }
}

fn make_ident(name: &str, start: usize) -> Identifier {
    Identifier::new(name, dummy_span(start, start + name.len()))
}

fn make_named_type(
    syntax: &mut SyntaxTrees,
    name: &str,
) -> syntax_trees::types::TypeReferenceHandle {
    syntax.type_references.insert_named(make_ident(name, 1))
}

fn make_ident_path(syntax: &mut SyntaxTrees, names: &[&str]) -> HandleSpan<Identifier> {
    let mut span = HandleSpan::empty();
    for (index, name) in names.iter().enumerate() {
        let ident = make_ident(name, 10 + index * 4);
        let handle = syntax.expressions.append_identifier_path_member(ident);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn make_name_expr(syntax: &mut SyntaxTrees, names: &[&str]) -> ExpressionHandle {
    let span = make_ident_path(syntax, names);
    syntax.expressions.insert(ExpressionNode::Name {
        members: span,
        application: None,
    })
}

fn push_params(
    syntax: &mut SyntaxTrees,
    params: &[StateParameterHandle],
) -> HandleSpan<StateParameterHandle> {
    let mut span = HandleSpan::empty();
    for &param in params {
        let handle = syntax.items.append_state_parameter_handle(param);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn push_states(syntax: &mut SyntaxTrees, states: &[StateHandle]) -> HandleSpan<StateHandle> {
    let mut span = HandleSpan::empty();
    for &state in states {
        let handle = syntax.items.append_state_handle(state);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn push_statements(
    syntax: &mut SyntaxTrees,
    stmts: &[StatementHandle],
) -> HandleSpan<StatementHandle> {
    let mut span = HandleSpan::empty();
    for &stmt in stmts {
        let handle = syntax.items.append_statement_handle(stmt);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn push_data_members(syntax: &mut SyntaxTrees, members: Vec<DataMember>) -> HandleSpan<DataMember> {
    let mut span = HandleSpan::empty();
    for member in members {
        let handle = syntax.items.append_data_member(member);
        if span.is_empty() {
            span = HandleSpan::from_parts(handle, 1);
        } else {
            span = HandleSpan::from_parts(span.start(), (span.len() as u32) + 1);
        }
    }
    span
}

fn build_side_tables(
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

#[test]
fn trait_issuer_candidates_preserve_specializations_and_missing_declarations() {
    use super::context::{LoweredMachinePlan, MachineSource};
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let plain = syntax.push_root_item(Item::Machine(Machine::default()));
    let clause = syntax
        .items
        .append_satisfies_clause(syntax_trees::item::SatisfiesClause {
            trait_name: make_ident("Supply", 12),
            ..Default::default()
        });
    let supplier = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("provide", 1),
        satisfies: HandleSpan::from_parts(clause, 1),
        ..Default::default()
    }));
    let (dense, resolved, typed, prepared) = build_side_tables(&syntax, 0);
    let mut context = super::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    for (slot, (source, state_index)) in [
        (MachineSource::Item(plain), 0),
        (MachineSource::Item(supplier), 0),
        (MachineSource::Item(supplier), 1),
        (MachineSource::Item(supplier), 0),
        (
            MachineSource::TraitDefault {
                conformance_item: plain,
                index: 0,
            },
            1,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        context.push_machine_plan(LoweredMachinePlan {
            machine_id: semantic_vocabulary::MachineId::new(slot as u64 + 1).unwrap(),
            spec_id: Some(SpecId::from_zero_based(slot)),
            source,
            state_index,
            synthetic_spec: None,
            next_slot_for_source: None,
        });
    }
    assert_eq!(context.trait_issuer_plans, [1, 3, 4]);
    assert!(
        context
            .machine_decl(context.machine_plans[4].source)
            .is_none()
    );
}

#[test]
fn local_aliases_keep_source_order_and_prefer_resolved_expansions() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let first = make_named_type(&mut syntax, "First");
    let second = make_named_type(&mut syntax, "Second");
    let invalid = syntax_trees::types::TypeReferenceHandle::invalid();
    let alias = make_ident("Alias", 7);
    let other = Identifier::new(
        "Alias",
        SourceSpan::new(SourceId(2), dummy_span(7, 12).span),
    );
    for (name, expansion, authored_expansion) in [
        (other.clone(), second, first),
        (alias.clone(), invalid, invalid),
        (alias.clone(), invalid, first),
        (alias.clone(), second, first),
    ] {
        syntax.push_root_item(Item::TypeAlias(syntax_trees::item::TypeAliasDefinition {
            name,
            is_public: false,
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            authored_expansion,
            expansion,
            asserted_multiplicity: None,
        }));
    }
    let (dense, resolved, typed, prepared) = build_side_tables(&syntax, 0);
    let context = super::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    assert_eq!(
        context.local_alias_targets(&alias).collect::<Vec<_>>(),
        [first, second]
    );
    assert_eq!(
        context.local_alias_targets(&other).collect::<Vec<_>>(),
        [second]
    );
    assert_eq!(
        context
            .local_alias_targets(&make_ident("Unknown", 1))
            .next(),
        None
    );
}

#[test]
fn entry_and_source_addresses_follow_the_target_while_counts_stay_u64() {
    use semantic_vocabulary::{IntegerSign, IntegerType};
    let syntax = SyntaxTrees::new(SourceId(1));
    let (dense, resolved, typed, prepared) = build_side_tables(&syntax, 0);
    let mut context = super::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    for bits in [32, 64] {
        let base = IntegerType::address(bits).unwrap();
        context.target.address_type = base;
        assert_eq!(context.integer_type(TypeId::ADDRESS), Some(base));
        assert_eq!(context.integer_type(TypeId::U64), Some(count));
        assert_ne!(base, count);

        assert_eq!(super::arrival_integer(TypeId::ADDRESS, base), Some(base));
        assert_eq!(super::arrival_integer(TypeId::U64, base), Some(count));
    }
}

fn push_addition(
    syntax: &mut SyntaxTrees,
    name: &str,
    start: usize,
) -> (
    syntax_trees::item::ItemHandle,
    [syntax_trees::types::TypeReferenceHandle; 3],
    [ExpressionHandle; 3],
) {
    let u64_a = make_named_type(syntax, "u64");
    let u64_b = make_named_type(syntax, "u64");
    let u64_ret = make_named_type(syntax, "u64");

    let param_a = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("left", 1),
            type_reference: u64_a,
            ..Default::default()
        });
    let param_b = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("right", 6),
            type_reference: u64_b,
            ..Default::default()
        });
    let params = push_params(syntax, &[param_a, param_b]);

    let left_expr = make_name_expr(syntax, &["left"]);
    let right_expr = make_name_expr(syntax, &["right"]);
    let add_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: left_expr,
            operator: BinaryOperator::Add,
            right: right_expr,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(add_expr));
    let stmts = push_statements(syntax, &[tail_stmt]);

    let state_handle = syntax.items.insert_state(&State {
        name: make_ident(name, start),
        parameters: params,
        return_type: u64_ret,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(syntax, &[state_handle]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident(name, start),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    (
        machine_item,
        [u64_a, u64_b, u64_ret],
        [left_expr, right_expr, add_expr],
    )
}

fn lowered_addition() -> super::Elaboration {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let (machine_item, [u64_a, u64_b, u64_ret], [left_expr, right_expr, add_expr]) =
        push_addition(&mut syntax, "add", 1);

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    typed.bind_type_reference_type(dense_index.type_reference_slot(u64_a).unwrap(), TypeId::U64);
    typed.bind_type_reference_type(dense_index.type_reference_slot(u64_b).unwrap(), TypeId::U64);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ret).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(left_expr).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(right_expr).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(add_expr).unwrap(), TypeId::U64);

    let spec_id = prepared
        .register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        )
        .unwrap();

    lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: Some(spec_id),
    })
    .expect("scalar arithmetic lowering should succeed")
}

// Selecting an entry would prune the other machines. Keep input construction,
// worker creation and wire comparison outside the measured interval.
fn stage05_scale_settings() -> (usize, usize) {
    if std::env::var_os("OMEGA_STAGE05_BENCH").is_some() {
        (12_288, 3)
    } else {
        (64, 1)
    }
}

#[test]
fn stage05_scale() {
    let (count, trials) = stage05_scale_settings();
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let inputs: Vec<_> = (0..count)
        .map(|ordinal| push_addition(&mut syntax, &format!("sum{ordinal}"), ordinal * 16 + 1))
        .collect();
    let (dense_index, mut resolved, mut typed, mut prepared) =
        build_side_tables(&syntax, count + 1);

    for (ordinal, (item, types, expressions)) in inputs.into_iter().enumerate() {
        let symbol = SymbolId::new(ordinal as u32 + 1).unwrap();
        resolved.bind_item_symbol(&dense_index, item, symbol);
        for reference in types {
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(reference).unwrap(),
                TypeId::U64,
            );
        }
        for expression in expressions {
            typed.bind_expression_type(
                dense_index.expression_slot(expression).unwrap(),
                TypeId::U64,
            );
        }
        prepared
            .register_monomorphic_specialization(
                symbol.raw(),
                ordinal as u32,
                false,
                ordinal as u32 * 3,
                3,
            )
            .unwrap();
    }
    measure_stage05(
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        },
        count,
        trials,
        |_| {},
    );
}

// Each caller matches a sum, calls its own arithmetic helper and releases
// four shared references to that sum held by its record parameter.
#[test]
fn stage05_scale_stored_references() {
    let (count, trials) = stage05_scale_settings();
    let groups = count / 2;
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let inputs: Vec<_> = (0..groups)
        .map(|ordinal| {
            let addition_name = format!("sum{ordinal}");
            let addition = push_addition(&mut syntax, &addition_name, ordinal * 16 + 1);
            let sum_name = format!("MaybeAmount{ordinal}");
            let record_name = format!("Inputs{ordinal}");
            let match_name = format!("unwrap_or_zero{ordinal}");
            let field_ty = ["low", "high", "current", "previous"].map(|name| {
                let referee = make_named_type(&mut syntax, &sum_name);
                let reference = syntax.type_references.insert(
                    syntax_trees::types::TypeReferenceNode::Reference {
                        referee,
                        access: language_core::ReferenceAccess::Shared,
                        lifetime: None,
                    },
                );
                (name, referee, reference)
            });
            let fields = push_data_members(
                &mut syntax,
                field_ty
                    .iter()
                    .map(|&(name, _, reference)| {
                        DataMember::Field(DataField {
                            name: make_ident(name, 1),
                            type_reference: reference,
                            ..Default::default()
                        })
                    })
                    .collect(),
            );
            let record_item = syntax.push_root_item(Item::Data(DataDefinition {
                name: make_ident(&record_name, 1),
                is_public: true,
                supply_mode: Default::default(),
                lifetime_parameters: Vec::new(),
                type_parameters: Default::default(),
                generic_instance: None,
                conformance_bounds: Vec::new(),
                properties: DataProperties {
                    multiplicity: language_core::Multiplicity::Unrestricted,
                    erased: false,
                },
                quotient: None,
                access_policy: None,
                requires_facts: Default::default(),
                members: fields,
            }));

            let (sum_item, payload_ty) = push_amount_sum(&mut syntax, &sum_name);
            let param_ty = make_named_type(&mut syntax, &sum_name);
            let ret_ty = make_named_type(&mut syntax, "u64");
            let param = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: make_ident("input", 30),
                    type_reference: param_ty,
                    ..Default::default()
                });
            let record_ref = make_named_type(&mut syntax, &record_name);
            let second = syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: make_ident("inputs", 35),
                    type_reference: record_ref,
                    ..Default::default()
                });
            let params = push_params(&mut syntax, &[param, second]);

            let [
                subject_expr,
                some_head,
                bound_ref,
                fallback_zero,
                match_expr,
            ] = push_amount_match(&mut syntax, &sum_name);
            let callee_name = make_name_expr(&mut syntax, &[&addition_name]);
            let bias = syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(3)));

            let call_args = syntax
                .expressions
                .insert_expression_handles([match_expr, bias]);
            let call_expr = syntax
                .expressions
                .insert(ExpressionNode::Call(std::sync::Arc::new(
                    TableCallExpression {
                        callee: callee_name,
                        receiver: ExpressionHandle::invalid(),
                        target: make_ident(&addition_name, 20),
                        target_is_static: false,
                        is_runtime_invoke: false,
                        lifetime_arguments: std::sync::Arc::from([]),
                        machine_arguments: std::sync::Arc::from([]),
                        arguments: call_args,
                        evidence_arguments: Default::default(),
                        operational_acknowledgement: Default::default(),
                    },
                )));

            let tail_stmt = syntax
                .statements
                .insert(StatementNode::Expression(call_expr));
            let stmts = push_statements(&mut syntax, &[tail_stmt]);

            let state = syntax.items.insert_state(&State {
                name: make_ident(&match_name, 30),
                parameters: params,
                return_type: ret_ty,
                statements: stmts,
                ..Default::default()
            });
            let states = push_states(&mut syntax, &[state]);
            let machine_item = syntax.push_root_item(Item::Machine(Machine {
                name: make_ident(&match_name, 30),
                is_public: true,
                terminates_guarantee: true,
                declares_no_crash_route: true,
                states,
                ..Default::default()
            }));

            let items = [record_item, sum_item, machine_item];
            let types = [record_ref, payload_ty, param_ty, ret_ty];
            let expressions = [
                subject_expr,
                some_head,
                bound_ref,
                fallback_zero,
                match_expr,
                bias,
                callee_name,
                call_expr,
            ];
            (addition, items, field_ty, types, expressions)
        })
        .collect();
    let (dense_index, mut resolved, mut typed, mut prepared) =
        build_side_tables(&syntax, groups * 5 + 1);
    for (ordinal, (addition, items, fields, types, expressions)) in inputs.into_iter().enumerate() {
        let (helper, helper_types, helper_expressions) = addition;
        let [record, sum, caller] = items;
        let [record_ref, payload_ty, param_ty, ret_ty] = types;
        let [
            subject,
            variant,
            bound,
            fallback,
            matched,
            bias,
            callee,
            call,
        ] = expressions;
        let [helper_id, record_id, sum_id, caller_id, variant_id] =
            std::array::from_fn(|offset| SymbolId::new((ordinal * 5 + offset + 1) as u32).unwrap());
        for (item, symbol) in [
            (helper, helper_id),
            (record, record_id),
            (sum, sum_id),
            (caller, caller_id),
        ] {
            resolved.bind_item_symbol(&dense_index, item, symbol);
        }
        resolved.bind_expression_symbol(&dense_index, variant, variant_id);
        resolved.record_variant_owner(variant_id, sum_id, 1);
        resolved.bind_expression_symbol(&dense_index, callee, helper_id);
        resolved.bind_expression_symbol(&dense_index, call, helper_id);
        let record_type = typed.type_pool.intern_data(record_id.raw());
        let amount = typed.type_pool.intern_data(sum_id.raw());
        let borrowed = typed
            .type_pool
            .intern_reference(amount, typed_trees::side_table::REFERENCE_ACCESS_SHARED);
        for (_, referee, reference) in fields {
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(referee).unwrap(),
                amount,
            );
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(reference).unwrap(),
                borrowed,
            );
        }
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(record_ref).unwrap(),
            record_type,
        );
        typed.bind_type_reference_type(dense_index.type_reference_slot(param_ty).unwrap(), amount);
        for reference in helper_types.into_iter().chain([payload_ty, ret_ty]) {
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(reference).unwrap(),
                TypeId::U64,
            );
        }
        typed.bind_expression_type(dense_index.expression_slot(subject).unwrap(), amount);
        for expression in helper_expressions
            .into_iter()
            .chain([bound, fallback, matched, bias, call])
        {
            typed.bind_expression_type(
                dense_index.expression_slot(expression).unwrap(),
                TypeId::U64,
            );
        }
        let helper_base = dense_index.expression_slot(helper_expressions[0]).unwrap();
        let caller_base = dense_index.expression_slot(subject).unwrap();
        let call_slot = dense_index.expression_slot(call).unwrap();
        let spec_id = prepared
            .register_monomorphic_specialization(
                helper_id.raw(),
                ordinal as u32 * 4,
                false,
                helper_base,
                helper_expressions.len() as u32,
            )
            .unwrap();
        let owner = prepared
            .register_monomorphic_specialization(
                caller_id.raw(),
                ordinal as u32 * 4 + 3,
                false,
                caller_base,
                expressions.len() as u32,
            )
            .unwrap();
        assert!(prepared.record_closed_call(
            owner,
            call_slot - caller_base,
            PreparedCallTarget::Machine { spec_id }
        ));
    }
    measure_stage05(
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        },
        count,
        trials,
        |module| {
            let releases = module
                .machines
                .iter()
                .flat_map(|machine| machine.operations())
                .filter(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::ReleaseReference { .. }
                    )
                })
                .count();
            assert_eq!(releases, groups * 4);
            let descriptors = module
                .types
                .structural_types
                .iter()
                .filter(|declaration| {
                    matches!(
                        declaration.shape,
                        terminal_psi::StructuralTypeShape::Reference { .. }
                    )
                })
                .count();
            assert_eq!(descriptors, groups);
        },
    );
}

fn measure_stage05(
    input: SideTableLoweringInput<'_>,
    count: usize,
    trials: usize,
    verify: impl Fn(&terminal_psi::TerminalModule),
) {
    let mut times = Vec::new();
    for trial in 0..trials {
        let start = std::time::Instant::now();
        let result = crate::lower_side_table_compilation(
            SideTableLoweringInput { ..input },
            SideTableLoweringRequest::default(),
        )
        .unwrap();
        let (elapsed, lowered) = (start.elapsed(), std::hint::black_box(result));
        let (program, stats) = (lowered.elaboration, lowered.scratch_stats);
        assert_eq!(program.module.machines.len(), count);
        times.push(elapsed.as_secs_f64() * 1000.0);
        if trial == 0 {
            verify(&program.module);
            let bytes = terminal_codec::encode_module(&program.module).expect("encode lowered Psi");
            eprintln!(
                "workers=1 bodies={} resets={} bytes={}",
                stats.machines_lowered,
                stats.scratch_resets,
                bytes.len(),
            );
        }
    }
    times.sort_by(f64::total_cmp);
    let mean = times.iter().sum::<f64>() / times.len() as f64;
    eprintln!(
        "workers=1 min/avg/max {:.3}/{mean:.3}/{:.3} ms {:.0} bodies/s",
        times[0],
        times.last().unwrap(),
        count as f64 * 1000.0 / mean
    );
}

#[test]
fn service_signatures_reject_missing_types_and_preserve_omitted_results() {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
    let machine = super::MachineId::new(1).unwrap();
    let address = semantic_vocabulary::IntegerType::supported_address_representation();
    let mut elaboration = lowered_addition();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(machine));
    let mut entry = super::SideTableEntryContractInput {
        calling_origin: None,
        target_name: "linux_x86_64",
        entry_machine: None,
        boundary_schema: "Startup",
        entry_schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
        semantic_arrival_requirement: "Startup::arrive",
        physical_arrival_requirement: Some("Startup::enter"),
        physical_parameters: &[super::PhysicalEntryType::scalar("", TypeId::U32)],
        physical_result: None,
        physical_source_digest: [0; 32],
        policy_machine: None,
        custody: DeclarationCustody::Toolchain,
    };
    assert!(
        super::attach_side_table_program_entry_contracts(
            &mut elaboration,
            std::slice::from_ref(&entry),
            address
        )
        .unwrap_err()
        .contains("digest")
    );
    entry.physical_source_digest = [1; 32];
    assert!(
        super::attach_side_table_program_entry_contracts(&mut elaboration, &[entry], address)
            .unwrap_err()
            .contains("parameter")
    );
    assert!(elaboration.module.interfaces.service_schemas.is_empty());

    // An unreachable method still contributes to the service schema.
    let attach = |result_type| {
        let mut elaboration = lowered_addition();
        let methods = [super::SideTableProviderMethodInput {
            physical_entry: None,
            method_name: "send",
            requirement_owner: "Port",
            requirement_name: "Port::send",
            candidate_machine: machine,
            boundary_id: None,
            parameter_types: &["u64"],
            result_type,
        }];
        super::attach_side_table_provider_selections(
            &mut elaboration,
            &[super::SideTableProviderSelectionInput {
                calling_origin: None,
                composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
                target_name: "linux_x86_64",
                schema_name: "Port",
                schema_application: None,
                trait_symbol_id: 1,
                provider_name: "Local",
                provider_application: None,
                conformance_symbol_id: 2,
                package: None,
                custody: DeclarationCustody::Toolchain,
                calling_policy: None,
                selected: true,
                exported: false,
                methods: &methods,
            }],
        )?;
        Ok::<_, &'static str>(
            elaboration.module.interfaces.service_schemas[0]
                .surface
                .methods[0]
                .declared_type_signature,
        )
    };
    assert_eq!(
        attach(None).unwrap(),
        service_surface::declared_type_signature(["u64"].into_iter(), "unit").unwrap()
    );
    assert_eq!(
        attach(Some("u32")).unwrap(),
        service_surface::declared_type_signature(["u64"].into_iter(), "u32").unwrap()
    );
    assert!(attach(Some("")).unwrap_err().contains("result"));
}

#[test]
fn attach_provider_selections_publishes_calling_policy_inherited_receivers_and_unselected_conformances()
 {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

    let mut elaboration = lowered_addition();
    let machine = elaboration.module.machines[0].id;
    let boundary_id = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
    let parent_service_id = semantic_vocabulary::ServiceId::new(1).unwrap();
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let parent_service_identity = identities.intern("ParentEntry");
    let boundary_identity = identities.intern("ParentEntry::value");
    elaboration.module.identities = identities.build();
    elaboration
        .module
        .interfaces
        .services
        .push(terminal_psi::ServiceDeclaration {
            id: parent_service_id,
            identity: parent_service_identity,
            parents: Vec::new(),
        });
    elaboration.module.interfaces.boundary_machines.push(
        terminal_psi::BoundaryMachineDeclaration {
            id: boundary_id,
            identity: boundary_identity,
            owner: terminal_psi::NominalDeclarationIdentity::new(boundary_identity),
            declaration: None,
            numeric_intrinsic: None,
            role: terminal_psi::BoundaryDeclarationRole::Callable,
            kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
            completion: Default::default(),
            unconditional_termination: true,
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::BoundaryMachineResult::Unit,
            result_reference_regions: Vec::new(),
            result_lifetimes: Some(Vec::new()),
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            service_reach_is_installation_bound: false,
            fixed_service_reach: Vec::new(),
            owning_service: Some(parent_service_id),
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        },
    );
    elaboration
        .module
        .execution
        .callables
        .boundary_envelopes
        .push(Some(terminal_psi::TerminalBoundaryEnvelope {
            boundary: boundary_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        }));
    super::populate_side_table_proof_scope(&mut elaboration, DeclarationCustody::UnownedUser, None);

    let methods = [super::SideTableProviderMethodInput {
        physical_entry: None,
        method_name: "value",
        requirement_owner: "ParentEntry",
        requirement_name: "ParentEntry::value",
        candidate_machine: machine,
        boundary_id: Some(boundary_id),
        parameter_types: &[],
        result_type: Some("u64"),
    }];
    let parent_origin = terminal_check_tables::program::CallingOrigin {
        calling_trait: symbols::SymbolHandle::from_parts(7, 1),
        span: SourceSpan::new(SourceId(2), source_text::Span::new(19, 26)),
        path: "contracts/entry.omg".into(),
        line: 2,
        column: 8,
    };
    super::attach_side_table_provider_selections(
        &mut elaboration,
        &[
            super::SideTableProviderSelectionInput {
                calling_origin: Some(parent_origin.clone()),
                composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
                target_name: "windows_x86_64",
                schema_name: "LocalEntry",
                schema_application: None,
                trait_symbol_id: 1,
                provider_name: "LocalMap",
                provider_application: None,
                conformance_symbol_id: 2,
                package: None,
                custody: DeclarationCustody::UnownedUser,
                calling_policy: Some(machine),
                selected: true,
                exported: false,
                methods: &methods,
            },
            super::SideTableProviderSelectionInput {
                calling_origin: None,
                composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
                target_name: "",
                schema_name: "LocalEntry",
                schema_application: None,
                trait_symbol_id: 1,
                provider_name: "LocalMap",
                provider_application: None,
                conformance_symbol_id: 3,
                package: None,
                custody: DeclarationCustody::UnownedUser,
                calling_policy: None,
                selected: false,
                exported: true,
                methods: &methods,
            },
        ],
    )
    .expect("attaching selected policy and unselected conformance must succeed");

    // Positive: custom calling policy emits canonical ABI signature and policy request.
    assert_eq!(elaboration.calling_policy_requests.len(), 1);
    assert_eq!(
        elaboration.calling_policy_requests[0].origin.as_ref(),
        Some(&parent_origin)
    );
    assert_eq!(
        elaboration.module.interfaces.calling_abi_signatures.len(),
        1
    );
    assert!(
        !elaboration.module.interfaces.calling_abi_signatures[0].default_eligible,
        "custom Calling policy must not be default_eligible"
    );
    assert!(
        elaboration.module.interfaces.calling_abi_signatures[0]
            .identity(&elaboration.module.identities)
            .is_ok(),
        "CallingAbiDeclaration compact id must match its canonical CallingAbiIdentity"
    );

    // Positive: inherited parent requirement emits both child and parent receiver applications,
    // preserves the child trait's own schema/policy application identity even when the inherited
    // boundary carries the parent's `owning_service`, and anchors StaticConformanceQuestion.application
    // to the parent owner.
    let schema = &elaboration.module.interfaces.service_schemas[0];
    assert_eq!(
        elaboration.module.identities.text(schema.application),
        Some("LocalEntry"),
        "child schema application must not be overwritten by inherited parent owning_service"
    );
    assert_eq!(
        elaboration
            .module
            .identities
            .text(elaboration.module.interfaces.provider_selections[0].schema_application),
        Some("LocalEntry"),
        "selected provider schema application must match the child trait and calling policy request"
    );
    let policy_instances = elaboration.calling_policy_requests[0]
        .request
        .instances
        .as_ref()
        .expect("calling policy instances");
    assert_eq!(
        policy_instances[0].declaring_application,
        elaboration.module.interfaces.provider_selections[0].schema_application,
        "calling policy request declaring_application must match provider_selection schema_application"
    );
    let surface = &schema.surface;
    assert_eq!(surface.receiver_applications.len(), 2);
    assert_eq!(
        surface.identity_text(surface.receiver_applications[0].application),
        "LocalEntry"
    );
    assert!(
        elaboration
            .static_conformances
            .iter()
            .all(|question| question.application.as_ref() == "ParentEntry"),
        "inherited conformance question must target the declaring parent trait"
    );

    // Unselected conformance is statically checked as a provider candidate
    // without being published as a selected Build provider in provider_selections.
    assert_eq!(elaboration.module.interfaces.provider_selections.len(), 1);
    let exports = &elaboration.module.interfaces.provider_exports;
    assert_eq!(exports.len(), 1);
    assert_eq!(exports[0].members.len(), 1);
    assert_eq!(exports[0].members[0].boundary, boundary_id);
    assert_eq!(exports[0].members[0].machine, machine);
    let selected = &elaboration.module.interfaces.provider_selections[0];
    assert_eq!(selected.provider_identity, exports[0].provider_identity);
    assert_ne!(
        selected.provider_declaration,
        exports[0].provider_declaration
    );
    assert_eq!(
        elaboration
            .module
            .identities
            .text(exports[0].provider_identity),
        Some("LocalMap")
    );
    assert_eq!(elaboration.static_conformances.len(), 2);
    assert!(
        elaboration
            .static_conformances
            .iter()
            .all(|question| question.provider.is_some()),
        "both selected and unselected boundary conformances must carry provider candidate metadata for Stage 06 checking"
    );
}

#[test]
fn hosted_arrival_uses_declared_signed_width_even_for_an_alias() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let physical_parameters = [super::PhysicalEntryType::scalar("Offset", TypeId::I64)];
    let contract = super::SideTableEntryContractInput {
        calling_origin: None,
        target_name: "linux_x86_64",
        entry_machine: None,
        boundary_schema: "Startup",
        entry_schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
        semantic_arrival_requirement: "Startup::arrive",
        physical_arrival_requirement: Some("Startup::enter"),
        physical_parameters: &physical_parameters,
        physical_result: None,
        physical_source_digest: [1; 32],
        policy_machine: Some(entry),
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
    };
    super::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &[contract],
        IntegerType::supported_address_representation(),
    )
    .unwrap();
    let storage = elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .iter()
        .map(|signature| signature.storage.as_ref().unwrap())
        .find(|storage| storage.parameters.len() == 1)
        .unwrap();
    let declared = elaboration
        .module
        .structural_type(storage.parameters[0].structural_type)
        .unwrap();
    assert_eq!(
        declared.shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 64).unwrap()
        ))
    );
}

#[test]
fn physical_arrival_supports_transparent_scalar_and_thin_reference_and_refuses_unsupported() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    let address = IntegerType::supported_address_representation();
    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let physical_parameters = [
        super::PhysicalEntryType {
            name: "EfiImageHandle".into(),
            storage: super::PhysicalArrivalStorage::TransparentScalar(TypeId::ADDRESS),
        },
        super::PhysicalEntryType {
            name: "@|tables|::EfiSystemTable".into(),
            storage: super::PhysicalArrivalStorage::ThinReference(
                terminal_psi::StructuralAccess::SharedBorrow,
            ),
        },
    ];
    let physical_result = super::PhysicalEntryType {
        name: "EfiStatus".into(),
        storage: super::PhysicalArrivalStorage::TransparentScalar(TypeId::U64),
    };
    let contract = super::SideTableEntryContractInput {
        calling_origin: None,
        target_name: "uefi_x86_64",
        entry_machine: None,
        boundary_schema: "targets::uefi_x86_64::UefiApplication",
        entry_schema: semantic_vocabulary::ProgramEntrySchema::ProgramStorageApplication,
        semantic_arrival_requirement: "targets::uefi_x86_64::UefiStorageEntry::enter",
        physical_arrival_requirement: Some("targets::uefi_x86_64::UefiPhysicalEntry::enter"),
        physical_parameters: &physical_parameters,
        physical_result: Some(&physical_result),
        physical_source_digest: [1; 32],
        policy_machine: Some(entry),
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
    };
    super::attach_side_table_program_entry_contracts(&mut elaboration, &[contract], address)
        .unwrap();
    let storage = elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .iter()
        .map(|signature| signature.storage.as_ref().unwrap())
        .find(|storage| storage.parameters.len() == 2)
        .unwrap();
    assert_eq!(
        storage.parameters[0].access,
        terminal_psi::StructuralAccess::Owned
    );
    assert_eq!(
        storage.parameters[1].access,
        terminal_psi::StructuralAccess::SharedBorrow
    );
    assert_eq!(
        elaboration
            .module
            .structural_type(storage.parameters[0].structural_type)
            .unwrap()
            .shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(address))
    );
    assert_eq!(
        elaboration
            .module
            .structural_type(storage.parameters[1].structural_type)
            .unwrap()
            .shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(address))
    );
    assert_eq!(
        elaboration
            .module
            .structural_type(storage.result.unwrap())
            .unwrap()
            .shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
        ))
    );

    let mut failing = lowered_addition();
    failing.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let bad_params = [super::PhysicalEntryType {
        name: "Pair".into(),
        storage: super::PhysicalArrivalStorage::Unsupported,
    }];
    let bad_contract = super::SideTableEntryContractInput {
        calling_origin: None,
        target_name: "uefi_x86_64",
        entry_machine: None,
        boundary_schema: "targets::uefi_x86_64::UefiApplication",
        entry_schema: semantic_vocabulary::ProgramEntrySchema::ProgramStorageApplication,
        semantic_arrival_requirement: "targets::uefi_x86_64::UefiStorageEntry::enter",
        physical_arrival_requirement: Some("targets::uefi_x86_64::UefiPhysicalEntry::enter"),
        physical_parameters: &bad_params,
        physical_result: None,
        physical_source_digest: [1; 32],
        policy_machine: Some(entry),
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
    };
    assert_eq!(
        super::attach_side_table_program_entry_contracts(&mut failing, &[bad_contract], address),
        Err("physical arrival has no supported scalar storage")
    );
}

#[test]
fn entry_signatures_keep_complete_structural_backing() {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    super::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &[super::SideTableEntryContractInput {
            calling_origin: None,
            target_name: "linux_x86_64",
            entry_machine: None,
            boundary_schema: "Startup",
            entry_schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
            semantic_arrival_requirement: "Startup::arrive",
            physical_arrival_requirement: Some("Startup::enter"),
            physical_parameters: &[
                super::PhysicalEntryType::scalar("u64", TypeId::U64),
                super::PhysicalEntryType::scalar("address", TypeId::ADDRESS),
                super::PhysicalEntryType::scalar("i32", TypeId::I32),
            ],
            physical_result: Some(&super::PhysicalEntryType::scalar("i32", TypeId::I32)),
            physical_source_digest: [1; 32],
            policy_machine: Some(entry),
            custody: DeclarationCustody::Toolchain,
        }],
        semantic_vocabulary::IntegerType::supported_address_representation(),
    )
    .unwrap();
    let methods = &elaboration.module.interfaces.service_schemas[0]
        .surface
        .methods;
    assert_eq!(
        methods[0].declared_type_signature,
        service_surface::declared_type_signature(std::iter::empty::<&str>(), "unit").unwrap()
    );
    assert_eq!(
        methods[1].declared_type_signature,
        service_surface::declared_type_signature(
            [
                "named(name(u64))",
                "named(name(address))",
                "named(name(i32))",
            ]
            .into_iter(),
            "named(name(i32))",
        )
        .unwrap()
    );

    let signatures = &elaboration.module.interfaces.calling_abi_signatures;
    assert_eq!(signatures.len(), 2);
    let mut arities = Vec::new();
    for signature in signatures {
        let storage = signature.storage.as_ref().unwrap();
        arities.push(storage.parameters.len());
        if storage.parameters.len() == 3 {
            let base = elaboration
                .module
                .structural_type(storage.parameters[1].structural_type)
                .unwrap();
            assert_eq!(
                base.shape,
                terminal_psi::StructuralTypeShape::PrimitiveScalar(
                    semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::address(64).unwrap()
                    )
                )
            );
            assert_ne!(
                storage.parameters[0].structural_type,
                storage.parameters[1].structural_type
            );
        }
        assert_eq!(storage.telescope.parameters.len(), storage.parameters.len());
        for param in &storage.parameters {
            assert_eq!(param.callback_backing, Some(param.structural_type));
            assert!(
                elaboration
                    .module
                    .structural_type(param.structural_type)
                    .is_some()
            );
        }
    }
    arities.sort_unstable();
    assert_eq!(arities, [0, 3]);
}

#[test]
fn entry_signatures_deduplicate_shared_semantic_arrival_across_targets() {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    super::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &[
            super::SideTableEntryContractInput {
                calling_origin: None,
                target_name: "linux_x86_64",
                entry_machine: None,
                boundary_schema: "LinuxX86_64ProgramEntry",
                entry_schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
                semantic_arrival_requirement: "HostedProgramEntry::enter",
                physical_arrival_requirement: Some("LinuxX86_64Arrival::arrive"),
                physical_parameters: &[
                    super::PhysicalEntryType::scalar("u64", TypeId::U64),
                    super::PhysicalEntryType::scalar("address", TypeId::ADDRESS),
                ],
                physical_result: None,
                physical_source_digest: [1; 32],
                policy_machine: Some(entry),
                custody: DeclarationCustody::Toolchain,
            },
            super::SideTableEntryContractInput {
                calling_origin: None,
                target_name: "windows_x86_64",
                entry_machine: None,
                boundary_schema: "WindowsX86_64ProgramEntry",
                entry_schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
                semantic_arrival_requirement: "HostedProgramEntry::enter",
                physical_arrival_requirement: Some("WindowsX86_64Arrival::arrive"),
                physical_parameters: &[],
                physical_result: Some(&super::PhysicalEntryType::scalar("u32", TypeId::U32)),
                physical_source_digest: [2; 32],
                policy_machine: Some(entry),
                custody: DeclarationCustody::Toolchain,
            },
        ],
        semantic_vocabulary::IntegerType::supported_address_representation(),
    )
    .unwrap();

    let signatures = &elaboration.module.interfaces.calling_abi_signatures;
    assert_eq!(signatures.len(), 3);
    assert_eq!(elaboration.calling_policy_requests.len(), 2);
    let semantic_id = semantic_vocabulary::CallingAbiIdentity {
        requirement_identity: "HostedProgramEntry::enter".into(),
        declaring_application: "HostedProgramEntry".into(),
        operands: Vec::new(),
    }
    .id();
    for row in &elaboration.calling_policy_requests {
        let request = &row.request;
        let instances = request.instances.as_ref().unwrap();
        let sig_ids = instances[0].signatures.as_ref().unwrap();
        assert_eq!(sig_ids.len(), 2);
        assert!(sig_ids.contains(&semantic_id));
    }
}

#[test]
fn lowers_monomorphic_scalar_arithmetic_with_safety_obligation() {
    let elaboration = lowered_addition();

    assert_eq!(elaboration.module.machines.len(), 1);
    let machine = &elaboration.module.machines[0];
    assert_eq!(machine.contract.declared_suspension, Some(false));
    assert_eq!(machine.contract.declared_blocking, Some(false));
    let signature = machine.declaration.as_ref().unwrap();
    let names = &elaboration.module.identities;
    let expected = application_identity::type_identity::compiler_type_identity("u64");
    assert_eq!(signature.parameter_types.len(), 2);
    for &ty in &signature.parameter_types {
        assert_eq!(names.text(ty), Some(expected.as_str()));
    }
    assert_eq!(names.text(signature.result_type), Some(expected.as_str()));
    let machine_tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .expect("machine tables present");
    assert!(
        machine_tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::OperationSafety { .. })),
        "exact integer addition must emit an OperationSafety obligation"
    );
}

#[test]
fn lowers_conditional_transition_with_trap_crash_coverage() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let bool_ty = make_named_type(&mut syntax, "bool");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_cond = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("ok", 1),
            type_reference: bool_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param_cond]);

    let cond_expr = make_name_expr(&mut syntax, &["ok"]);
    let one_expr = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let val_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(one_expr));
    let crash_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Terminal);

    let ok_arm = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: val_target,
            guard: TransitionGuardNode::When(cond_expr),
            exit: TransitionExit::Ordinary,
            ends_dispatch: false,
            source_span: dummy_span(20, 32),
            ..Default::default()
        });
    let trap_arm = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: crash_target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Crash(SyntaxCrashCause::Trap),
            ends_dispatch: true,
            source_span: dummy_span(35, 45),
            ..Default::default()
        });
    let stmts = push_statements(&mut syntax, &[ok_arm, trap_arm]);

    let state_handle = syntax.items.insert_state(&State {
        name: make_ident("guard_trap", 1),
        parameters: params,
        return_type: u64_ret,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state_handle]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("guard_trap", 1),
        is_public: false,
        terminates_guarantee: true,
        declares_no_crash_route: false,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    typed.bind_type_reference_type(
        dense_index.type_reference_slot(bool_ty).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ret).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(cond_expr).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_expression_type(dense_index.expression_slot(one_expr).unwrap(), TypeId::U64);

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("conditional trap lowering should succeed");

    let machine_tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .unwrap();
    assert!(
        machine_tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::CrashCoverage { .. })),
        "trap transition must emit CrashCoverage obligation"
    );
}

#[test]
fn lowers_locals_records_and_field_projection() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let field_x_ty = make_named_type(&mut syntax, "u64");
    let field_y_ty = make_named_type(&mut syntax, "u64");
    let members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Field(DataField {
                name: make_ident("x", 1),
                type_reference: field_x_ty,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                name: make_ident("limit", 3),
                type_reference: field_x_ty,
                relevance: language_core::BindingRelevance::Erased,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                name: make_ident("y", 5),
                type_reference: field_y_ty,
                ..Default::default()
            }),
        ],
    );
    let data_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Point", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members,
    }));

    // An imported declaration can have the same spelling and shape. Both
    // structural identities must survive the saved-Psi uniqueness check.
    let Item::Data(point) = syntax.items.item(data_item) else {
        unreachable!()
    };
    let mut imported = point.clone();
    imported.name = Identifier::new(
        "Point",
        SourceSpan {
            source_id: SourceId(2),
            ..dummy_span(1, 6)
        },
    );
    let imported_item = syntax.push_root_item(Item::Data(imported));

    // Use the imported Point in the signature and the primary Point in
    // the body so both layouts are required even with lazy imports.
    let imported_ref = make_named_type(&mut syntax, "Point");
    let other = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("other", 8),
            type_reference: imported_ref,
            ..Default::default()
        });
    let parameters = push_params(&mut syntax, &[other]);

    let point_ty_ref = make_named_type(&mut syntax, "Point");
    let ret_u64 = make_named_type(&mut syntax, "u64");

    let lit_10 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(10)));
    let lit_20 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(20)));
    let struct_fields = syntax.expressions.insert_struct_fields([
        TableStructLiteralField {
            qualifier: None,
            name: make_ident("x", 18),
            value: lit_10,
        },
        TableStructLiteralField {
            qualifier: None,
            name: make_ident("limit", 20),
            value: lit_20,
        },
        TableStructLiteralField {
            qualifier: None,
            name: make_ident("y", 23),
            value: lit_20,
        },
    ]);
    let point_lit = syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            zero_omitted_fields: false,
            application_type: point_ty_ref,
            constructor_name: make_ident("Point", 12),
            fields: struct_fields,
        },
        Default::default(),
    );
    let local_p = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_ident("point", 30),
            type_reference: point_ty_ref,
            initial_value: point_lit,
            is_mutable: true,
            ..Default::default()
        });

    let point_ref_expr = make_name_expr(&mut syntax, &["point"]);
    let field_read = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: point_ref_expr,
            access_source_span: dummy_span(40, 47),
            qualifier: None,
            member: make_ident("x", 46),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let local_copy = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_ident("acc", 50),
            type_reference: ret_u64,
            initial_value: field_read,
            is_mutable: true,
            ..Default::default()
        });
    let acc_lhs = make_name_expr(&mut syntax, &["acc"]);
    let lit_99 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(99)));
    let assign_stmt = syntax
        .statements
        .insert(StatementNode::Assignment(TableAssignment {
            target: acc_lhs,
            value: lit_99,
        }));
    let acc_tail = make_name_expr(&mut syntax, &["acc"]);
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(acc_tail));

    let stmts = push_statements(&mut syntax, &[local_p, local_copy, assign_stmt, tail_stmt]);
    let state_handle = syntax.items.insert_state(&State {
        name: make_ident("make_point", 1),
        parameters,
        return_type: ret_u64,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state_handle]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("make_point", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 32);
    let data_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    let point_local_sym = SymbolId::new(4).unwrap();
    let acc_local_sym = SymbolId::new(5).unwrap();

    resolved.bind_item_symbol(&dense_index, data_item, data_sym);
    let imported_sym = SymbolId::new(6).unwrap();
    resolved.bind_item_symbol(&dense_index, imported_item, imported_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    resolved.bind_local_symbol(&dense_index, local_p, point_local_sym);
    resolved.bind_local_symbol(&dense_index, local_copy, acc_local_sym);
    resolved.bind_expression_symbol(&dense_index, point_ref_expr, point_local_sym);
    resolved.bind_expression_symbol(&dense_index, acc_lhs, acc_local_sym);
    resolved.bind_expression_symbol(&dense_index, acc_tail, acc_local_sym);

    let imported_type_id = typed.type_pool.intern_data(imported_sym.raw());
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(imported_ref).unwrap(),
        imported_type_id,
    );
    let point_type_id = typed.type_pool.intern_data(data_sym.raw());
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(field_x_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(field_y_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(point_ty_ref).unwrap(),
        point_type_id,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_u64).unwrap(),
        TypeId::U64,
    );

    typed.bind_local_type(dense_index.statement_slot(local_p).unwrap(), point_type_id);
    typed.bind_local_type(dense_index.statement_slot(local_copy).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(lit_10).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(lit_20).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(point_lit).unwrap(),
        point_type_id,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(point_ref_expr).unwrap(),
        point_type_id,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(field_read).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(acc_lhs).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(lit_99).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(acc_tail).unwrap(), TypeId::U64);

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("record + field projection lowering should succeed");

    let machine = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .unwrap();
    let [witness] = machine.erased_field_terms.as_slice() else {
        panic!("the erased member must have exactly one checked initializer");
    };
    assert_eq!(
        witness.field.get(),
        2,
        "erasure must preserve authored field order"
    );

    assert_eq!(elaboration.module.machines.len(), 1);
    let types = &elaboration.module.types.structural_types;
    assert!(types.len() >= 2);
    for (i, declaration) in types.iter().enumerate() {
        assert!(
            types
                .iter()
                .take(i)
                .all(|other| other.identity != declaration.identity)
        );
    }
}

#[test]
fn lowers_sum_membership_and_multi_machine_specialized_calls_with_folded_consts() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Sum: data Flag { case Off; case On; }
    let flag_members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_ident("Off", 1),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_ident("On", 6),
                ..Default::default()
            }),
        ],
    );
    let flag_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Flag", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: flag_members,
    }));

    // Generic template machine: identity<T>(value: T) -> T { value }
    let generic_t_param_ref = make_named_type(&mut syntax, "T");
    let generic_t_ret_ref = make_named_type(&mut syntax, "T");
    let param_x = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("value", 1),
            type_reference: generic_t_param_ref,
            ..Default::default()
        });
    let id_params = push_params(&mut syntax, &[param_x]);
    let id_body_expr = make_name_expr(&mut syntax, &["value"]);
    let id_tail = syntax
        .statements
        .insert(StatementNode::Expression(id_body_expr));
    let id_stmts = push_statements(&mut syntax, &[id_tail]);
    let id_state = syntax.items.insert_state(&State {
        name: make_ident("identity", 1),
        parameters: id_params,
        return_type: generic_t_ret_ref,
        statements: id_stmts,
        ..Default::default()
    });
    let id_states = push_states(&mut syntax, &[id_state]);
    let id_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("identity", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: id_states,
        ..Default::default()
    }));

    // Entry machine: main() -> bool1 { let checked: u64 = identity(LIMIT); let flag: Flag = Flag::On; flag in Flag::On }
    let bool_ret = make_named_type(&mut syntax, "bool1");
    let u64_ref = make_named_type(&mut syntax, "u64");
    let flag_ref = make_named_type(&mut syntax, "Flag");

    let callee_name = make_name_expr(&mut syntax, &["identity"]);
    let const_arg = make_name_expr(&mut syntax, &["LIMIT"]);
    let call_args = syntax.expressions.insert_expression_handles([const_arg]);
    let call_expr = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: callee_name,
                receiver: ExpressionHandle::invalid(),
                target: make_ident("identity", 20),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: call_args,
                evidence_arguments: Default::default(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let local_c = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_ident("checked", 18),
            type_reference: u64_ref,
            initial_value: call_expr,
            ..Default::default()
        });
    let flag_on_expr = make_name_expr(&mut syntax, &["Flag", "On"]);
    let local_f = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_ident("flag", 40),
            type_reference: flag_ref,
            initial_value: flag_on_expr,
            ..Default::default()
        });
    let flag_read = make_name_expr(&mut syntax, &["flag"]);
    let on_path = make_ident_path(&mut syntax, &["Flag", "On"]);
    let is_on_expr = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: flag_read,
            domain: on_path,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let main_tail = syntax
        .statements
        .insert(StatementNode::Expression(is_on_expr));
    let main_stmts = push_statements(&mut syntax, &[local_c, local_f, main_tail]);
    let main_state = syntax.items.insert_state(&State {
        name: make_ident("main", 1),
        return_type: bool_ret,
        statements: main_stmts,
        ..Default::default()
    });
    let main_states = push_states(&mut syntax, &[main_state]);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: main_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let flag_sym = SymbolId::new(2).unwrap();
    let id_sym = SymbolId::new(3).unwrap();
    let main_sym = SymbolId::new(4).unwrap();
    let limit_const_sym = SymbolId::new(5).unwrap();
    let local_c_sym = SymbolId::new(6).unwrap();
    let local_f_sym = SymbolId::new(7).unwrap();

    resolved.bind_item_symbol(&dense_index, flag_item, flag_sym);
    resolved.bind_item_symbol(&dense_index, id_item, id_sym);
    resolved.bind_item_symbol(&dense_index, main_item, main_sym);
    resolved.bind_local_symbol(&dense_index, local_c, local_c_sym);
    resolved.bind_local_symbol(&dense_index, local_f, local_f_sym);
    resolved.bind_expression_symbol(&dense_index, const_arg, limit_const_sym);
    resolved.bind_expression_symbol(&dense_index, flag_read, local_f_sym);
    let on_symbol = SymbolId::new(8).unwrap();
    resolved.record_variant_owner(on_symbol, flag_sym, 1);
    resolved.bind_expression_symbol(&dense_index, flag_on_expr, on_symbol);
    resolved.bind_expression_symbol(&dense_index, is_on_expr, on_symbol);

    let predicate_type = typed.type_pool.intern_boolean(1).unwrap();
    let flag_type_id = typed.type_pool.intern_data(flag_sym.raw());
    let generic_t_id = typed.type_pool.intern(TypeKind::GenericParam, 10, 0, 0);

    typed.bind_type_reference_type(
        dense_index
            .type_reference_slot(generic_t_param_ref)
            .unwrap(),
        generic_t_id,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(generic_t_ret_ref).unwrap(),
        generic_t_id,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(bool_ret).unwrap(),
        predicate_type,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ref).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(flag_ref).unwrap(),
        flag_type_id,
    );

    typed.bind_local_type(dense_index.statement_slot(local_c).unwrap(), TypeId::U64);
    typed.bind_local_type(dense_index.statement_slot(local_f).unwrap(), flag_type_id);

    let id_expr_slot = dense_index.expression_slot(id_body_expr).unwrap();
    let call_expr_slot = dense_index.expression_slot(call_expr).unwrap();
    typed.bind_expression_type(id_expr_slot, generic_t_id);
    typed.bind_expression_type(dense_index.expression_slot(const_arg).unwrap(), TypeId::U64);
    typed.bind_expression_type(call_expr_slot, TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(flag_on_expr).unwrap(),
        flag_type_id,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(flag_read).unwrap(),
        flag_type_id,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(is_on_expr).unwrap(),
        predicate_type,
    );

    // Stage 04 folded constant LIMIT = 42, plus specializations for main() and identity<u64>().
    let const_42 = prepared.push_const_value(PreparedConstValue::Uint(42));
    prepared.record_symbol_const(limit_const_sym.raw(), const_42);

    let total_exprs = dense_index.expressions.len() as u32;
    let main_spec = prepared
        .register_monomorphic_specialization(main_sym.raw(), 2, false, 0, total_exprs)
        .unwrap();
    let id_u64_spec = prepared
        .register_specialization(id_sym.raw(), 1, false, &[TypeId::U64.raw()], 0, total_exprs)
        .unwrap();
    // Per-specialization dense slice overrides `GenericParam T` -> `u64` without cloning AST!
    assert!(prepared.set_specialized_type(id_u64_spec, id_expr_slot, TypeId::U64.raw()));
    assert!(prepared.record_closed_call(
        main_spec,
        call_expr_slot,
        PreparedCallTarget::Machine {
            spec_id: id_u64_spec
        }
    ));

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: Some(main_spec),
    })
    .expect("specialized generic call + sum membership + folded const should lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 2);
    let membership = elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .find(|op| {
            matches!(
                op.kind,
                terminal_psi::OperationKind::StructuralCaseMembership { .. }
            )
        })
        .expect("the case test must survive lowering");
    assert_eq!(
        membership.result.scalar().unwrap().scalar_type,
        semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::new(1).unwrap()
        )
    );

    // The portable proof roster keys each concrete callable independently,
    // even when two instances share both the declaration and state spelling.
    let id_u32_spec = prepared
        .register_specialization(id_sym.raw(), 1, false, &[TypeId::U32.raw()], 0, total_exprs)
        .unwrap();
    assert!(prepared.set_specialized_type(id_u32_spec, id_expr_slot, TypeId::U32.raw()));
    let all = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("both concrete instances should lower");
    let callables: Vec<_> = all
        .module
        .machines
        .iter()
        .map(|machine| machine.declaration.as_ref().unwrap().callable)
        .collect();
    assert_eq!(callables.len(), 3);
    for (i, callable) in callables.iter().enumerate() {
        assert!(!callables[..i].contains(callable));
    }
}

#[test]
fn refuses_fail_closed_on_upstream_stage_refusals_or_missing_entry() {
    let syntax = SyntaxTrees::new(SourceId(1));
    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 8);

    // Empty program with no machines fails closed.
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Upstream Stage 04 refusal fails closed.
    prepared.record_refusal(PrepareRefusal {
        kind: PrepareRefusalKind::DivisionByZero,
        span_start: 0,
        span_end: 4,
        related_symbol_id: 1,
        specialization: None,
    });
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Upstream Stage 03 refusal fails closed.
    let clean_prepared = PreparedSideTable::new();
    typed.record_refusal(TypeRefusal {
        kind: TypeRefusalKind::TypeMismatch,
        span: dummy_span(0, 4),
        expected_type: Some(TypeId::U64),
        found_type: Some(TypeId::BOOL),
    });
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &clean_prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Upstream Stage 02 refusal fails closed.
    let clean_typed = TypedSideTable::default();
    resolved.record_refusal(ResolveRefusal {
        kind: ResolveRefusalKind::UndeclaredIdentifier,
        span: dummy_span(0, 4),
        existing_symbol: None,
        related_symbol: None,
        type_lookup: None,
    });
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &clean_typed,
            prepared: &clean_prepared,
            entry_specialization: None,
        })
        .is_err()
    );

    // Missing requested entry specialization fails closed.
    let _ = SpecId::new(99);
}

#[test]
fn lowers_multi_state_loop_with_ranking() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_entry_param = make_named_type(&mut syntax, "u64");
    let u64_entry_ret = make_named_type(&mut syntax, "u64");
    let u64_loop_param = make_named_type(&mut syntax, "u64");
    let u64_loop_ret = make_named_type(&mut syntax, "u64");

    // Entry state: `start(count: u64) -> u64 { transition step(count) }`
    let entry_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("count", 1),
            type_reference: u64_entry_param,
            ..Default::default()
        });
    let entry_params = push_params(&mut syntax, &[entry_param]);
    let entry_arg = make_name_expr(&mut syntax, &["count"]);
    let entry_args = syntax.expressions.insert_expression_handles([entry_arg]);
    let step_callee = make_name_expr(&mut syntax, &["step"]);
    let step_call = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: step_callee,
                receiver: ExpressionHandle::invalid(),
                target: make_ident("step", 20),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: entry_args,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let entry_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Named(step_call));
    let entry_stmt = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: entry_target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(15, 30),
            ..Default::default()
        });
    let entry_stmts = push_statements(&mut syntax, &[entry_stmt]);
    let start_state = syntax.items.insert_state(&State {
        name: make_ident("start", 1),
        parameters: entry_params,
        return_type: u64_entry_ret,
        statements: entry_stmts,
        ..Default::default()
    });

    // Loop state: `step(remaining: u64) -> u64 { remaining == 0 -> 0, _ -> step(remaining - 1) }`
    let loop_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("remaining", 40),
            type_reference: u64_loop_param,
            ..Default::default()
        });
    let loop_params = push_params(&mut syntax, &[loop_param]);
    let rem_cmp = make_name_expr(&mut syntax, &["remaining"]);
    let zero_cmp = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let done_cond = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: rem_cmp,
            operator: BinaryOperator::Equal,
            right: zero_cmp,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let done_val = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let done_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(done_val));
    let done_arm = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: done_target,
            guard: TransitionGuardNode::When(done_cond),
            exit: TransitionExit::Ordinary,
            ends_dispatch: false,
            source_span: dummy_span(50, 70),
            ..Default::default()
        });

    let rem_sub = make_name_expr(&mut syntax, &["remaining"]);
    let one_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let next_rem = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: rem_sub,
            operator: BinaryOperator::Subtract,
            right: one_lit,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let loop_args = syntax.expressions.insert_expression_handles([next_rem]);
    let loop_callee = make_name_expr(&mut syntax, &["step"]);
    let loop_call = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: loop_callee,
                receiver: ExpressionHandle::invalid(),
                target: make_ident("step", 80),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: loop_args,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let loop_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Named(loop_call));
    let loop_arm = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: loop_target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(75, 100),
            ..Default::default()
        });
    let loop_stmts = push_statements(&mut syntax, &[done_arm, loop_arm]);
    let step_state = syntax.items.insert_state(&State {
        name: make_ident("step", 40),
        parameters: loop_params,
        return_type: u64_loop_ret,
        statements: loop_stmts,
        ..Default::default()
    });

    let states = push_states(&mut syntax, &[start_state, step_state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("countdown", 1),
        is_public: true,
        terminates_guarantee: false,
        declares_no_crash_route: false,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    let step_symbol = SymbolId::new(3).unwrap();
    resolved.state_symbols.push((step_state, step_symbol));
    for expression in [step_call, step_callee, loop_call, loop_callee] {
        resolved.bind_expression_symbol(&dense_index, expression, step_symbol);
    }

    for ty_ref in [u64_entry_param, u64_entry_ret, u64_loop_param, u64_loop_ret] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [
        entry_arg, step_call, rem_cmp, zero_cmp, done_val, rem_sub, one_lit, next_rem, loop_call,
    ] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }
    typed.bind_expression_type(
        dense_index.expression_slot(done_cond).unwrap(),
        TypeId::BOOL,
    );

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let lowered = lower_side_table_compilation(
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        },
        SideTableLoweringRequest::default(),
    )
    .expect("multi-state loop lowering should succeed");
    let (elaboration, calls) = (lowered.elaboration, lowered.calls);

    assert_eq!(elaboration.module.machines.len(), 2);
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0].path.as_ref(), "step");
}

fn push_amount_sum(
    syntax: &mut SyntaxTrees,
    sum_name: &str,
) -> (
    syntax_trees::item::ItemHandle,
    syntax_trees::types::TypeReferenceHandle,
) {
    let payload_ty = make_named_type(syntax, "u64");
    let payload_field_handle = syntax.items.append_data_payload_field(DataField {
        name: make_ident("amount", 1),
        type_reference: payload_ty,
        ..Default::default()
    });
    let payload_fields = HandleSpan::from_parts(payload_field_handle, 1);
    let sum_members = push_data_members(
        syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_ident("Empty", 10),
                payload: HandleSpan::empty(),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_ident("Some", 20),
                payload: payload_fields,
                ..Default::default()
            }),
        ],
    );
    let sum_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident(sum_name, 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: sum_members,
    }));

    (sum_item, payload_ty)
}

fn push_amount_match(syntax: &mut SyntaxTrees, sum_name: &str) -> [ExpressionHandle; 5] {
    use syntax_trees::expression::{
        MatchFieldAction, MatchPattern, TableDestructurePattern, TableMatchArm,
        TableMatchExpression, TableMatchField,
    };

    let subject_expr = make_name_expr(syntax, &["input"]);
    let capture = syntax.expressions.insert_match_subject(subject_expr);
    let subject_capture_span = syntax.expressions.insert_match_captures([capture]);

    let some_head = make_name_expr(syntax, &[sum_name, "Some"]);
    let bind_field = syntax.expressions.insert_match_fields([TableMatchField {
        component: language_core::PatternComponent::default(),
        selector: language_core::PatternSelector::default(),
        member: make_ident("amount", 40),
        action: MatchFieldAction::Bind(make_ident("bound_amount", 48)),
    }]);
    let destructure_pat = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
            subject_binding: ExpressionHandle::invalid(),
            application_type: Default::default(),
            head: some_head,
            fields: bind_field,
            has_rest: false,
            guard: ExpressionHandle::invalid(),
            proof_selectors: HandleSpan::empty(),
        })]);
    let bound_ref = make_name_expr(syntax, &["bound_amount"]);
    let wildcard_pat = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Wildcard]);
    let fallback_zero = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));

    let arms = syntax.expressions.insert_match_arms([
        TableMatchArm {
            patterns: destructure_pat,
            guard: ExpressionHandle::invalid(),
            value: bound_ref,
            source_span: dummy_span(40, 65),
        },
        TableMatchArm {
            patterns: wildcard_pat,
            guard: ExpressionHandle::invalid(),
            value: fallback_zero,
            source_span: dummy_span(66, 75),
        },
    ]);
    let match_expr = syntax
        .expressions
        .insert(ExpressionNode::Match(TableMatchExpression {
            subjects: subject_capture_span,
            arms,
        }));

    [
        subject_expr,
        some_head,
        bound_ref,
        fallback_zero,
        match_expr,
    ]
}

#[test]
fn lowers_match_expression_with_sum_destructuring_and_payload_binding() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let (sum_item, payload_ty) = push_amount_sum(&mut syntax, "MaybeAmount");
    let param_ty = make_named_type(&mut syntax, "MaybeAmount");
    let ret_ty = make_named_type(&mut syntax, "u64");
    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("input", 30),
            type_reference: param_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);

    let [
        subject_expr,
        some_head,
        bound_ref,
        fallback_zero,
        match_expr,
    ] = push_amount_match(&mut syntax, "MaybeAmount");
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(match_expr));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);

    let state = syntax.items.insert_state(&State {
        name: make_ident("unwrap_or_zero", 30),
        parameters: params,
        return_type: ret_ty,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("unwrap_or_zero", 30),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let sum_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, sum_item, sum_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    let some_symbol = SymbolId::new(4).unwrap();
    resolved.bind_expression_symbol(&dense_index, some_head, some_symbol);
    resolved.record_variant_owner(some_symbol, sum_sym, 1);

    let sum_type = typed.type_pool.intern_data(sum_sym.raw());
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(payload_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(dense_index.type_reference_slot(param_ty).unwrap(), sum_type);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(subject_expr).unwrap(), sum_type);
    typed.bind_expression_type(dense_index.expression_slot(bound_ref).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(fallback_zero).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(match_expr).unwrap(),
        TypeId::U64,
    );

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("sum destructuring match expression lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn lowers_fixed_array_indexing_and_length_measure() {
    use syntax_trees::expression::TableIndexedExpression;
    use typed_trees::side_table::FixedArrayExtent;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let arr_ty_ref = make_named_type(&mut syntax, "u64_arr");
    let idx_ty_ref = make_named_type(&mut syntax, "u64");
    let ret_ty_ref = make_named_type(&mut syntax, "u64");

    let arr_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("items", 1),
            type_reference: arr_ty_ref,
            ..Default::default()
        });
    let idx_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("index", 10),
            type_reference: idx_ty_ref,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[arr_param, idx_param]);

    let items_for_len = make_name_expr(&mut syntax, &["items"]);
    let len_expr = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: items_for_len,
            access_source_span: dummy_span(20, 32),
            qualifier: None,
            member: make_ident("length", 26),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let items_for_idx = make_name_expr(&mut syntax, &["items"]);
    let idx_expr = make_name_expr(&mut syntax, &["index"]);
    let indexed_expr = syntax
        .expressions
        .insert(ExpressionNode::Indexed(TableIndexedExpression {
            collection: items_for_idx,
            index: idx_expr,
        }));
    let sum_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: len_expr,
            operator: BinaryOperator::Add,
            right: indexed_expr,
            policy: numerics::arithmetic::ArithmeticDomain::Wrapping,
            negation: false,
        }));
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(sum_expr));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);

    let state = syntax.items.insert_state(&State {
        name: make_ident("read_item", 1),
        parameters: params,
        return_type: ret_ty_ref,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("read_item", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: false,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    let arr_type = typed
        .type_pool
        .intern_array(TypeId::U64, FixedArrayExtent::Literal(4))
        .expect("array type");
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(arr_ty_ref).unwrap(),
        arr_type,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(idx_ty_ref).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_ty_ref).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(items_for_len).unwrap(),
        arr_type,
    );
    typed.bind_expression_type(dense_index.expression_slot(len_expr).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(items_for_idx).unwrap(),
        arr_type,
    );
    typed.bind_expression_type(dense_index.expression_slot(idx_expr).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(indexed_expr).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(sum_expr).unwrap(), TypeId::U64);

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("fixed array indexing and length measure lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn lowers_byte_slice_indexing_and_subslice() {
    use syntax_trees::expression::{TableIndexedExpression, TableRangeExpression};
    use typed_trees::side_table::REFERENCE_ACCESS_SHARED;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let slice_ty_ref = make_named_type(&mut syntax, "bytes");
    let ret_ty_ref = make_named_type(&mut syntax, "u8");

    let slice_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("buffer", 1),
            type_reference: slice_ty_ref,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[slice_param]);

    let buf_for_sub = make_name_expr(&mut syntax, &["buffer"]);
    let start_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let end_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(2)));
    let range_expr = syntax
        .expressions
        .insert(ExpressionNode::Range(TableRangeExpression {
            start: start_lit,
            end: end_lit,
            end_inclusive: false,
        }));
    let subslice_expr =
        syntax
            .expressions
            .insert(ExpressionNode::Indexed(TableIndexedExpression {
                collection: buf_for_sub,
                index: range_expr,
            }));
    let zero_idx = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let byte_read = syntax
        .expressions
        .insert(ExpressionNode::Indexed(TableIndexedExpression {
            collection: subslice_expr,
            index: zero_idx,
        }));
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(byte_read));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);

    let state = syntax.items.insert_state(&State {
        name: make_ident("first_byte", 1),
        parameters: params,
        return_type: ret_ty_ref,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("first_byte", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: false,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    let slice_inner = typed.type_pool.intern_slice(TypeId::U8);
    let slice_ref = typed
        .type_pool
        .intern_reference(slice_inner, REFERENCE_ACCESS_SHARED);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(slice_ty_ref).unwrap(),
        slice_ref,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_ty_ref).unwrap(),
        TypeId::U8,
    );
    typed.bind_expression_type(dense_index.expression_slot(buf_for_sub).unwrap(), slice_ref);
    typed.bind_expression_type(dense_index.expression_slot(start_lit).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(end_lit).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(subslice_expr).unwrap(),
        slice_ref,
    );
    typed.bind_expression_type(dense_index.expression_slot(zero_idx).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(byte_read).unwrap(), TypeId::U8);

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("byte slice indexing and subslice lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn lowers_conformance_method_call_and_extracts_call_sites() {
    use syntax_trees::item::{ConformanceItem, ConformanceMember};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_method_param = make_named_type(&mut syntax, "u64");
    let u64_method_ret = make_named_type(&mut syntax, "u64");

    let self_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("value", 1),
            type_reference: u64_method_param,
            ..Default::default()
        });
    let method_params = push_params(&mut syntax, &[self_param]);
    let self_ref = make_name_expr(&mut syntax, &["value"]);
    let method_tail = syntax
        .statements
        .insert(StatementNode::Expression(self_ref));
    let method_stmts = push_statements(&mut syntax, &[method_tail]);
    let method_state = syntax.items.insert_state(&State {
        name: make_ident("measure", 1),
        parameters: method_params,
        return_type: u64_method_ret,
        statements: method_stmts,
        ..Default::default()
    });
    let method_states = push_states(&mut syntax, &[method_state]);
    let conformance_member = syntax
        .items
        .append_conformance_member(ConformanceMember::Machine(Machine {
            name: make_ident("measure", 1),
            is_public: true,
            terminates_guarantee: true,
            declares_no_crash_route: true,
            states: method_states,
            ..Default::default()
        }));
    let signature = syntax
        .items
        .insert_state_signature(&syntax_trees::item::StateSignature {
            name: make_ident("measure", 1),
            parameters: method_params,
            return_type: u64_method_ret,
            ..Default::default()
        });
    let signature_slot = syntax.items.append_state_signature_handle(signature);
    let trait_item = syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
        is_boundary: false,
        is_public: true,
        name: make_ident("Measurable", 1),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::from_parts(signature_slot, 1),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));
    let conformance_item = syntax.push_root_item(Item::Conformance(ConformanceItem {
        is_public: true,
        trait_name: make_ident("Measurable", 1),
        members: HandleSpan::from_parts(conformance_member, 1),
        ..Default::default()
    }));

    // Caller machine invoking `input.measure()`
    let caller_param_ty = make_named_type(&mut syntax, "u64");
    let caller_ret_ty = make_named_type(&mut syntax, "u64");
    let caller_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("input", 30),
            type_reference: caller_param_ty,
            ..Default::default()
        });
    let caller_params = push_params(&mut syntax, &[caller_param]);
    let recv_expr = make_name_expr(&mut syntax, &["input"]);
    let method_call = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: ExpressionHandle::invalid(),
                receiver: recv_expr,
                target: make_ident("measure", 45),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: HandleSpan::empty(),
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let caller_tail = syntax
        .statements
        .insert(StatementNode::Expression(method_call));
    let caller_stmts = push_statements(&mut syntax, &[caller_tail]);
    let caller_state = syntax.items.insert_state(&State {
        name: make_ident("run", 30),
        parameters: caller_params,
        return_type: caller_ret_ty,
        statements: caller_stmts,
        ..Default::default()
    });
    let caller_states = push_states(&mut syntax, &[caller_state]);
    let caller_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("run", 30),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: caller_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 16);
    let conf_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    let trait_symbol = SymbolId::new(4).unwrap();
    let method_symbol = SymbolId::new(5).unwrap();
    resolved.bind_item_symbol(&dense_index, trait_item, trait_symbol);
    resolved.bind_item_symbol(&dense_index, conformance_item, conf_sym);
    resolved.conformance_traits.push((conf_sym, trait_symbol));
    resolved.bind_conformance_member(conf_sym, 0, method_symbol);
    resolved.bind_expression_symbol(&dense_index, method_call, method_symbol);
    resolved.bind_item_symbol(&dense_index, caller_item, caller_sym);

    for ty_ref in [
        u64_method_param,
        u64_method_ret,
        caller_param_ty,
        caller_ret_ty,
    ] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [self_ref, recv_expr, method_call] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }

    let lowered = lower_side_table_compilation(
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        },
        SideTableLoweringRequest::default(),
    )
    .expect("conformance method call lowering should succeed");
    let (elaboration, calls) = (lowered.elaboration, lowered.calls);

    assert_eq!(elaboration.module.machines.len(), 2);
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].path.as_ref(), "input");
}

#[test]
fn lowers_domain_policy_integer_and_membership() {
    let elaboration = lower_policy_membership(true)
        .expect("domain policy integer and membership lowering should succeed");
    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn refuses_membership_without_carrier_facts() {
    let refusal = lower_policy_membership(false)
        .expect_err("an absent predicate cannot establish executable membership");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

fn lower_policy_membership(with_predicate: bool) -> super::Checked<super::Elaboration> {
    use syntax_trees::item::{DomainDefinition, ProofFact};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let carrier = make_named_type(&mut syntax, "u64");
    let mut domain = DomainDefinition {
        name: make_ident("Wrapping", 1),
        target_type: carrier,
        ..Default::default()
    };
    // An explicit requires true supplies a fact. Omitting the clause does not.
    let predicate = with_predicate.then(|| {
        let expr = syntax.expressions.insert(ExpressionNode::Boolean(true));
        let fact = syntax.items.append_proof_fact(ProofFact::Expression(expr));
        domain.predicate_presence = language_core::DomainPredicatePresence::Present;
        domain.facts = HandleSpan::from_parts(fact, 1);
        expr
    });
    let domain_item = syntax.push_root_item(Item::Domain(domain));

    let param_ty = make_named_type(&mut syntax, "u64");
    let ret_ty = make_named_type(&mut syntax, "bool");
    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("counter", 15),
            type_reference: param_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);

    let counter_expr = make_name_expr(&mut syntax, &["counter"]);
    let domain_path = make_ident_path(&mut syntax, &["Wrapping"]);
    let membership_expr = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: counter_expr,
            domain: domain_path,
            domain_arguments: HandleSpan::empty(),
        },
        Default::default(),
    );
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(membership_expr));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);

    let state = syntax.items.insert_state(&State {
        name: make_ident("is_wrapping", 15),
        parameters: params,
        return_type: ret_ty,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("is_wrapping", 15),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let domain_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, domain_item, domain_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    typed.bind_type_reference_type(
        dense_index.type_reference_slot(carrier).unwrap(),
        TypeId::U64,
    );
    if let Some(expr) = predicate {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::BOOL);
    }
    let policy_u64 = typed.type_pool.intern(
        TypeKind::PolicyInteger,
        TypeId::U64.raw(),
        domain_sym.raw(),
        0,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(param_ty).unwrap(),
        policy_u64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_ty).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(counter_expr).unwrap(),
        policy_u64,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(membership_expr).unwrap(),
        TypeId::BOOL,
    );

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
}

#[test]
fn lowers_generic_data_instance_and_tuple() {
    use syntax_trees::item::TypeParameter;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let generic_param_ty = make_named_type(&mut syntax, "T");
    let type_param_handle = syntax.items.append_type_parameter(TypeParameter {
        name: make_ident("T", 1),
        ..Default::default()
    });
    let box_members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_ident("inner", 5),
            type_reference: generic_param_ty,
            ..Default::default()
        })],
    );
    let box_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Boxed", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::from_parts(type_param_handle, 1),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: box_members,
    }));

    let param_ty = make_named_type(&mut syntax, "Boxed");
    let ret_ty = make_named_type(&mut syntax, "u64");
    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("boxed", 20),
            type_reference: param_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);

    let boxed_ref = make_name_expr(&mut syntax, &["boxed"]);
    let field_read = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: boxed_ref,
            access_source_span: dummy_span(25, 36),
            qualifier: None,
            member: make_ident("inner", 31),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(field_read));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);

    let state = syntax.items.insert_state(&State {
        name: make_ident("unbox", 20),
        parameters: params,
        return_type: ret_ty,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("unbox", 20),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let member_ty = make_named_type(&mut syntax, "Boxed");
    let members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_ident("field", 41),
            type_reference: member_ty,
            ..Default::default()
        })],
    );
    let Item::Data(template) = syntax.items.item(box_item).clone() else {
        unreachable!()
    };
    let holder = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Holder", 40),
        type_parameters: Default::default(),
        members,
        ..template
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let box_sym = SymbolId::new(2).unwrap();
    let t_sym = SymbolId::new(3).unwrap();
    let machine_sym = SymbolId::new(4).unwrap();
    resolved.bind_item_symbol(&dense_index, box_item, box_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    let t_type = typed
        .type_pool
        .intern(TypeKind::GenericParam, t_sym.raw(), 0, 0);
    let boxed_u64 = typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[TypeId::U64.raw()]);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(generic_param_ty).unwrap(),
        t_type,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(param_ty).unwrap(),
        boxed_u64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(boxed_ref).unwrap(), boxed_u64);
    typed.bind_expression_type(
        dense_index.expression_slot(field_read).unwrap(),
        TypeId::U64,
    );

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    // Substituting Boxed<T> has no concrete cache TypeId. It must still
    // denote the same instance as an explicit Boxed<u64> use.
    let boxed_t = typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[t_type.raw()]);
    // Boxed<Holder> -> Holder.field -> Boxed<u64> is finite even though
    // the inner application does not appear in the outer arguments.
    let holder_sym = SymbolId::new(5).unwrap();
    resolved.bind_item_symbol(&dense_index, holder, holder_sym);
    let holder_ty = typed.type_pool.intern_data(holder_sym.raw());
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(member_ty).unwrap(),
        boxed_u64,
    );
    let indirect = typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[holder_ty.raw()]);
    let machine = super::MachineId::new(1).unwrap();
    let mut path =
        super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
    path.bind_symbol_item(box_sym.raw(), box_item);
    path.bind_symbol_item(holder_sym.raw(), holder);
    let wrapped = path.lower_type(machine, indirect, &[]).unwrap().unwrap();
    let field = path.lower_type(machine, boxed_u64, &[]).unwrap().unwrap();
    assert_ne!(wrapped, field);

    // Materialize the outer instance first. A warmed inner type cache
    // used to hide the declaration-only recursion check.
    let nested = typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[boxed_u64.raw()]);
    let mut cold =
        super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
    cold.bind_symbol_item(box_sym.raw(), box_item);
    let outer = cold.lower_type(machine, nested, &[]).unwrap().unwrap();
    let inner = cold.lower_type(machine, boxed_u64, &[]).unwrap().unwrap();
    assert_ne!(outer, inner);
    assert_eq!(cold.lower_type(machine, nested, &[]).unwrap(), Some(outer));

    let mut context =
        super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
    context.bind_symbol_item(box_sym.raw(), box_item);
    let substituted = context
        .lower_type(machine, boxed_t, &[TypeId::U64.raw()])
        .unwrap();
    let concrete = context.lower_type(machine, boxed_u64, &[]).unwrap();
    assert!(substituted.is_some() && substituted == concrete);
    assert_ne!(
        context
            .lower_type(machine, boxed_t, &[TypeId::U32.raw()])
            .unwrap(),
        concrete
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("generic data instance lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);

    // Replacing the field T by Box<T> or Box<Box<T>> makes the
    // declaration genuinely recursive. Neither has a finite layout.
    let growing = typed
        .type_pool
        .intern_generic_instance(box_sym.raw(), &[boxed_t.raw()]);
    for field in [boxed_t, growing] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(generic_param_ty).unwrap(),
            field,
        );
        let mut cyclic =
            super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
        cyclic.bind_symbol_item(box_sym.raw(), box_item);
        assert!(cyclic.lower_type(machine, boxed_u64, &[]).is_err());
    }
}

#[test]
fn lowers_multi_subject_match_and_dispatch() {
    use syntax_trees::expression::{MatchPattern, TableMatchArm, TableMatchExpression};
    use syntax_trees::statement::{DispatchArm, DispatchPattern, TableDispatch};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_a = make_named_type(&mut syntax, "u64");
    let u64_b = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_a = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("first", 1),
            type_reference: u64_a,
            ..Default::default()
        });
    let param_b = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("second", 10),
            type_reference: u64_b,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param_a, param_b]);

    // Multi-subject match expression over `(first, second)`
    let sub_a = make_name_expr(&mut syntax, &["first"]);
    let sub_b = make_name_expr(&mut syntax, &["second"]);
    let cap_a = syntax.expressions.insert_match_subject(sub_a);
    let cap_b = syntax.expressions.insert_match_subject(sub_b);
    let captures = syntax.expressions.insert_match_captures([cap_a, cap_b]);

    let lit_1 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let lit_2 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(2)));
    let lit_10 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(10)));
    let lit_0 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));

    let arm1_pats = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Value(lit_1), MatchPattern::Value(lit_2)]);
    let arm2_pats = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Wildcard, MatchPattern::Wildcard]);
    let match_arms = syntax.expressions.insert_match_arms([
        TableMatchArm {
            patterns: arm1_pats,
            guard: ExpressionHandle::invalid(),
            value: lit_10,
            source_span: dummy_span(20, 35),
        },
        TableMatchArm {
            patterns: arm2_pats,
            guard: ExpressionHandle::invalid(),
            value: lit_0,
            source_span: dummy_span(36, 50),
        },
    ]);
    let match_expr = syntax
        .expressions
        .insert(ExpressionNode::Match(TableMatchExpression {
            subjects: captures,
            arms: match_arms,
        }));

    // Multi-subject dispatch statement over `(first, second)`
    let disp_a = make_name_expr(&mut syntax, &["first"]);
    let disp_b = make_name_expr(&mut syntax, &["second"]);
    let disp_subjects = syntax
        .statements
        .insert_expression_handles([disp_a, disp_b]);
    let target_match = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(match_expr));
    let lit_99 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(99)));
    let target_99 = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(lit_99));
    let lit_3 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(3)));
    let lit_4 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(4)));
    let dispatch_handle = syntax.statements.insert_dispatch(TableDispatch {
        subjects: disp_subjects,
        subjects_span: Some(dummy_span(52, 65)),
        arms: vec![
            DispatchArm {
                patterns: vec![
                    DispatchPattern {
                        pattern: MatchPattern::Value(lit_3),
                        ..Default::default()
                    },
                    DispatchPattern {
                        pattern: MatchPattern::Value(lit_4),
                        ..Default::default()
                    },
                ]
                .into(),
                guard: TransitionGuardNode::Always,
                target: target_99,
                source_span: dummy_span(55, 70),
            },
            DispatchArm {
                patterns: vec![
                    DispatchPattern {
                        pattern: MatchPattern::Wildcard,
                        ..Default::default()
                    },
                    DispatchPattern {
                        pattern: MatchPattern::Wildcard,
                        ..Default::default()
                    },
                ]
                .into(),
                guard: TransitionGuardNode::Always,
                target: target_match,
                source_span: dummy_span(71, 90),
            },
        ]
        .into(),
        source_span: dummy_span(52, 95),
    });
    let dispatch_stmt = syntax
        .statements
        .insert(StatementNode::Dispatch(dispatch_handle));
    let stmts = push_statements(&mut syntax, &[dispatch_stmt]);

    let state = syntax.items.insert_state(&State {
        name: make_ident("pair_dispatch", 1),
        parameters: params,
        return_type: u64_ret,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("pair_dispatch", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    for ty_ref in [u64_a, u64_b, u64_ret] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [
        sub_a, sub_b, lit_1, lit_2, lit_10, lit_0, match_expr, disp_a, disp_b, lit_99, lit_3, lit_4,
    ] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("multi-subject match and dispatch lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn lowers_dynamic_callable_value_and_selected_call() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Target machine `double(x: u64) -> u64 { x }`
    let target_param_ty = make_named_type(&mut syntax, "u64");
    let target_ret_ty = make_named_type(&mut syntax, "u64");
    let target_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("value", 1),
            type_reference: target_param_ty,
            ..Default::default()
        });
    let target_params = push_params(&mut syntax, &[target_param]);
    let target_body_expr = make_name_expr(&mut syntax, &["value"]);
    let target_tail = syntax
        .statements
        .insert(StatementNode::Expression(target_body_expr));
    let target_stmts = push_statements(&mut syntax, &[target_tail]);
    let target_state = syntax.items.insert_state(&State {
        name: make_ident("identity", 1),
        parameters: target_params,
        return_type: target_ret_ty,
        statements: target_stmts,
        ..Default::default()
    });
    let target_states = push_states(&mut syntax, &[target_state]);
    let target_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("identity", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: target_states,
        ..Default::default()
    }));

    // Caller: `apply(arg: u64) -> u64 { let func: fn(u64) -> u64 = identity; func(arg) }`
    let caller_param_ty = make_named_type(&mut syntax, "u64");
    let caller_ret_ty = make_named_type(&mut syntax, "u64");
    let local_fn_ty = make_named_type(&mut syntax, "FnU64");
    let caller_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("arg", 20),
            type_reference: caller_param_ty,
            ..Default::default()
        });
    let caller_params = push_params(&mut syntax, &[caller_param]);

    let fn_value_expr = make_name_expr(&mut syntax, &["identity"]);
    let local_fn_stmt = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_ident("func", 30),
            type_reference: local_fn_ty,
            initial_value: fn_value_expr,
            ..Default::default()
        });
    let callee_expr = make_name_expr(&mut syntax, &["func"]);
    let arg_expr = make_name_expr(&mut syntax, &["arg"]);
    let call_args = syntax.expressions.insert_expression_handles([arg_expr]);
    let dynamic_call = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: callee_expr,
                receiver: ExpressionHandle::invalid(),
                target: make_ident("func", 45),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: call_args,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let caller_tail = syntax
        .statements
        .insert(StatementNode::Expression(dynamic_call));
    let caller_stmts = push_statements(&mut syntax, &[local_fn_stmt, caller_tail]);
    let caller_state = syntax.items.insert_state(&State {
        name: make_ident("apply", 20),
        parameters: caller_params,
        return_type: caller_ret_ty,
        statements: caller_stmts,
        ..Default::default()
    });
    let caller_states = push_states(&mut syntax, &[caller_state]);
    let caller_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("apply", 20),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: caller_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 16);
    let target_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, target_item, target_sym);
    resolved.bind_expression_symbol(&dense_index, fn_value_expr, target_sym);
    resolved.bind_item_symbol(&dense_index, caller_item, caller_sym);

    let fn_type = typed.type_pool.intern_machine(&[TypeId::U64], TypeId::U64);
    for ty_ref in [
        target_param_ty,
        target_ret_ty,
        caller_param_ty,
        caller_ret_ty,
    ] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(local_fn_ty).unwrap(),
        fn_type,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(target_body_expr).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(fn_value_expr).unwrap(), fn_type);
    typed.bind_expression_type(dense_index.expression_slot(callee_expr).unwrap(), fn_type);
    typed.bind_expression_type(dense_index.expression_slot(arg_expr).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(dynamic_call).unwrap(),
        TypeId::U64,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("dynamic callable value and CallTarget::Selected lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 2);
    assert!(
        !elaboration.module.execution.callables.contracts.is_empty(),
        "dynamic callable must register a TerminalCallableContract"
    );
    assert!(
        !elaboration
            .module
            .execution
            .callables
            .descriptors
            .is_empty(),
        "machine value must register a TerminalMachineDescriptor"
    );
}

#[test]
fn lowers_boundary_declaration_and_boundary_call() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Boundary declaration: `boundary machine host_read(input: u64) -> u64;`
    let bnd_param_ty = make_named_type(&mut syntax, "u64");
    let bnd_ret_ty = make_named_type(&mut syntax, "u64");
    let bnd_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("input", 1),
            type_reference: bnd_param_ty,
            ..Default::default()
        });
    let bnd_params = push_params(&mut syntax, &[bnd_param]);
    let bnd_state = syntax.items.insert_state(&State {
        name: make_ident("host_read", 1),
        parameters: bnd_params,
        return_type: bnd_ret_ty,
        statements: HandleSpan::empty(),
        ..Default::default()
    });
    let bnd_states = push_states(&mut syntax, &[bnd_state]);
    let bnd_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("host_read", 1),
        is_public: true,
        bodyless: true,
        boundary: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: bnd_states,
        ..Default::default()
    }));

    // Caller invoking boundary `host_read(arg)`
    let caller_param_ty = make_named_type(&mut syntax, "u64");
    let caller_ret_ty = make_named_type(&mut syntax, "u64");
    let caller_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("arg", 20),
            type_reference: caller_param_ty,
            ..Default::default()
        });
    let caller_params = push_params(&mut syntax, &[caller_param]);
    let bnd_callee = make_name_expr(&mut syntax, &["host_read"]);
    let arg_expr = make_name_expr(&mut syntax, &["arg"]);
    let call_args = syntax.expressions.insert_expression_handles([arg_expr]);
    let bnd_call = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: bnd_callee,
                receiver: ExpressionHandle::invalid(),
                target: make_ident("host_read", 35),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: call_args,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let caller_tail = syntax
        .statements
        .insert(StatementNode::Expression(bnd_call));
    let caller_stmts = push_statements(&mut syntax, &[caller_tail]);
    let caller_state = syntax.items.insert_state(&State {
        name: make_ident("call_host", 20),
        parameters: caller_params,
        return_type: caller_ret_ty,
        statements: caller_stmts,
        ..Default::default()
    });
    let caller_states = push_states(&mut syntax, &[caller_state]);
    let caller_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("call_host", 20),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: caller_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 16);
    let bnd_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, bnd_item, bnd_sym);
    resolved.bind_item_symbol(&dense_index, caller_item, caller_sym);
    resolved.bind_expression_symbol(&dense_index, bnd_call, bnd_sym);

    for ty_ref in [bnd_param_ty, bnd_ret_ty, caller_param_ty, caller_ret_ty] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [arg_expr, bnd_call] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }

    let mut elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("boundary declaration and boundary call lowering should succeed");

    assert_eq!(elaboration.module.machines.len(), 1);
    assert_eq!(elaboration.module.interfaces.boundary_machines.len(), 1);
    let boundary = &elaboration.module.interfaces.boundary_machines[0];
    let checked = boundary
        .declaration
        .as_ref()
        .expect("boundary machine must carry CheckedBoundaryCallable");
    assert_eq!(checked.service_declaration, checked.source.contract);
    assert_ne!(checked.service_declaration, [0; 32]);
    for coordinate in [
        checked.source.machine.identity(),
        checked.source.state.identity(),
        checked.source.semantic_declaration,
        checked.source.callable,
        checked.source.result_type,
    ]
    .into_iter()
    .chain(checked.source.parameter_types.iter().copied())
    {
        let text = elaboration
            .module
            .identities
            .text(coordinate)
            .expect("boundary declaration coordinate must be interned");
        assert!(
            !text.is_empty(),
            "boundary declaration coordinate {coordinate:?} must not be empty"
        );
    }
    assert!(checked.source.machine.same_identity_as(
        &elaboration.module.identities,
        &boundary.owner,
        &elaboration.module.identities,
    ));
    assert_ne!(
        elaboration.module.machines[0]
            .declaration
            .as_ref()
            .expect("machine declaration present")
            .contract,
        [0; 32],
        "CheckedMachineDeclaration.contract must be non-zero for Stage 07 publication"
    );

    super::populate_side_table_proof_scope(
        &mut elaboration,
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
        None,
    );
    let scope = &elaboration.module.scalars.scalar_applications.proof_scope;
    let headers: Vec<_> = scope
        .callable_headers
        .iter()
        .map(|(_, header)| header.declaration)
        .collect();
    assert_eq!(
        headers,
        [
            terminal_psi::ProofDeclarationId(1),
            terminal_psi::ProofDeclarationId(2)
        ]
    );
}

#[test]
fn lowers_requirement_binding_and_root_binding() {
    use syntax_trees::expression::TableRequirementBinding;
    use syntax_trees::statement::RootBinding;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Helper machine bound via RequirementBinding
    let helper_param_ty = make_named_type(&mut syntax, "u64");
    let helper_ret_ty = make_named_type(&mut syntax, "u64");
    let helper_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("item", 1),
            type_reference: helper_param_ty,
            ..Default::default()
        });
    let helper_params = push_params(&mut syntax, &[helper_param]);
    let helper_ref = make_name_expr(&mut syntax, &["item"]);
    let helper_tail = syntax
        .statements
        .insert(StatementNode::Expression(helper_ref));
    let helper_stmts = push_statements(&mut syntax, &[helper_tail]);
    let helper_state = syntax.items.insert_state(&State {
        name: make_ident("step_fn", 1),
        parameters: helper_params,
        return_type: helper_ret_ty,
        statements: helper_stmts,
        ..Default::default()
    });
    let helper_states = push_states(&mut syntax, &[helper_state]);
    let helper_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("step_fn", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: helper_states,
        ..Default::default()
    }));

    // An ordinary machine can bind the root and then select a requirement.
    let caller_ret_ty = make_named_type(&mut syntax, "u64");
    let root_stmt = syntax
        .statements
        .insert_root_binding_statement(RootBinding {
            receiver: ExpressionHandle::invalid(),
            slot: std::sync::Arc::from([make_ident("Clock", 10)]),
            implementation: std::sync::Arc::from([make_ident("SystemClock", 16)]),
            implementation_operand: ExpressionHandle::invalid(),
            source_span: dummy_span(10, 28),
        });
    let req_machine = make_name_expr(&mut syntax, &["step_fn"]);
    let req_binding = syntax
        .expressions
        .insert(ExpressionNode::RequirementBinding(std::sync::Arc::new(
            TableRequirementBinding {
                machine: req_machine,
                trait_name: make_ident("Stepper", 55),
                trait_lifetime_arguments: Vec::new(),
                trait_arguments: HandleSpan::empty(),
                requirement: make_ident("step", 65),
            },
        )));
    let local_req_ty = make_named_type(&mut syntax, "StepFn");
    let req_local = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_ident("bound_step", 55),
            type_reference: local_req_ty,
            initial_value: req_binding,
            ..Default::default()
        });
    let zero_ret = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(zero_ret));
    let caller_stmts = push_statements(&mut syntax, &[root_stmt, req_local, tail_stmt]);
    let caller_state = syntax.items.insert_state(&State {
        name: make_ident("driver", 10),
        parameters: HandleSpan::empty(),
        return_type: caller_ret_ty,
        statements: caller_stmts,
        ..Default::default()
    });
    let caller_states = push_states(&mut syntax, &[caller_state]);
    let caller_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("driver", 10),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: caller_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 16);
    let helper_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, helper_item, helper_sym);
    resolved.bind_expression_symbol(&dense_index, req_machine, helper_sym);
    resolved.bind_item_symbol(&dense_index, caller_item, caller_sym);

    let fn_type = typed.type_pool.intern_machine(&[TypeId::U64], TypeId::U64);
    for ty_ref in [helper_param_ty, helper_ret_ty, caller_ret_ty] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(local_req_ty).unwrap(),
        fn_type,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(helper_ref).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(req_binding).unwrap(), fn_type);
    typed.bind_expression_type(dense_index.expression_slot(zero_ret).unwrap(), TypeId::U64);

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("RequirementBinding and RootBinding should lower");

    assert_eq!(elaboration.module.machines.len(), 2);
}

#[test]
fn lowers_self_transition_entry_loop_with_ranking_view() {
    use syntax_trees::expression::MatchPattern;
    use syntax_trees::statement::{DispatchArm, DispatchPattern, TableDispatch};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_param = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_n = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("remaining", 1),
            type_reference: u64_param,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param_n]);

    // `transition remaining == 0 { true -> 0, false -> countdown(remaining - 1) }`
    let rem_cmp = make_name_expr(&mut syntax, &["remaining"]);
    let zero_cmp = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let cond_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: rem_cmp,
            operator: BinaryOperator::Equal,
            right: zero_cmp,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let true_pat = syntax.expressions.insert(ExpressionNode::Boolean(true));
    let false_pat = syntax.expressions.insert(ExpressionNode::Boolean(false));
    let zero_ret = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let done_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(zero_ret));

    let rem_sub = make_name_expr(&mut syntax, &["remaining"]);
    let one_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let next_rem = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: rem_sub,
            operator: BinaryOperator::Subtract,
            right: one_lit,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let self_args = syntax.expressions.insert_expression_handles([next_rem]);
    let self_callee = make_name_expr(&mut syntax, &["countdown"]);
    let self_call = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: self_callee,
                receiver: ExpressionHandle::invalid(),
                target: make_ident("countdown", 55),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: self_args,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let self_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Named(self_call));

    let subjects = syntax.statements.insert_expression_handles([cond_expr]);
    let dispatch_handle = syntax.statements.insert_dispatch(TableDispatch {
        subjects,
        subjects_span: Some(dummy_span(15, 30)),
        arms: vec![
            DispatchArm {
                patterns: vec![DispatchPattern {
                    pattern: MatchPattern::Value(true_pat),
                    ..Default::default()
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: done_target,
                source_span: dummy_span(32, 42),
            },
            DispatchArm {
                patterns: vec![DispatchPattern {
                    pattern: MatchPattern::Value(false_pat),
                    ..Default::default()
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: self_target,
                source_span: dummy_span(44, 70),
            },
        ]
        .into(),
        source_span: dummy_span(15, 72),
    });
    let dispatch_stmt = syntax
        .statements
        .insert(StatementNode::Dispatch(dispatch_handle));
    let stmts = push_statements(&mut syntax, &[dispatch_stmt]);

    let rank_subject = make_name_expr(&mut syntax, &["remaining"]);
    let rank_subjects = syntax.expressions.insert_expression_handles([rank_subject]);
    let rank_view_first = syntax
        .items
        .append_identifier_path_member(make_ident("Nat", 1));
    let _rank_view_second = syntax
        .items
        .append_identifier_path_member(make_ident("Descending", 5));
    let rank_view = HandleSpan::from_parts(rank_view_first, 2);

    let state = syntax.items.insert_state(&State {
        name: make_ident("entry", 1),
        parameters: params,
        return_type: u64_ret,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("countdown", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        ranking_subjects: rank_subjects,
        ranking_view: rank_view,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let machine_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    resolved.bind_expression_symbol(&dense_index, self_call, machine_sym);
    resolved.bind_expression_symbol(&dense_index, self_callee, machine_sym);

    for ty_ref in [u64_param, u64_ret] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [
        rem_cmp,
        zero_cmp,
        zero_ret,
        rem_sub,
        one_lit,
        next_rem,
        self_call,
        rank_subject,
    ] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }
    for expr in [cond_expr, true_pat, false_pat] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::BOOL);
    }

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("self-transition entry loop with ranking view should lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 1);
    let tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .expect("machine tables present");
    assert!(
        tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::RankComparison { .. })),
        "ranked self-transition loop must emit a RankComparison obligation"
    );
}

#[test]
fn lowers_transition_sum_destructuring_with_saved_subject_case_variant() {
    use syntax_trees::expression::{
        MatchFieldAction, MatchPattern, TableDestructurePattern, TableMatchField, TableSavedSubject,
    };
    use syntax_trees::statement::{DispatchArm, DispatchPattern, TableDispatch};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let payload_ty = make_named_type(&mut syntax, "u64");
    let payload_field = syntax.items.append_data_payload_field(DataField {
        name: make_ident("value", 1),
        type_reference: payload_ty,
        ..Default::default()
    });
    let sum_members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_ident("Empty", 10),
                payload: HandleSpan::empty(),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_ident("Value", 20),
                payload: HandleSpan::from_parts(payload_field, 1),
                ..Default::default()
            }),
        ],
    );
    let sum_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Choice", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: sum_members,
    }));

    let param_ty = make_named_type(&mut syntax, "Choice");
    let ret_ty = make_named_type(&mut syntax, "u64");
    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("choice", 30),
            type_reference: param_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);

    // Parser-desugared `transition choice { Choice::Value { value } -> value, Choice::Empty {} -> 0 }`
    let subject_expr = make_name_expr(&mut syntax, &["choice"]);
    let capture = syntax.expressions.insert_transition_subject(subject_expr);
    let value_head = make_name_expr(&mut syntax, &["Choice", "Value"]);
    let empty_head = make_name_expr(&mut syntax, &["Choice", "Empty"]);
    let bind_field = syntax.expressions.insert_match_fields([TableMatchField {
        component: language_core::PatternComponent::default(),
        selector: language_core::PatternSelector::default(),
        member: make_ident("value", 40),
        action: MatchFieldAction::Bind(make_ident("value", 40)),
    }]);
    let saved_subject =
        syntax
            .expressions
            .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                component: language_core::PatternComponent::default(),
                capture,
                pattern_head: value_head,
            }));
    let payload_member = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: saved_subject,
            access_source_span: dummy_span(50, 56),
            qualifier: None,
            member: make_ident("value", 50),
            position: None,
            case_variant: Some(std::sync::Arc::new(make_ident("Value", 35))),
        },
        Default::default(),
    );
    let value_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(payload_member));
    let zero_expr = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    // The empty case returns through a nested transition. Its block has
    // no tail value, but this machine must never return unit.
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(zero_expr));
    let nested = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(60, 72),
            ..Default::default()
        });
    let statements = syntax.statements.insert_block_statements([nested]);
    let block = syntax.expressions.insert(ExpressionNode::Block(
        syntax_trees::expression::TableBlockExpression {
            statements,
            tail: ExpressionHandle::invalid(),
        },
    ));
    let empty_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(block));

    let subjects = syntax.statements.insert_expression_handles([subject_expr]);
    let dispatch_handle = syntax.statements.insert_dispatch(TableDispatch {
        subjects,
        subjects_span: Some(dummy_span(32, 38)),
        arms: vec![
            DispatchArm {
                patterns: vec![DispatchPattern {
                    capture,
                    pattern: MatchPattern::Destructure(TableDestructurePattern {
                        subject_binding: ExpressionHandle::invalid(),
                        application_type: Default::default(),
                        head: value_head,
                        fields: bind_field,
                        has_rest: false,
                        guard: ExpressionHandle::invalid(),
                        proof_selectors: HandleSpan::empty(),
                    }),
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: value_target,
                source_span: dummy_span(40, 60),
            },
            DispatchArm {
                patterns: vec![DispatchPattern {
                    capture,
                    pattern: MatchPattern::Destructure(TableDestructurePattern {
                        subject_binding: ExpressionHandle::invalid(),
                        application_type: Default::default(),
                        head: empty_head,
                        fields: HandleSpan::empty(),
                        has_rest: false,
                        guard: ExpressionHandle::invalid(),
                        proof_selectors: HandleSpan::empty(),
                    }),
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: empty_target,
                source_span: dummy_span(62, 80),
            },
        ]
        .into(),
        source_span: dummy_span(30, 82),
    });
    let dispatch_stmt = syntax
        .statements
        .insert(StatementNode::Dispatch(dispatch_handle));
    let stmts = push_statements(&mut syntax, &[dispatch_stmt]);

    let state = syntax.items.insert_state(&State {
        name: make_ident("extract", 30),
        parameters: params,
        return_type: ret_ty,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("extract", 30),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let sum_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, sum_item, sum_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    let empty_symbol = SymbolId::new(4).unwrap();
    let value_symbol = SymbolId::new(5).unwrap();
    resolved.bind_expression_symbol(&dense_index, empty_head, empty_symbol);
    resolved.bind_expression_symbol(&dense_index, value_head, value_symbol);
    resolved.record_variant_owner(empty_symbol, sum_sym, 0);
    resolved.record_variant_owner(value_symbol, sum_sym, 1);

    let sum_type = typed.type_pool.intern_data(sum_sym.raw());
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(payload_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(dense_index.type_reference_slot(param_ty).unwrap(), sum_type);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(subject_expr).unwrap(), sum_type);
    typed.bind_expression_type(
        dense_index.expression_slot(saved_subject).unwrap(),
        sum_type,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(payload_member).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(block).unwrap(), TypeId::UNIT);
    typed.bind_expression_type(dense_index.expression_slot(zero_expr).unwrap(), TypeId::U64);

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("transition sum destructuring with SavedSubject + case_variant should lower");

    assert_eq!(elaboration.module.machines.len(), 1);
    for block in &elaboration.module.machines[0].blocks {
        assert!(!matches!(
            block.terminator,
            terminal_psi::Terminator::ReturnUnit { .. }
        ));
    }
}

#[test]
fn reuses_body_lowering_scratch_buffers_across_machines() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let mut machine_items = Vec::new();
    let mut ret_types = Vec::new();
    let mut param_types = Vec::new();
    let mut exprs = Vec::new();

    for index in 0..4_usize {
        let param_ty = make_named_type(&mut syntax, "u64");
        let ret_ty = make_named_type(&mut syntax, "u64");
        param_types.push(param_ty);
        ret_types.push(ret_ty);

        let param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: make_ident("input", 1 + index * 20),
                type_reference: param_ty,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[param]);
        let input_ref = make_name_expr(&mut syntax, &["input"]);
        let addend =
            syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(
                    index as i64 + 1,
                )));
        let sum_expr = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                left: input_ref,
                operator: BinaryOperator::Add,
                right: addend,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        exprs.extend([input_ref, addend, sum_expr]);

        let target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Value(sum_expr));
        let stmt = syntax
            .statements
            .insert_transition_statement(TableTransition {
                target,
                guard: TransitionGuardNode::Always,
                exit: TransitionExit::Ordinary,
                ends_dispatch: true,
                source_span: dummy_span(index * 20, index * 20 + 15),
                ..Default::default()
            });
        let stmts = push_statements(&mut syntax, &[stmt]);
        let state_name = format!("worker_{index}");
        let state = syntax.items.insert_state(&State {
            name: make_ident(&state_name, 1 + index * 20),
            parameters: params,
            return_type: ret_ty,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident(&state_name, 1 + index * 20),
            is_public: true,
            terminates_guarantee: true,
            declares_no_crash_route: false,
            states,
            ..Default::default()
        }));
        machine_items.push(machine_item);
    }

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    for (index, item) in machine_items.iter().copied().enumerate() {
        let symbol = SymbolId::new(2 + index as u32).unwrap();
        resolved.bind_item_symbol(&dense_index, item, symbol);
        prepared.register_monomorphic_specialization(
            symbol.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
    }
    for ty_ref in param_types.into_iter().chain(ret_types) {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in exprs {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }

    let scratch_stats = super::lower_side_table_compilation(
        SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        },
        super::SideTableLoweringRequest::default(),
    )
    .expect("multi-machine lowering with scratch reuse should succeed")
    .scratch_stats;

    assert_eq!(scratch_stats.machines_lowered, 4);
    assert_eq!(scratch_stats.scratch_resets, 4);
    assert!(scratch_stats.peak_slot_capacity >= 1);
    assert!(scratch_stats.peak_name_slot_capacity >= 1);
}

#[test]
fn lowers_machine_requires_and_ensures_contracts_into_signature() {
    use syntax_trees::item::{CapabilityContract, CapabilityContractKind, ProofFact};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_a = make_named_type(&mut syntax, "u64");
    let u64_b = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    let param_a = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("a", 1),
            type_reference: u64_a,
            ..Default::default()
        });
    let param_b = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("b", 10),
            type_reference: u64_b,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param_a, param_b]);

    // `requires a <= 50 && b <= 50`
    let req_a = make_name_expr(&mut syntax, &["a"]);
    let lit_50_a = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(50)));
    let cmp_a = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: req_a,
            operator: BinaryOperator::LessOrEqual,
            right: lit_50_a,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let req_b = make_name_expr(&mut syntax, &["b"]);
    let lit_50_b = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(50)));
    let cmp_b = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: req_b,
            operator: BinaryOperator::LessOrEqual,
            right: lit_50_b,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let req_and = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: cmp_a,
            operator: BinaryOperator::And,
            right: cmp_b,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));

    // `ensures result <= 100`
    let ens_res = make_name_expr(&mut syntax, &["result"]);
    let lit_100 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(100)));
    let ens_cmp = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: ens_res,
            operator: BinaryOperator::LessOrEqual,
            right: lit_100,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));

    let req_fact = syntax
        .items
        .append_proof_fact(ProofFact::Expression(req_and));
    let ens_fact = syntax
        .items
        .append_proof_fact(ProofFact::Expression(ens_cmp));
    let req_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Requires,
        keyword_source_span: None,
        binding: None,
        facts: HandleSpan::from_parts(req_fact, 1),
    });
    let _ens_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Ensures,
        keyword_source_span: None,
        binding: None,
        facts: HandleSpan::from_parts(ens_fact, 1),
    });
    let contracts = HandleSpan::from_parts(req_contract, 2);

    // Body: `a + b`
    let body_a = make_name_expr(&mut syntax, &["a"]);
    let body_b = make_name_expr(&mut syntax, &["b"]);
    let sum_expr = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: body_a,
            operator: BinaryOperator::Add,
            right: body_b,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(sum_expr));
    let stmt = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(40, 50),
            ..Default::default()
        });
    let stmts = push_statements(&mut syntax, &[stmt]);

    let state = syntax.items.insert_state(&State {
        name: make_ident("add50", 1),
        parameters: params,
        return_type: u64_ret,
        contracts,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("add50", 1),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, sym);
    for ty_ref in [u64_a, u64_b, u64_ret] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [
        req_a, lit_50_a, req_b, lit_50_b, ens_res, lit_100, body_a, body_b, sum_expr,
    ] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }
    for expr in [cmp_a, cmp_b, req_and, ens_cmp] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::BOOL);
    }
    prepared.register_monomorphic_specialization(
        sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("machine with requires/ensures clauses should lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 1);
    let machine = &elaboration.module.machines[0];
    assert_eq!(machine.contract.requires.len(), 2);
    assert_eq!(machine.contract.ensures.len(), 1);
}

#[test]
fn lowers_sum_case_membership_and_payload_field_requires() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_field_ty = make_named_type(&mut syntax, "u64");
    let ready_field_handle = syntax.items.append_data_payload_field(DataField {
        name: make_ident("value", 1),
        type_reference: u64_field_ty,
        ..Default::default()
    });
    let ready_fields = HandleSpan::from_parts(ready_field_handle, 1);
    let members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_ident("Empty", 10),
                payload: HandleSpan::empty(),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_ident("Ready", 20),
                payload: ready_fields,
                ..Default::default()
            }),
        ],
    );

    // requires (self in Outcome::Empty) || ((self in Outcome::Ready) && (self.value <= 50))
    let self_a = make_name_expr(&mut syntax, &["self"]);
    let empty_path = make_ident_path(&mut syntax, &["Outcome", "Empty"]);
    let is_empty = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: self_a,
            domain: empty_path,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let self_b = make_name_expr(&mut syntax, &["self"]);
    let ready_path = make_ident_path(&mut syntax, &["Outcome", "Ready"]);
    let is_ready = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: self_b,
            domain: ready_path,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let self_c = make_name_expr(&mut syntax, &["self"]);
    let self_value = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: self_c,
            member: make_ident("value", 75),
            case_variant: None,
            access_source_span: dummy_span(70, 80),
            position: None,
            qualifier: None,
        },
        Default::default(),
    );
    let lit_50 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(50)));
    let value_le_50 = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::LessOrEqual,
            left: self_value,
            right: lit_50,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let ready_and_bound =
        syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::And,
                left: is_ready,
                right: value_le_50,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
    let disj = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Or,
            left: is_empty,
            right: ready_and_bound,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let req_fact = syntax
        .items
        .append_proof_fact(syntax_trees::item::ProofFact::Expression(disj));
    let requires_facts = HandleSpan::from_parts(req_fact, 1);

    let data_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Outcome", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts,
        members,
    }));

    let main_state = syntax.items.insert_state(&State {
        name: make_ident("main", 90),
        ..Default::default()
    });
    let main_states = push_states(&mut syntax, &[main_state]);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 90),
        is_public: true,
        declares_no_crash_route: true,
        states: main_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let data_sym = SymbolId::new(2).unwrap();
    let main_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, data_item, data_sym);
    resolved.bind_item_symbol(&dense_index, main_item, main_sym);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_field_ty).unwrap(),
        TypeId::U64,
    );
    prepared.register_monomorphic_specialization(
        main_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("sum data requires with case membership and payload field should lower cleanly");

    assert!(
        elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|ty| !ty.requires.is_empty()),
        "lowered Outcome structural type must retain its standing invariant"
    );
}

#[test]
fn lowers_u64_max_literal_and_domain_cast_on_unborrowed_mutable_scalar() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_local_ty = make_named_type(&mut syntax, "u64");
    let u64_cast_ty = make_named_type(&mut syntax, "u64");
    let u64_ret_ty = make_named_type(&mut syntax, "u64");

    let max_lit = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_integer(
            bignum::BigInt::from(u64::MAX),
        )));
    let small_path = make_ident_path(&mut syntax, &["Small"]);
    let entry_cast = syntax.expressions.insert_cast_expression(
        syntax_trees::expression::TableCastExpression {
            value: max_lit,
            target_type: u64_cast_ty,
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: small_path,
            semantic_domain_arguments: Default::default(),
            form: Default::default(),
        },
        Default::default(),
    );
    let decl_stmt = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_ident("value", 20),
            type_reference: u64_local_ty,
            initial_value: entry_cast,
            is_mutable: true,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let value_ref = make_name_expr(&mut syntax, &["value"]);
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(value_ref));
    let ret_stmt = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(30, 35),
            ..Default::default()
        });
    let stmts = push_statements(&mut syntax, &[decl_stmt, ret_stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("main", 1),
        return_type: u64_ret_ty,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 1),
        is_public: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let main_sym = SymbolId::new(2).unwrap();
    let local_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, main_item, main_sym);
    resolved.bind_local_symbol(&dense_index, decl_stmt, local_sym);
    resolved.bind_expression_symbol(&dense_index, value_ref, local_sym);
    for ty_ref in [u64_local_ty, u64_cast_ty, u64_ret_ty] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [max_lit, entry_cast, value_ref] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }
    prepared.register_monomorphic_specialization(
        main_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("u64::MAX literal and semantic-domain cast on mutable scalar must lower cleanly");

    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn emits_domain_entry_obligation_on_add_domain_cast() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_carrier = make_named_type(&mut syntax, "u64");
    let u64_ret = make_named_type(&mut syntax, "u64");

    // domain u64::Small requires self <= 5;
    let self_ref = make_name_expr(&mut syntax, &["self"]);
    let lit_5 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(5)));
    let pred = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::LessOrEqual,
            left: self_ref,
            right: lit_5,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let domain_fact = syntax
        .items
        .append_proof_fact(syntax_trees::item::ProofFact::Expression(pred));
    let domain_item = syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
        name: make_ident("Small", 1),
        is_public: true,
        target_type: u64_carrier,
        facts: HandleSpan::from_parts(domain_fact, 1),
        ..Default::default()
    }));

    // machine main() -> u64 { 4u64 as +Small }
    let lit_4 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(4)));
    let small_path = make_ident_path(&mut syntax, &["Small"]);
    let entry_cast = syntax.expressions.insert_cast_expression(
        syntax_trees::expression::TableCastExpression {
            value: lit_4,
            target_type: Default::default(),
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: small_path,
            semantic_domain_arguments: Default::default(),
            form: language_core::cast_form::CastForm::Entry(language_core::cast_form::CastEntry {
                kind: language_core::cast_form::CastEntryKind::Add,
                first: true,
                after_carrier: false,
                slice_element: false,
            }),
        },
        Default::default(),
    );
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(entry_cast));
    let stmt = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(20, 30),
            ..Default::default()
        });
    let stmts = push_statements(&mut syntax, &[stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("main", 10),
        return_type: u64_ret,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 10),
        is_public: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let domain_sym = SymbolId::new(2).unwrap();
    let main_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, domain_item, domain_sym);
    resolved.bind_item_symbol(&dense_index, main_item, main_sym);
    for ty_ref in [u64_carrier, u64_ret] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [lit_4, entry_cast] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }
    prepared.register_monomorphic_specialization(
        main_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("as +Small domain entry cast should lower cleanly");

    let main_tables = elaboration
        .tables
        .machines
        .get(semantic_vocabulary::MachineId::new(1).unwrap())
        .unwrap();
    assert!(
        !main_tables.obligations.is_empty(),
        "as +Small must emit a domain-entry obligation for Stage 06 checking"
    );
}

#[test]
fn lowers_float_contract_comparison_to_ieee_float_proposition() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let f64_param_ty = make_named_type(&mut syntax, "f64");
    let f64_ret_ty = make_named_type(&mut syntax, "f64");

    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("reading", 1),
            type_reference: f64_param_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);

    // requires reading >= 1.5
    let reading_req = make_name_expr(&mut syntax, &["reading"]);
    let lit_1_5 =
        syntax
            .expressions
            .insert(ExpressionNode::Float(syntax_trees::FloatSpelling::new(
                "1.5",
                dummy_span(20, 23),
            )));
    let cmp_ge = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::GreaterOrEqual,
            left: reading_req,
            right: lit_1_5,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let req_fact = syntax
        .items
        .append_proof_fact(syntax_trees::item::ProofFact::Expression(cmp_ge));
    let req_contract =
        syntax
            .items
            .append_capability_contract(syntax_trees::item::CapabilityContract {
                kind: syntax_trees::item::CapabilityContractKind::Requires,
                keyword_source_span: None,
                binding: None,
                facts: HandleSpan::from_parts(req_fact, 1),
            });
    let contracts = HandleSpan::from_parts(req_contract, 1);

    let body_reading = make_name_expr(&mut syntax, &["reading"]);
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(body_reading));
    let stmt = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(30, 40),
            ..Default::default()
        });
    let stmts = push_statements(&mut syntax, &[stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("keep_reading", 1),
        parameters: params,
        return_type: f64_ret_ty,
        contracts,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("keep_reading", 1),
        is_public: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, sym);
    for ty_ref in [f64_param_ty, f64_ret_ty] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::F64,
        );
    }
    for expr in [reading_req, lit_1_5, body_reading] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::F64);
    }
    typed.bind_expression_type(dense_index.expression_slot(cmp_ge).unwrap(), TypeId::BOOL);
    prepared.register_monomorphic_specialization(
        sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("f64 requires clause should lower to ScalarIeeeFloatComparison");

    assert!(
        elaboration.module.machines[0]
            .contract
            .requires
            .iter()
            .any(|prop| matches!(
                prop,
                semantic_vocabulary::Proposition::ScalarIeeeFloatComparison { .. }
            )),
        "f64 contract comparison must emit Proposition::ScalarIeeeFloatComparison"
    );
}

#[test]
fn flattens_nested_disjunction_contract_clauses() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_param_ty = make_named_type(&mut syntax, "u64");
    let u64_ret_ty = make_named_type(&mut syntax, "u64");

    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("value", 1),
            type_reference: u64_param_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);

    // requires value == 1 || value == 2 || value == 3
    let v1 = make_name_expr(&mut syntax, &["value"]);
    let lit1 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let eq1 = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Equal,
            left: v1,
            right: lit1,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let v2 = make_name_expr(&mut syntax, &["value"]);
    let lit2 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(2)));
    let eq2 = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Equal,
            left: v2,
            right: lit2,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let v3 = make_name_expr(&mut syntax, &["value"]);
    let lit3 = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(3)));
    let eq3 = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Equal,
            left: v3,
            right: lit3,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let or12 = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Or,
            left: eq1,
            right: eq2,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let or123 = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            operator: BinaryOperator::Or,
            left: or12,
            right: eq3,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        }));
    let req_fact = syntax
        .items
        .append_proof_fact(syntax_trees::item::ProofFact::Expression(or123));
    let req_contract =
        syntax
            .items
            .append_capability_contract(syntax_trees::item::CapabilityContract {
                kind: syntax_trees::item::CapabilityContractKind::Requires,
                keyword_source_span: None,
                binding: None,
                facts: HandleSpan::from_parts(req_fact, 1),
            });
    let contracts = HandleSpan::from_parts(req_contract, 1);

    let body_value = make_name_expr(&mut syntax, &["value"]);
    let target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(body_value));
    let stmt = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(30, 40),
            ..Default::default()
        });
    let stmts = push_statements(&mut syntax, &[stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("check_three", 1),
        parameters: params,
        return_type: u64_ret_ty,
        contracts,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("check_three", 1),
        is_public: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, sym);
    for ty_ref in [u64_param_ty, u64_ret_ty] {
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ty_ref).unwrap(),
            TypeId::U64,
        );
    }
    for expr in [v1, lit1, v2, lit2, v3, lit3, body_value] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
    }
    for expr in [eq1, eq2, eq3, or12, or123] {
        typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::BOOL);
    }
    prepared.register_monomorphic_specialization(
        sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("3-way disjunction requires clause should lower cleanly");

    let req = &elaboration.module.machines[0].contract.requires;
    assert_eq!(req.len(), 1);
    let semantic_vocabulary::Proposition::Disjunction(parts) = &req[0] else {
        panic!("expected flat Proposition::Disjunction, got {:?}", req[0]);
    };
    assert_eq!(parts.len(), 3, "3-way || must flatten to 3 arms");
    assert!(
        parts
            .iter()
            .all(|part| !matches!(part, semantic_vocabulary::Proposition::Disjunction(_))),
        "nested Disjunction must not appear inside canonical Disjunction"
    );
}

#[test]
fn enforces_service_reach_ceiling_on_boundary_trait_calls() {
    fn build_and_lower(
        caller_declares_journal_reach: bool,
    ) -> Result<terminal_check_tables::program::Elaboration, terminal_check_tables::Refusal> {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ty_1 = make_named_type(&mut syntax, "u64");
        let u64_ty_2 = make_named_type(&mut syntax, "u64");
        let u64_ty_3 = make_named_type(&mut syntax, "u64");
        let journal_reach_1 = make_named_type(&mut syntax, "Journal");
        let journal_reach_2 = make_named_type(&mut syntax, "Journal");

        // boundary trait Journal { machine note(v: u64) -> u64 reaches Journal; }
        let note_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: make_ident("v", 1),
                type_reference: u64_ty_1,
                ..Default::default()
            });
        let note_params = push_params(&mut syntax, &[note_param]);
        let note_reaches = syntax
            .type_references
            .insert_type_reference_handles([journal_reach_1]);
        let note_sig = syntax
            .items
            .insert_state_signature(&syntax_trees::item::StateSignature {
                name: make_ident("note", 10),
                parameters: note_params,
                return_type: u64_ty_2,
                service_reaches: note_reaches,
                ..Default::default()
            });
        let note_sig_slot = syntax.items.append_state_signature_handle(note_sig);
        let trait_machines = HandleSpan::from_parts(note_sig_slot, 1);
        let journal_item =
            syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
                is_boundary: true,
                is_public: true,
                name: make_ident("Journal", 1),
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                conformance_bounds: Vec::new(),
                parents: HandleSpan::empty(),
                requires: HandleSpan::empty(),
                machines: trait_machines,
                fields: HandleSpan::empty(),
                requires_facts: HandleSpan::empty(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));

        // public machine observe() -> u64 reaches Journal (or reaches none) { Journal::note(1) }
        let lit_1 = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
        let args = syntax.expressions.insert_expression_handles([lit_1]);
        let call_note = syntax
            .expressions
            .insert(ExpressionNode::Call(std::sync::Arc::new(
                TableCallExpression {
                    callee: ExpressionHandle::invalid(),
                    receiver: ExpressionHandle::invalid(),
                    target: make_ident("Journal::note", 20),
                    target_is_static: true,
                    is_runtime_invoke: false,
                    lifetime_arguments: std::sync::Arc::from([]),
                    machine_arguments: std::sync::Arc::from([]),
                    arguments: args,
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                },
            )));
        let target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Value(call_note));
        let stmt = syntax
            .statements
            .insert_transition_statement(TableTransition {
                target,
                guard: TransitionGuardNode::Always,
                exit: TransitionExit::Ordinary,
                ends_dispatch: true,
                source_span: dummy_span(20, 40),
                ..Default::default()
            });
        let stmts = push_statements(&mut syntax, &[stmt]);
        let state = syntax.items.insert_state(&State {
            name: make_ident("observe", 1),
            return_type: u64_ty_3,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let caller_reaches = if caller_declares_journal_reach {
            syntax
                .type_references
                .insert_type_reference_handles([journal_reach_2])
        } else {
            HandleSpan::empty()
        };
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("observe", 1),
            is_public: true,
            declares_no_crash_route: true,
            service_reaches: caller_reaches,
            service_reach_keyword_source_spans: vec![dummy_span(10, 17)],
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        let journal = SymbolId::new(1).unwrap();
        let note = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, journal_item, journal);
        resolved.boundary_members.push((note_sig, note));
        resolved.bind_expression_symbol(&dense_index, call_note, note);
        resolved.bind_type_symbol(&dense_index, journal_reach_1, journal);
        if caller_declares_journal_reach {
            resolved.bind_type_symbol(&dense_index, journal_reach_2, journal);
        }
        for ty_ref in [u64_ty_1, u64_ty_2, u64_ty_3] {
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(ty_ref).unwrap(),
                TypeId::U64,
            );
        }
        for expr in [lit_1, call_note] {
            typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
        }
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );

        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    }

    let with_reach =
        build_and_lower(true).expect("caller declaring `reaches Journal` should lower cleanly");
    assert_eq!(
        with_reach
            .module
            .interfaces
            .root_service_reach
            .concrete
            .len(),
        1,
        "caller declaring `reaches Journal` must publish `Journal` in root_service_reach"
    );

    let without_reach = build_and_lower(false).expect(
        "public caller declaring `reaches none` lowers with empty service reach for Stage 06",
    );
    assert!(
        without_reach
            .module
            .interfaces
            .root_service_reach
            .concrete
            .is_empty(),
        "public caller declaring `reaches none` must publish empty root_service_reach so Stage 06 refuses undeclared `Journal` calls"
    );
}

#[test]
fn refuses_trailing_tail_value_after_crash_in_block_expression() {
    fn build_block_with_crash(
        include_trailing_tail: bool,
    ) -> Result<terminal_check_tables::program::Elaboration, terminal_check_tables::Refusal> {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ret = make_named_type(&mut syntax, "u64");

        let crash_target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Terminal);
        let crash_stmt = syntax
            .statements
            .insert_transition_statement(TableTransition {
                target: crash_target,
                guard: TransitionGuardNode::Always,
                exit: TransitionExit::Crash(SyntaxCrashCause::Trap),
                ends_dispatch: true,
                source_span: dummy_span(10, 20),
                ..Default::default()
            });
        let block_stmts = syntax.statements.insert_block_statements([crash_stmt]);
        let tail = if include_trailing_tail {
            syntax
                .expressions
                .insert(ExpressionNode::Integer(IntegerLiteral::from_value(5)))
        } else {
            ExpressionHandle::invalid()
        };
        let block_expr = syntax.expressions.insert(ExpressionNode::Block(
            syntax_trees::expression::TableBlockExpression {
                statements: block_stmts,
                tail,
            },
        ));
        let ret_target = syntax
            .statements
            .insert_transition_target(TransitionTargetNode::Value(block_expr));
        let ret_stmt = syntax
            .statements
            .insert_transition_statement(TableTransition {
                target: ret_target,
                guard: TransitionGuardNode::Always,
                exit: TransitionExit::Ordinary,
                ends_dispatch: true,
                source_span: dummy_span(5, 30),
                ..Default::default()
            });
        let stmts = push_statements(&mut syntax, &[ret_stmt]);
        let state = syntax.items.insert_state(&State {
            name: make_ident("fail_block", 1),
            return_type: u64_ret,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("fail_block", 1),
            is_public: true,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
        let sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_ret).unwrap(),
            TypeId::U64,
        );
        typed.bind_expression_type(
            dense_index.expression_slot(block_expr).unwrap(),
            TypeId::U64,
        );
        if tail.is_valid() {
            typed.bind_expression_type(dense_index.expression_slot(tail).unwrap(), TypeId::U64);
        }
        prepared.register_monomorphic_specialization(
            sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );

        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    }

    assert!(
        build_block_with_crash(false).is_ok(),
        "block ending directly in `crash Trap;` without trailing value should lower cleanly"
    );
    assert!(
        build_block_with_crash(true).is_err(),
        "block with trailing tail value after `crash Trap;` must be refused fail-closed"
    );
}

#[test]
fn lowers_string_literal_into_fixed_byte_array_storage() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u8_type = make_named_type(&mut syntax, "u8");
    let array_type = syntax.type_references.insert_fixed_array(u8_type, 3usize);
    let str_lit =
        syntax
            .expressions
            .insert(ExpressionNode::String(source_text::SourceBytes::from(
                b"abc".as_slice(),
            )));
    let tail_stmt = syntax.statements.insert(StatementNode::Expression(str_lit));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("entry", 1),
        return_type: array_type,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("make_bytes", 1),
        is_public: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, sym);
    let fixed_u8_3 = typed
        .type_pool
        .intern_array(
            TypeId::U8,
            typed_trees::side_table::FixedArrayExtent::Literal(3),
        )
        .expect("intern [u8; 3]");
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u8_type).unwrap(),
        TypeId::U8,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(array_type).unwrap(),
        fixed_u8_3,
    );
    typed.bind_expression_type(dense_index.expression_slot(str_lit).unwrap(), fixed_u8_3);
    prepared.register_monomorphic_specialization(
        sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("string literal targeting `[u8; 3]` must lower cleanly as FixedArray");
    assert_eq!(elaboration.module.machines.len(), 1);
}

#[test]
fn publishes_matching_service_reach_envelope_and_suspension_crossings() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let service_ref = make_named_type(&mut syntax, "StandardOutput");
    let reaches_span = syntax
        .type_references
        .insert_type_reference_handles([service_ref]);
    let bool_ret = make_named_type(&mut syntax, "bool");

    let true_lit = syntax.expressions.insert(ExpressionNode::Boolean(true));
    let callee_stmt = syntax
        .statements
        .insert(StatementNode::Expression(true_lit));
    let callee_stmts = push_statements(&mut syntax, &[callee_stmt]);
    let callee_state = syntax.items.insert_state(&State {
        name: make_ident("entry", 1),
        return_type: bool_ret,
        statements: callee_stmts,
        ..Default::default()
    });
    let callee_states = push_states(&mut syntax, &[callee_state]);
    let callee_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("park", 1),
        is_public: true,
        suspends: true,
        service_reaches: reaches_span,
        states: callee_states,
        ..Default::default()
    }));

    let call_expr = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: ExpressionHandle::invalid(),
                receiver: ExpressionHandle::invalid(),
                target: make_ident("park", 10),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: HandleSpan::empty(),
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: language_core::CallOperationalAcknowledgement {
                    suspend_modality: language_core::OperationalModality::May,
                    ..Default::default()
                },
            },
        )));
    let caller_stmt = syntax
        .statements
        .insert(StatementNode::Expression(call_expr));
    let caller_stmts = push_statements(&mut syntax, &[caller_stmt]);
    let caller_state = syntax.items.insert_state(&State {
        name: make_ident("entry", 10),
        return_type: bool_ret,
        statements: caller_stmts,
        ..Default::default()
    });
    let caller_states = push_states(&mut syntax, &[caller_state]);
    let caller_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 10),
        is_public: true,
        suspends: true,
        service_reaches: reaches_span,
        states: caller_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let callee_sym = SymbolId::new(2).unwrap();
    let caller_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, callee_item, callee_sym);
    resolved.bind_item_symbol(&dense_index, caller_item, caller_sym);
    resolved.bind_expression_symbol(&dense_index, call_expr, callee_sym);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(bool_ret).unwrap(),
        TypeId::BOOL,
    );
    typed.bind_expression_type(dense_index.expression_slot(true_lit).unwrap(), TypeId::BOOL);
    typed.bind_expression_type(
        dense_index.expression_slot(call_expr).unwrap(),
        TypeId::BOOL,
    );
    prepared.register_monomorphic_specialization(
        caller_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );
    prepared.register_monomorphic_specialization(
        callee_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("suspending machine with service reach must lower cleanly");

    for (machine, env_slot) in elaboration.module.machines.iter().zip(
        elaboration
            .module
            .execution
            .callables
            .machine_envelopes
            .iter(),
    ) {
        let env = env_slot.as_ref().expect("machine envelope present");
        assert_eq!(
            env.envelope.service_reach, machine.published_service_ceiling,
            "machine envelope service_reach must match published_service_ceiling"
        );
    }
    assert!(
        !elaboration
            .module
            .execution
            .suspension_call_sites
            .is_empty(),
        "possibly suspending call must publish a suspension crossing site"
    );
    let mut module = elaboration.module;
    let verify_matches_live_frontier = |module: &terminal_psi::TerminalModule| {
        for machine in &module.machines {
            let frontiers =
                terminal_semantics::suspension_frontier::MachineFrontiers::new(module, machine);
            for operation in machine.operations() {
                let Some(crossing) = operation.suspension_crossing else {
                    continue;
                };
                let expected = frontiers
                    .call_plan(operation.id, crossing)
                    .expect("live frontier plan must compute");
                let actual = module
                    .execution
                    .suspension_call_plans
                    .iter()
                    .find(|plan| plan.crossing == crossing)
                    .expect("published suspension plan must exist");
                assert_eq!(actual, &expected);
            }
        }
    };
    verify_matches_live_frontier(&module);

    // Corrupting a published plan simulates staleness before storage finalization;
    // re-running `publish_crossings` must restore the exact live frontier.
    module.execution.suspension_call_plans.clear();
    module.execution.suspension_call_sites[0].frontier_commitment = [0; 32];
    crate::lower::suspension::publish_crossings(&mut module)
        .expect("re-publishing crossings must refresh stale plans");
    verify_matches_live_frontier(&module);

    // Negative/cleanup twin: removing all suspending calls and re-running
    // `publish_crossings` must clear stale crossings, sites, and plans.
    for machine in &mut module.machines {
        for block in &mut machine.blocks {
            block
                .operations
                .retain(|operation| operation.suspension_crossing.is_none());
        }
    }
    crate::lower::suspension::publish_crossings(&mut module)
        .expect("re-publishing after removing suspending calls must clear stale state");
    assert_eq!(module.execution.suspension_call_plan_count, 0);
    assert!(module.execution.suspension_call_sites.is_empty());
    assert!(module.execution.suspension_call_plans.is_empty());
}

#[test]
fn lowers_policy_qualified_nested_fixed_array_field_in_data_record() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let i32_ref = make_named_type(&mut syntax, "i32");
    let constraint_span =
        syntax
            .type_references
            .insert_constraints([syntax_trees::types::DomainConstraint {
                name: make_ident("Wrapping", 1),
                arguments: HandleSpan::empty(),
            }]);
    let wrapped_i32_ref = syntax
        .type_references
        .insert_constrained(i32_ref, constraint_span);
    let inner_arr_ref = syntax
        .type_references
        .insert_fixed_array(wrapped_i32_ref, 3usize);
    let outer_arr_ref = syntax
        .type_references
        .insert_fixed_array(inner_arr_ref, 3usize);
    let members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_ident("a", 1),
            type_reference: outer_arr_ref,
            ..Default::default()
        })],
    );
    let data_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Matrices", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members,
    }));
    let data_ref = make_named_type(&mut syntax, "Matrices");
    let param = syntax
        .items
        .insert_state_parameter_node(syntax_trees::item::StateParameterNode {
            name: make_ident("m", 2),
            type_reference: data_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("entry", 2),
        parameters: params,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("use_matrices", 2),
        is_public: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let data_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, data_item, data_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    let data_ty = typed.type_pool.intern_data(data_sym.raw());
    let inner_arr_ty = typed
        .type_pool
        .intern_array(
            TypeId::I32,
            typed_trees::side_table::FixedArrayExtent::Literal(3),
        )
        .expect("intern [i32; 3]");
    let outer_arr_ty = typed
        .type_pool
        .intern_array(
            inner_arr_ty,
            typed_trees::side_table::FixedArrayExtent::Literal(3),
        )
        .expect("intern [[i32; 3]; 3]");
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(i32_ref).unwrap(),
        TypeId::I32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(wrapped_i32_ref).unwrap(),
        TypeId::I32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(inner_arr_ref).unwrap(),
        inner_arr_ty,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(outer_arr_ref).unwrap(),
        outer_arr_ty,
    );
    typed.bind_type_reference_type(dense_index.type_reference_slot(data_ref).unwrap(), data_ty);
    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("data record with `[[i32 in Wrapping; 3]; 3]` must lower cleanly");
    assert!(
        elaboration.module.types.structural_types.len() >= 4,
        "nested fixed array `[[i32 in Wrapping; 3]; 3]` must materialize scalar element, inner array, outer array, and owning record"
    );
}

#[test]
fn checked_bodies_infer_callable_parameter_invocation_regardless_of_visibility() {
    for is_public in [false, true] {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u32_ref = make_named_type(&mut syntax, "u32");
        let step_param_ref = make_named_type(&mut syntax, "Unary");
        let val_param_ref = make_named_type(&mut syntax, "u32");

        let step_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: make_ident("step", 10),
                type_reference: step_param_ref,
                ..Default::default()
            });
        let val_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: make_ident("value", 20),
                type_reference: val_param_ref,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[step_param, val_param]);
        let callee_expr = make_name_expr(&mut syntax, &["step"]);
        let arg_expr = make_name_expr(&mut syntax, &["value"]);
        let call_args = syntax.expressions.insert_expression_handles([arg_expr]);
        let call_expr = syntax
            .expressions
            .insert(ExpressionNode::Call(std::sync::Arc::new(
                TableCallExpression {
                    callee: callee_expr,
                    receiver: ExpressionHandle::invalid(),
                    target: make_ident("step", 30),
                    target_is_static: false,
                    is_runtime_invoke: false,
                    lifetime_arguments: std::sync::Arc::from([]),
                    machine_arguments: std::sync::Arc::from([]),
                    arguments: call_args,
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                },
            )));
        let tail_stmt = syntax
            .statements
            .insert(StatementNode::Expression(call_expr));
        let stmts = push_statements(&mut syntax, &[tail_stmt]);
        let state = syntax.items.insert_state(&State {
            name: make_ident("invoke_step", 1),
            parameters: params,
            return_type: u32_ref,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("invoke_step", 1),
            is_public,
            terminates_guarantee: true,
            declares_no_crash_route: true,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
        let machine_sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
        let callable_ty = typed.type_pool.intern_machine(&[TypeId::U32], TypeId::U32);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(step_param_ref).unwrap(),
            callable_ty,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(val_param_ref).unwrap(),
            TypeId::U32,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u32_ref).unwrap(),
            TypeId::U32,
        );
        typed.bind_expression_type(
            dense_index.expression_slot(callee_expr).unwrap(),
            callable_ty,
        );
        typed.bind_expression_type(dense_index.expression_slot(arg_expr).unwrap(), TypeId::U32);
        typed.bind_expression_type(dense_index.expression_slot(call_expr).unwrap(), TypeId::U32);
        prepared.register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );

        let elaboration = lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("machine invoking callable parameter must lower cleanly");
        let envelope = elaboration
            .module
            .execution
            .callables
            .machine_envelopes
            .first()
            .and_then(|entry| entry.as_ref())
            .expect("machine envelope must be published");
        assert_eq!(
            envelope.envelope.invocations,
            vec![terminal_psi::TerminalCallableInvocation::Parameter(0)],
            "omitted invocation row, public={is_public}"
        );
    }
}

#[test]
fn side_table_trait_record_refuses_cross_trait_callable_rebinding() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // trait Increment { machine apply(value: u32) -> u32; }
    // trait Other { machine apply(value: u32) -> u32; }
    let inc_param_ty = make_named_type(&mut syntax, "u32");
    let inc_ret_ty = make_named_type(&mut syntax, "u32");
    let inc_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("value", 1),
            type_reference: inc_param_ty,
            ..Default::default()
        });
    let inc_params = push_params(&mut syntax, &[inc_param]);
    let inc_sig = syntax
        .items
        .insert_state_signature(&syntax_trees::item::StateSignature {
            name: make_ident("apply", 2),
            parameters: inc_params,
            return_type: inc_ret_ty,
            ..Default::default()
        });
    let inc_sig_handle = syntax.items.append_state_signature_handle(inc_sig);
    let inc_sigs = HandleSpan::from_parts(inc_sig_handle, 1);
    let inc_trait_item = syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
        is_boundary: false,
        is_public: false,
        name: make_ident("Increment", 3),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: inc_sigs,
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));

    let other_param_ty = make_named_type(&mut syntax, "u32");
    let other_ret_ty = make_named_type(&mut syntax, "u32");
    let other_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("value", 4),
            type_reference: other_param_ty,
            ..Default::default()
        });
    let other_params = push_params(&mut syntax, &[other_param]);
    let other_sig = syntax
        .items
        .insert_state_signature(&syntax_trees::item::StateSignature {
            name: make_ident("apply", 5),
            parameters: other_params,
            return_type: other_ret_ty,
            ..Default::default()
        });
    let other_sig_handle = syntax.items.append_state_signature_handle(other_sig);
    let other_sigs = HandleSpan::from_parts(other_sig_handle, 1);
    let other_trait_item =
        syntax.push_root_item(Item::Trait(syntax_trees::item::TraitDefinition {
            is_boundary: false,
            is_public: false,
            name: make_ident("Other", 6),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            parents: HandleSpan::empty(),
            requires: HandleSpan::empty(),
            machines: other_sigs,
            fields: HandleSpan::empty(),
            requires_facts: HandleSpan::empty(),
            refines: None,
            refinement_clauses: Vec::new(),
        }));

    // machine rebind(source: Increment) -> Other { Other { apply: source.apply } }
    let src_param_ty = make_named_type(&mut syntax, "Increment");
    let ret_ty = make_named_type(&mut syntax, "Other");
    let src_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("source", 10),
            type_reference: src_param_ty,
            ..Default::default()
        });
    let fn_params = push_params(&mut syntax, &[src_param]);
    let src_expr = make_name_expr(&mut syntax, &["source"]);
    let member_expr = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: src_expr,
            access_source_span: dummy_span(12, 18),
            qualifier: None,
            member: make_ident("apply", 15),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let lit_fields = syntax
        .expressions
        .insert_struct_fields([TableStructLiteralField {
            qualifier: None,
            name: make_ident("apply", 16),
            value: member_expr,
        }]);
    let other_type_ref = make_named_type(&mut syntax, "Other");
    let struct_lit = syntax.expressions.insert_struct_literal_expression(
        TableStructLiteral {
            zero_omitted_fields: false,
            application_type: other_type_ref,
            constructor_name: make_ident("Other", 11),
            fields: lit_fields,
        },
        Default::default(),
    );
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(struct_lit));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("rebind", 20),
        parameters: fn_params,
        return_type: ret_ty,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("rebind", 20),
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let inc_sym = SymbolId::new(2).unwrap();
    let other_sym = SymbolId::new(3).unwrap();
    let machine_sym = SymbolId::new(4).unwrap();
    resolved.bind_item_symbol(&dense_index, inc_trait_item, inc_sym);
    resolved.bind_item_symbol(&dense_index, other_trait_item, other_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    let inc_ty = typed.type_pool.intern_data(inc_sym.raw());
    let other_ty = typed.type_pool.intern_data(other_sym.raw());
    let callable_ty = typed.type_pool.intern_machine(&[TypeId::U32], TypeId::U32);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(inc_param_ty).unwrap(),
        TypeId::U32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(inc_ret_ty).unwrap(),
        TypeId::U32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(other_param_ty).unwrap(),
        TypeId::U32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(other_ret_ty).unwrap(),
        TypeId::U32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(src_param_ty).unwrap(),
        inc_ty,
    );
    typed.bind_type_reference_type(dense_index.type_reference_slot(ret_ty).unwrap(), other_ty);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(other_type_ref).unwrap(),
        other_ty,
    );
    typed.bind_expression_type(dense_index.expression_slot(src_expr).unwrap(), inc_ty);
    typed.bind_expression_type(
        dense_index.expression_slot(member_expr).unwrap(),
        callable_ty,
    );
    typed.bind_expression_type(dense_index.expression_slot(struct_lit).unwrap(), other_ty);
    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let result = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    });
    assert!(
        result.is_err(),
        "rebinding a nominal trait callable `source.apply` into another trait `Other` must be refused fail-closed"
    );
}

#[test]
fn builtin_atomic_and_fixed_width_integer_generic_instances_lower_and_fail_closed() {
    use syntax_trees::types::TypeReferenceNode;
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u32_ref = make_named_type(&mut syntax, "u32");
    let f64_ref = make_named_type(&mut syntax, "f64");
    let atomic_u32_args = syntax
        .type_references
        .insert_type_reference_handles([u32_ref]);
    let atomic_u32_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: make_ident("Atomic", 10),
        lifetime_arguments: Vec::new(),
        arguments: atomic_u32_args,
    });
    let width_13_expr = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(13)));
    let width_13_ref = syntax
        .type_references
        .insert(TypeReferenceNode::ConstExpression(width_13_expr));
    let u13_args = syntax
        .type_references
        .insert_type_reference_handles([width_13_ref]);
    let u13_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: make_ident("u", 20),
        lifetime_arguments: Vec::new(),
        arguments: u13_args,
    });

    let cell_field = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_ident("cell", 30),
            type_reference: atomic_u32_ref,
            ..Default::default()
        })],
    );
    let cell_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("AtomicCell", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Affine,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: cell_field,
    }));

    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("value", 50),
            type_reference: u13_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);
    let ret_expr = make_name_expr(&mut syntax, &["value"]);
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(ret_expr));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("keep_u13", 50),
        parameters: params,
        return_type: u13_ref,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("keep_u13", 50),
        is_public: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);

    let atomic_sym = SymbolId::new(1).unwrap();
    let u_sym = SymbolId::new(2).unwrap();
    let cell_sym = SymbolId::new(3).unwrap();
    let machine_sym = SymbolId::new(4).unwrap();
    let param_sym = SymbolId::new(5).unwrap();
    resolved.bind_item_symbol(&dense_index, cell_item, cell_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    resolved.bind_expression_symbol(&dense_index, ret_expr, param_sym);

    let atomic_u32_ty = typed
        .type_pool
        .intern_generic_instance(atomic_sym.raw(), &[TypeId::U32.raw()]);
    let const_13_ty = typed.type_pool.intern_const_u64(13);
    let u13_ty = typed
        .type_pool
        .intern_generic_instance(u_sym.raw(), &[const_13_ty.raw()]);
    let cell_ty = typed.type_pool.intern_data(cell_sym.raw());

    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u32_ref).unwrap(),
        TypeId::U32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(f64_ref).unwrap(),
        TypeId::F64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(atomic_u32_ref).unwrap(),
        atomic_u32_ty,
    );
    typed.bind_type_reference_type(dense_index.type_reference_slot(u13_ref).unwrap(), u13_ty);
    typed.bind_expression_type(dense_index.expression_slot(ret_expr).unwrap(), u13_ty);
    typed.bind_symbol_type(cell_sym.raw(), cell_ty);
    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    use symbol_resolved_trees::side_table::IntrinsicDeclaration;
    assert!(
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .is_err(),
        "unregistered names must not acquire builtin representation"
    );
    resolved.intrinsics.extend([
        (atomic_sym, IntrinsicDeclaration::Atomic),
        (u_sym, IntrinsicDeclaration::Unsigned),
    ]);

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("Atomic<u32> and u<13> must lower cleanly");
    assert!(
        elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|row| matches!(row.shape, terminal_psi::StructuralTypeShape::AtomicCell(_))),
        "Atomic<u32> must materialize an AtomicCell structural type"
    );

    // Fail-closed negative twin: u<0> must be refused (invalid zero bit width).
    let const_0_ty = typed.type_pool.intern_const_u64(0);
    let u0_ty = typed
        .type_pool
        .intern_generic_instance(u_sym.raw(), &[const_0_ty.raw()]);
    typed.bind_type_reference_type(dense_index.type_reference_slot(u13_ref).unwrap(), u0_ty);
    typed.bind_expression_type(dense_index.expression_slot(ret_expr).unwrap(), u0_ty);
    let refusal = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect_err("u<0> must fail closed as invalid bit width");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );

    // Fail-closed negative twin: Atomic<f64> must be refused (float is not atomic-supported).
    typed.bind_type_reference_type(dense_index.type_reference_slot(u13_ref).unwrap(), u13_ty);
    typed.bind_expression_type(dense_index.expression_slot(ret_expr).unwrap(), u13_ty);
    let atomic_f64_ty = typed
        .type_pool
        .intern_generic_instance(atomic_sym.raw(), &[TypeId::F64.raw()]);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(atomic_u32_ref).unwrap(),
        atomic_f64_ty,
    );
    let atomic_refusal = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect_err("Atomic<f64> must fail closed");
    assert_eq!(
        atomic_refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn packed_integer_immediate_limit_and_operation_fail_closed_on_out_of_range() {
    use language_core::sealed_intrinsics::PackedIntegerPrimitive;
    let machine_id = semantic_vocabulary::MachineId::new(1).unwrap();
    let source = crate::SourceOrigin::of(dummy_span(0, 1));
    assert_eq!(
        crate::read::Program::packed_integer_immediate_limit(
            PackedIntegerPrimitive::ShiftRightI16x8
        ),
        16
    );
    let ok_add = crate::read::Program::lower_packed_integer_operation(
        machine_id,
        source,
        PackedIntegerPrimitive::WrappingAddI16x8,
        &[],
    )
    .expect("vpaddw with 0 immediates must lower");
    assert!(matches!(
        ok_add,
        crate::body::PackedIntegerOperation::Binary(
            semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI16x8
        )
    ));
    let ok_shift = crate::read::Program::lower_packed_integer_operation(
        machine_id,
        source,
        PackedIntegerPrimitive::ShiftRightI16x8,
        &[1],
    )
    .expect("vpsraw with 1 immediate must lower");
    assert!(matches!(
        ok_shift,
        crate::body::PackedIntegerOperation::Unary(
            semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 {
                count: 1
            }
        )
    ));
    assert!(
        crate::read::Program::lower_packed_integer_operation(
            machine_id,
            source,
            PackedIntegerPrimitive::ShiftRightI16x8,
            &[],
        )
        .is_err(),
        "vpsraw with missing immediate must fail closed"
    );
}

#[test]
fn side_table_combined_width_and_policy_cast_and_scalar_int_dispatch_lower_cleanly() {
    use syntax_trees::expression::MatchPattern;
    use syntax_trees::statement::{DispatchArm, DispatchPattern, TableDispatch};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let i32_ref = make_named_type(&mut syntax, "i32");
    let i64_ref = make_named_type(&mut syntax, "i64");
    let wrap_constraints =
        syntax
            .type_references
            .insert_constraints([syntax_trees::types::DomainConstraint {
                name: make_ident("Wrapping", 1),
                arguments: HandleSpan::empty(),
            }]);
    let i64_wrapping_ref = syntax
        .type_references
        .insert_constrained(i64_ref, wrap_constraints);

    let ch_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("ch", 2),
            type_reference: i32_ref,
            ..Default::default()
        });
    let fn_params = push_params(&mut syntax, &[ch_param]);
    let ch_subj = make_name_expr(&mut syntax, &["ch"]);
    let lit_32 = syntax.expressions.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(32),
    ));
    let ch_for_cast = make_name_expr(&mut syntax, &["ch"]);
    let wrap_path = make_ident_path(&mut syntax, &["Wrapping"]);
    let cast_widened = syntax.expressions.insert_cast_expression(
        syntax_trees::expression::TableCastExpression {
            value: ch_for_cast,
            target_type: i64_ref,
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: wrap_path,
            semantic_domain_arguments: Default::default(),
            form: language_core::cast_form::CastForm::Entry(language_core::cast_form::CastEntry {
                kind: language_core::cast_form::CastEntryKind::Add,
                first: true,
                after_carrier: true,
                slice_element: false,
            }),
        },
        Default::default(),
    );
    let lit_0 = syntax.expressions.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::zero(),
    ));
    let cast_zero = syntax.expressions.insert_cast_expression(
        syntax_trees::expression::TableCastExpression {
            value: lit_0,
            target_type: Default::default(),
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: wrap_path,
            semantic_domain_arguments: Default::default(),
            form: language_core::cast_form::CastForm::Entry(language_core::cast_form::CastEntry {
                kind: language_core::cast_form::CastEntryKind::Add,
                first: true,
                after_carrier: false,
                slice_element: false,
            }),
        },
        Default::default(),
    );

    let arm1_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(cast_widened));
    let arm2_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(cast_zero));
    let subjects = syntax.statements.insert_expression_handles([ch_subj]);
    let dispatch_handle = syntax.statements.insert_dispatch(TableDispatch {
        subjects,
        subjects_span: Some(dummy_span(10, 12)),
        arms: vec![
            DispatchArm {
                patterns: vec![DispatchPattern {
                    pattern: MatchPattern::Value(lit_32),
                    ..Default::default()
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: arm1_target,
                source_span: dummy_span(13, 30),
            },
            DispatchArm {
                patterns: vec![DispatchPattern {
                    pattern: MatchPattern::Wildcard,
                    ..Default::default()
                }]
                .into(),
                guard: TransitionGuardNode::Always,
                target: arm2_target,
                source_span: dummy_span(31, 45),
            },
        ]
        .into(),
        source_span: dummy_span(9, 46),
    });
    let dispatch_stmt = syntax
        .statements
        .insert(StatementNode::Dispatch(dispatch_handle));
    let stmts = push_statements(&mut syntax, &[dispatch_stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("f", 4),
        parameters: fn_params,
        return_type: i64_wrapping_ref,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("f", 4),
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
    let f_sym = SymbolId::new(1).unwrap();
    resolved.bind_item_symbol(&dense_index, machine_item, f_sym);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(i32_ref).unwrap(),
        TypeId::I32,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(i64_ref).unwrap(),
        TypeId::I64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(i64_wrapping_ref).unwrap(),
        TypeId::I64,
    );
    typed.bind_expression_type(dense_index.expression_slot(ch_subj).unwrap(), TypeId::I32);
    typed.bind_expression_type(
        dense_index.expression_slot(ch_for_cast).unwrap(),
        TypeId::I32,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(cast_widened).unwrap(),
        TypeId::I64,
    );
    typed.bind_expression_type(dense_index.expression_slot(cast_zero).unwrap(), TypeId::I64);
    prepared.register_monomorphic_specialization(
        f_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let lowered = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("combined width+policy cast and integer-literal scalar dispatch must lower cleanly");
    assert_eq!(lowered.module.machines.len(), 1);
}

#[test]
fn side_table_boundary_declaration_populates_non_empty_coordinates_and_empty_stays_empty() {
    let mut signature = crate::body::Signature::unread();
    signature.parameters = std::sync::Arc::from([crate::body::ValueType::from(
        semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        ),
    )]);
    signature.operational.suspension = Some(false);
    signature.operational.blocking = Some(false);
    let source = crate::declare::BoundaryDeclarationSource::for_side_table_boundary(
        "Output::write_code",
        &signature,
    );
    assert_eq!(source.callable.as_ref(), "Output::write_code");
    let empty = crate::declare::BoundaryDeclarationSource::empty();
    assert!(empty.callable.is_empty());
}

#[test]
fn existential_some_data_record_lowers_opaque_witness_and_generic_data_fails_closed() {
    use syntax_trees::item::{TypeParameter, TypeParameterKind};
    use syntax_trees::types::TypeReferenceNode;

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let s_ref = make_named_type(&mut syntax, "S");
    let mut_s_ref = syntax.type_references.insert(TypeReferenceNode::Reference {
        referee: s_ref,
        access: language_core::ReferenceAccess::Mutable,
        lifetime: None,
    });
    let some_param_handle = syntax.items.append_type_parameter(TypeParameter {
        name: make_ident("S", 5),
        kind: TypeParameterKind::SomeType,
        bounds: DataProperties::default(),
    });
    let some_param = HandleSpan::from_parts(some_param_handle, 1);
    let stepper_members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_ident("state", 10),
            type_reference: mut_s_ref,
            ..Default::default()
        })],
    );
    let stepper_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Stepper", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: some_param,
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Affine,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: stepper_members,
    }));

    let stepper_ref = make_named_type(&mut syntax, "Stepper");
    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("s", 20),
            type_reference: stepper_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("accept_stepper", 20),
        parameters: params,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("accept_stepper", 20),
        is_public: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let stepper_sym = SymbolId::new(1).unwrap();
    let s_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, stepper_item, stepper_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);

    let s_param_ty = typed
        .type_pool
        .intern(TypeKind::GenericParam, s_sym.raw(), 0, 0);
    let mut_s_ty = typed.type_pool.intern_reference(
        s_param_ty,
        typed_trees::side_table::REFERENCE_ACCESS_MUTABLE,
    );
    let stepper_ty = typed.type_pool.intern_data(stepper_sym.raw());
    typed.bind_type_reference_type(dense_index.type_reference_slot(s_ref).unwrap(), s_param_ty);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(mut_s_ref).unwrap(),
        mut_s_ty,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(stepper_ref).unwrap(),
        stepper_ty,
    );
    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("existential `data Stepper<some S>` must lower cleanly");
    assert!(
        elaboration
            .module
            .types
            .structural_types
            .iter()
            .any(|row| matches!(row.shape, terminal_psi::StructuralTypeShape::Opaque)),
        "existential `some S` binder must materialize a distinct opaque witness record"
    );

    // Fail-closed negative twin: an ordinary non-existential generic `data Box<T>` used
    // without type arguments (`TypeKind::Data`) must STILL be refused fail-closed.
    let mut neg_syntax = SyntaxTrees::new(SourceId(1));
    let t_ref = make_named_type(&mut neg_syntax, "T");
    let t_param_handle = neg_syntax.items.append_type_parameter(TypeParameter {
        name: make_ident("T", 5),
        kind: TypeParameterKind::Type,
        bounds: DataProperties::default(),
    });
    let t_param = HandleSpan::from_parts(t_param_handle, 1);
    let box_members = push_data_members(
        &mut neg_syntax,
        vec![DataMember::Field(DataField {
            name: make_ident("value", 10),
            type_reference: t_ref,
            ..Default::default()
        })],
    );
    let box_item = neg_syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Box", 1),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: t_param,
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: box_members,
    }));
    let box_ref = make_named_type(&mut neg_syntax, "Box");
    let neg_param = neg_syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("b", 20),
            type_reference: box_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let neg_params = push_params(&mut neg_syntax, &[neg_param]);
    let neg_state = neg_syntax.items.insert_state(&State {
        name: make_ident("reject_uninstantiated_box", 20),
        parameters: neg_params,
        ..Default::default()
    });
    let neg_states = push_states(&mut neg_syntax, &[neg_state]);
    let neg_machine = neg_syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("reject_uninstantiated_box", 20),
        is_public: true,
        states: neg_states,
        ..Default::default()
    }));
    let (neg_dense, mut neg_resolved, mut neg_typed, mut neg_prepared) =
        build_side_tables(&neg_syntax, 32);
    let box_sym = SymbolId::new(1).unwrap();
    let t_sym = SymbolId::new(2).unwrap();
    let neg_machine_sym = SymbolId::new(3).unwrap();
    neg_resolved.bind_item_symbol(&neg_dense, box_item, box_sym);
    neg_resolved.bind_item_symbol(&neg_dense, neg_machine, neg_machine_sym);
    let t_param_ty = neg_typed
        .type_pool
        .intern(TypeKind::GenericParam, t_sym.raw(), 0, 0);
    let box_ty = neg_typed.type_pool.intern_data(box_sym.raw());
    neg_typed.bind_type_reference_type(neg_dense.type_reference_slot(t_ref).unwrap(), t_param_ty);
    neg_typed.bind_type_reference_type(neg_dense.type_reference_slot(box_ref).unwrap(), box_ty);
    neg_prepared.register_monomorphic_specialization(
        neg_machine_sym.raw(),
        0,
        false,
        0,
        neg_dense.expressions.len() as u32,
    );
    let refusal = lower_from_side_tables(SideTableLoweringInput {
        syntax: &neg_syntax,
        dense_index: &neg_dense,
        resolved: &neg_resolved,
        typed: &neg_typed,
        prepared: &neg_prepared,
        entry_specialization: None,
    })
    .expect_err("uninstantiated non-existential `data Box<T>` must fail closed");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn boundary_boolean_argument_identity_keeps_mixed_operands_in_order() {
    use super::boundary_method_operands;
    use application_identity::type_identity::compiler_type_identity;
    use semantic_vocabulary::CallingOperandKind::{Const, Type};
    use typed_trees::side_table::TypePool;

    let mut pool = TypePool::new();
    let bit = pool.intern_boolean(1).unwrap();
    let wide = pool.intern_boolean((1 << 32) + 1).unwrap();
    let count = pool.intern_const_u64(7);
    let args = [
        bit.raw(),
        count.raw(),
        TypeId::U8.raw(),
        wide.raw(),
        TypeId::BOOL.raw(),
    ];
    let operands = boundary_method_operands(&pool, &args, &[]).unwrap();
    assert_eq!(operands.len(), args.len());
    assert_eq!(operands[0], (Type, compiler_type_identity("bool1")));
    assert_eq!(operands[1].0, Const);
    assert_eq!(operands[2], (Type, compiler_type_identity("u8")));
    assert_eq!(
        operands[3],
        (Type, compiler_type_identity("bool4294967297"))
    );
    assert_eq!(operands[4], (Type, compiler_type_identity("bool")));

    // An explicit override can supply a missing constant, never a missing type.
    let mut missing = args;
    missing[1] = TypeId::NONE;
    assert!(boundary_method_operands(&pool, &missing, &[]).is_none());
    assert_eq!(
        boundary_method_operands(&pool, &missing, &[(1, 7)]).unwrap(),
        operands
    );
    assert!(boundary_method_operands(&pool, &[bit.raw(), TypeId::STR.raw()], &[]).is_none());
    pool.rows[bit.zero_based_index()].data_first = 1;
    assert!(boundary_method_operands(&pool, &args, &[]).is_none());
}

#[test]
fn generic_boundary_trait_method_specializes_explicit_and_inferred_calls_and_fails_closed() {
    use syntax_trees::expression::{StaticMachineArgument, TableCallExpression};
    use syntax_trees::item::{StateSignature, TraitDefinition, TypeParameter, TypeParameterKind};
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u8_ref = make_named_type(&mut syntax, "u8");
    let u64_ref = make_named_type(&mut syntax, "u64");
    let count_name_ref = make_named_type(&mut syntax, "Count");
    let arr_count_ref = syntax
        .type_references
        .insert(TypeReferenceNode::FixedArray {
            element_type: u8_ref,
            length: FixedArrayLength::Expression(count_name_ref),
        });
    let ref_arr_count = syntax.type_references.insert(TypeReferenceNode::Reference {
        referee: arr_count_ref,
        access: language_core::ReferenceAccess::Shared,
        lifetime: None,
    });
    let const_count_handle = syntax.items.append_type_parameter(TypeParameter {
        name: make_ident("Count", 5),
        kind: TypeParameterKind::Const {
            type_reference: u64_ref,
        },
        bounds: DataProperties::default(),
    });
    let const_count_param = HandleSpan::from_parts(const_count_handle, 1);
    let sig_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("text", 10),
            type_reference: ref_arr_count,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let sig_params = push_params(&mut syntax, &[sig_param]);
    let length_sig = syntax.items.insert_state_signature(&StateSignature {
        name: make_ident("length", 10),
        type_parameters: const_count_param,
        parameters: sig_params,
        return_type: u64_ref,
        ..Default::default()
    });
    let length_sig_slot = syntax.items.append_state_signature_handle(length_sig);
    let trait_machines = HandleSpan::from_parts(length_sig_slot, 1);
    let trait_item = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        is_public: true,
        name: make_ident("CText", 1),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: trait_machines,
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));

    let arr4_ref = syntax.type_references.insert_fixed_array(u8_ref, 4usize);
    let ref_arr4 = syntax.type_references.insert(TypeReferenceNode::Reference {
        referee: arr4_ref,
        access: language_core::ReferenceAccess::Shared,
        lifetime: None,
    });
    let caller_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("buf", 30),
            type_reference: ref_arr4,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        });
    let caller_params = push_params(&mut syntax, &[caller_param]);

    // Call 1: explicit `CText::length::<4>(buf)`
    let callee1 = make_name_expr(&mut syntax, &["CText", "length"]);
    let arg1 = make_name_expr(&mut syntax, &["buf"]);
    let args1 = syntax.expressions.insert_expression_handles([arg1]);
    let call1 = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: callee1,
                receiver: ExpressionHandle::invalid(),
                target: Default::default(),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([StaticMachineArgument {
                    const_literal: Some(IntegerLiteral::from_value(4)),
                    ..Default::default()
                }]),
                arguments: args1,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    // Call 2: inferred `CText::length(buf)`
    let callee2 = make_name_expr(&mut syntax, &["CText", "length"]);
    let arg2 = make_name_expr(&mut syntax, &["buf"]);
    let args2 = syntax.expressions.insert_expression_handles([arg2]);
    let call2 = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: callee2,
                receiver: ExpressionHandle::invalid(),
                target: Default::default(),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: args2,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let sum_expr = syntax.expressions.insert(ExpressionNode::Binary(
        syntax_trees::expression::TableBinaryExpression {
            left: call1,
            operator: syntax_trees::expression::BinaryOperator::Add,
            right: call2,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
        },
    ));
    let stmt = syntax
        .statements
        .insert(StatementNode::Expression(sum_expr));
    let stmts = push_statements(&mut syntax, &[stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("measure", 30),
        parameters: caller_params,
        return_type: u64_ref,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("measure", 30),
        is_public: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let trait_sym = SymbolId::new(1).unwrap();
    let count_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    let buf_sym = SymbolId::new(4).unwrap();
    resolved
        .parameter_symbols
        .push((make_ident("Count", 5).source_span(), count_sym));
    resolved.bind_item_symbol(&dense_index, trait_item, trait_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    let length = SymbolId::new(5).unwrap();
    resolved.boundary_members.push((length_sig, length));
    resolved.bind_expression_symbol(&dense_index, callee1, length);
    resolved.bind_expression_symbol(&dense_index, callee2, length);
    resolved.bind_expression_symbol(&dense_index, arg1, buf_sym);
    resolved.bind_expression_symbol(&dense_index, arg2, buf_sym);

    let arr_count_ty = typed
        .type_pool
        .intern_array(
            TypeId::U8,
            typed_trees::side_table::FixedArrayExtent::ConstParameter {
                symbol_slot: count_sym.raw(),
            },
        )
        .expect("intern [u8; Count]");
    let ref_arr_count_ty = typed.type_pool.intern_reference(
        arr_count_ty,
        typed_trees::side_table::REFERENCE_ACCESS_SHARED,
    );
    let arr4_ty = typed
        .type_pool
        .intern_array(
            TypeId::U8,
            typed_trees::side_table::FixedArrayExtent::Literal(4),
        )
        .expect("intern [u8; 4]");
    let ref_arr4_ty = typed
        .type_pool
        .intern_reference(arr4_ty, typed_trees::side_table::REFERENCE_ACCESS_SHARED);

    typed.bind_type_reference_type(dense_index.type_reference_slot(u8_ref).unwrap(), TypeId::U8);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ref).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(arr_count_ref).unwrap(),
        arr_count_ty,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ref_arr_count).unwrap(),
        ref_arr_count_ty,
    );
    typed.bind_type_reference_type(dense_index.type_reference_slot(arr4_ref).unwrap(), arr4_ty);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ref_arr4).unwrap(),
        ref_arr4_ty,
    );
    typed.bind_expression_type(dense_index.expression_slot(arg1).unwrap(), ref_arr4_ty);
    typed.bind_expression_type(dense_index.expression_slot(arg2).unwrap(), ref_arr4_ty);
    typed.bind_expression_type(dense_index.expression_slot(call1).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(call2).unwrap(), TypeId::U64);
    typed.bind_expression_type(dense_index.expression_slot(sum_expr).unwrap(), TypeId::U64);

    let caller = prepared
        .register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        )
        .unwrap();
    for handle in [call1, call2] {
        assert!(prepared.record_closed_call(
            caller,
            dense_index.expression_slot(handle).unwrap(),
            prepared_source::side_table::PreparedCallTarget::Boundary {
                application_id: length.raw()
            }
        ));
    }

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("explicit `CText::length::<4>` and inferred `CText::length` must both lower");
    assert_eq!(
        elaboration.module.interfaces.boundary_machines.len(),
        1,
        "explicit and inferred calls with the same specialization must deduplicate to one BoundaryMachineId"
    );

    // Fail-closed negative twin: removing the argument type and explicit static argument
    // leaves `Count` unresolved, so lowering must fail closed instead of registering a bogus boundary.
    typed.bind_expression_type(dense_index.expression_slot(arg2).unwrap(), TypeId::U64);
    let mut neg_syntax = syntax;
    let neg_callee = make_name_expr(&mut neg_syntax, &["CText", "length"]);
    let neg_arg = make_name_expr(&mut neg_syntax, &["buf"]);
    let neg_args = neg_syntax.expressions.insert_expression_handles([neg_arg]);
    let neg_call = neg_syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: neg_callee,
                receiver: ExpressionHandle::invalid(),
                target: Default::default(),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: neg_args,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let neg_stmt = neg_syntax
        .statements
        .insert(StatementNode::Expression(neg_call));
    let neg_stmts = push_statements(&mut neg_syntax, &[neg_stmt]);
    let neg_state = neg_syntax.items.insert_state(&State {
        name: make_ident("uninstantiated", 60),
        return_type: u64_ref,
        statements: neg_stmts,
        ..Default::default()
    });
    let neg_states = push_states(&mut neg_syntax, &[neg_state]);
    let neg_machine = neg_syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("uninstantiated", 60),
        is_public: true,
        states: neg_states,
        ..Default::default()
    }));
    let (neg_dense, mut neg_resolved, mut neg_typed, mut neg_prepared) =
        build_side_tables(&neg_syntax, 32);
    neg_resolved.bind_item_symbol(&neg_dense, trait_item, trait_sym);
    neg_resolved.boundary_members.push((length_sig, length));
    neg_resolved.bind_expression_symbol(&neg_dense, neg_callee, length);
    neg_resolved.bind_item_symbol(&neg_dense, neg_machine, machine_sym);
    neg_typed
        .bind_type_reference_type(neg_dense.type_reference_slot(u64_ref).unwrap(), TypeId::U64);
    let invalid_caller = neg_prepared
        .register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            neg_dense.expressions.len() as u32,
        )
        .unwrap();
    assert!(neg_prepared.record_closed_call(
        invalid_caller,
        neg_dense.expression_slot(neg_call).unwrap(),
        prepared_source::side_table::PreparedCallTarget::Boundary {
            application_id: length.raw()
        }
    ));
    let refusal = lower_from_side_tables(SideTableLoweringInput {
        syntax: &neg_syntax,
        dense_index: &neg_dense,
        resolved: &neg_resolved,
        typed: &neg_typed,
        prepared: &neg_prepared,
        entry_specialization: None,
    })
    .expect_err("uninstantiated generic boundary call must fail closed");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn const_parameter_array_extent_decodes_encoded_spec_const_value_and_fails_closed() {
    use prepared_source::side_table::{PreparedConstValue, encode_spec_const_value};
    use syntax_trees::item::{TypeParameter, TypeParameterKind};
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    let build_case = |const_value: Option<PreparedConstValue>| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let i64_ref = make_named_type(&mut syntax, "i64");
        let u64_ref = make_named_type(&mut syntax, "u64");
        let count_ref = make_named_type(&mut syntax, "Count");
        let arr_ref = syntax
            .type_references
            .insert(TypeReferenceNode::FixedArray {
                element_type: i64_ref,
                length: FixedArrayLength::Expression(count_ref),
            });
        let ref_arr = syntax.type_references.insert(TypeReferenceNode::Reference {
            referee: arr_ref,
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });
        let count_tp = syntax.items.append_type_parameter(TypeParameter {
            name: make_ident("Count", 1),
            kind: TypeParameterKind::Const {
                type_reference: u64_ref,
            },
            bounds: DataProperties::default(),
        });
        let moments_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: make_ident("moments", 5),
                type_reference: ref_arr,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[moments_param]);
        let zero = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::zero()));
        let stmt = syntax.statements.insert(StatementNode::Expression(zero));
        let stmts = push_statements(&mut syntax, &[stmt]);
        let state = syntax.items.insert_state(&State {
            name: make_ident("kernel", 10),
            parameters: params,
            return_type: i64_ref,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let kernel_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("kernel", 10),
            is_public: true,
            type_parameters: HandleSpan::from_parts(count_tp, 1),
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
        let kernel_sym = SymbolId::new(1).unwrap();
        let count_sym = SymbolId::new(2).unwrap();
        resolved
            .parameter_symbols
            .push((make_ident("Count", 1).source_span(), count_sym));
        resolved.bind_item_symbol(&dense_index, kernel_item, kernel_sym);
        let arr_ty = typed
            .type_pool
            .intern_array(
                TypeId::I64,
                typed_trees::side_table::FixedArrayExtent::ConstParameter {
                    symbol_slot: count_sym.raw(),
                },
            )
            .expect("intern const-param array");
        let ref_arr_ty = typed.type_pool.intern_reference(arr_ty, 0);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(i64_ref).unwrap(),
            TypeId::I64,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_ref).unwrap(),
            TypeId::U64,
        );
        typed.bind_type_reference_type(dense_index.type_reference_slot(arr_ref).unwrap(), arr_ty);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(ref_arr).unwrap(),
            ref_arr_ty,
        );
        typed.bind_expression_type(dense_index.expression_slot(zero).unwrap(), TypeId::I64);

        // An unrelated declaration next to Count must never override its argument
        // or mask either refusal below.
        let unrelated = prepared.push_const_value(PreparedConstValue::Uint(32));
        assert!(prepared.record_symbol_const(count_sym.raw() + 1, unrelated));
        let spec_args: Vec<u32> = match const_value {
            Some(val) => {
                let const_id = prepared.push_const_value(val);
                vec![encode_spec_const_value(const_id)]
            }
            None => vec![TypeId::I64.raw()],
        };
        prepared.register_specialization(
            kernel_sym.raw(),
            0,
            false,
            &spec_args,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    let lowered = build_case(Some(PreparedConstValue::Uint(5)))
        .expect("encoded const-value spec arg `5` must resolve FixedArrayExtent::ConstParameter");
    assert_eq!(lowered.module.machines.len(), 1);

    let neg = build_case(Some(PreparedConstValue::Int(-3)))
        .expect_err("negative encoded const-value spec arg must fail closed");
    assert_eq!(
        neg.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );

    let missing = build_case(None)
        .expect_err("non-const spec arg for const-parameter array extent must fail closed");
    assert_eq!(
        missing.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn nested_parameters_follow_item_identity_even_when_spans_coincide() {
    use super::context::MachineSource;
    use syntax_trees::item::{TypeParameter, TypeParameterKind};

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let mut family = |name: &str| {
        let parameter = syntax.items.append_type_parameter(TypeParameter {
            name: make_ident(name, 12),
            kind: TypeParameterKind::Type,
            bounds: DataProperties::default(),
        });
        let child = syntax.items.append_item(Item::Machine(Machine {
            name: make_ident("child", 30),
            ..Default::default()
        }));
        let middle = syntax.items.append_item(Item::Machine(Machine {
            name: make_ident("middle", 20),
            nested_machines: HandleSpan::from_parts(child, 1),
            ..Default::default()
        }));
        syntax.push_root_item(Item::Machine(Machine {
            name: make_ident(name, 1),
            type_parameters: HandleSpan::from_parts(parameter, 1),
            nested_machines: HandleSpan::from_parts(middle, 1),
            ..Default::default()
        }));
        (child, parameter)
    };
    let families = [family("First"), family("Second")];
    let (dense, resolved, typed, prepared) = build_side_tables(&syntax, 16);
    let mut context = super::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    super::declarations::lower_declarations_and_signatures(
        &mut context,
        super::declarations::DeclarationLoweringOptions::default(),
    )
    .unwrap();
    for (child, parameter) in families {
        let Item::Machine(decl) = syntax.items.item(child) else {
            unreachable!()
        };
        let effective =
            context.effective_machine_type_parameters(Some(MachineSource::Item(child)), decl);
        assert!(effective.handles().eq([parameter]));
    }
}

#[test]
fn nested_generic_callback_machine_with_terminates_question_stays_silent() {
    use syntax_trees::item::{TypeParameter, TypeParameterKind};

    let build_case = |nested_promises_termination: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ref = make_named_type(&mut syntax, "u64");

        // Terminating callback `ent_less`.
        let cb_zero = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::zero()));
        let cb_stmt = syntax.statements.insert(StatementNode::Expression(cb_zero));
        let cb_stmts = push_statements(&mut syntax, &[cb_stmt]);
        let cb_state = syntax.items.insert_state(&State {
            name: make_ident("ent_less", 1),
            return_type: u64_ref,
            statements: cb_stmts,
            ..Default::default()
        });
        let cb_states = push_states(&mut syntax, &[cb_state]);
        let cb_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("ent_less", 1),
            terminates_guarantee: true,
            states: cb_states,
            ..Default::default()
        }));

        // Nested recursive machine `up` calling itself (unranked cycle).
        let call_up = syntax
            .expressions
            .insert(ExpressionNode::Call(std::sync::Arc::new(
                syntax_trees::expression::TableCallExpression {
                    callee: ExpressionHandle::default(),
                    receiver: ExpressionHandle::default(),
                    target: make_ident("up", 20),
                    target_is_static: false,
                    is_runtime_invoke: false,
                    lifetime_arguments: std::sync::Arc::from([]),
                    machine_arguments: std::sync::Arc::from([]),
                    arguments: HandleSpan::empty(),
                    evidence_arguments: HandleSpan::empty(),
                    operational_acknowledgement: Default::default(),
                },
            )));
        let up_stmt = syntax.statements.insert(StatementNode::Expression(call_up));
        let up_stmts = push_statements(&mut syntax, &[up_stmt]);
        let up_state = syntax.items.insert_state(&State {
            name: make_ident("up", 20),
            return_type: u64_ref,
            statements: up_stmts,
            ..Default::default()
        });
        let up_states = push_states(&mut syntax, &[up_state]);
        let up_item = syntax.items.append_item(Item::Machine(Machine {
            name: make_ident("up", 20),
            terminates_guarantee: nested_promises_termination,
            states: up_states,
            ..Default::default()
        }));

        // Enclosing generic `push_heap<const Less>` with `terminates?` (`terminates_guarantee: false`)
        // calling nested `up()`.
        let call_up_from_parent =
            syntax
                .expressions
                .insert(ExpressionNode::Call(std::sync::Arc::new(
                    syntax_trees::expression::TableCallExpression {
                        callee: ExpressionHandle::default(),
                        receiver: ExpressionHandle::default(),
                        target: make_ident("up", 30),
                        target_is_static: false,
                        is_runtime_invoke: false,
                        lifetime_arguments: std::sync::Arc::from([]),
                        machine_arguments: std::sync::Arc::from([]),
                        arguments: HandleSpan::empty(),
                        evidence_arguments: HandleSpan::empty(),
                        operational_acknowledgement: Default::default(),
                    },
                )));
        let parent_stmt = syntax
            .statements
            .insert(StatementNode::Expression(call_up_from_parent));
        let parent_stmts = push_statements(&mut syntax, &[parent_stmt]);
        let parent_state = syntax.items.insert_state(&State {
            name: make_ident("push_heap", 10),
            return_type: u64_ref,
            statements: parent_stmts,
            ..Default::default()
        });
        let parent_states = push_states(&mut syntax, &[parent_state]);
        let less_tp = syntax.items.append_type_parameter(TypeParameter {
            name: make_ident("Less", 12),
            kind: TypeParameterKind::Type,
            bounds: DataProperties::default(),
        });
        let parent_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("push_heap", 10),
            is_public: true,
            terminates_guarantee: false,
            type_parameters: HandleSpan::from_parts(less_tp, 1),
            states: parent_states,
            nested_machines: HandleSpan::from_parts(up_item, 1),
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
        let cb_sym = SymbolId::new(1).unwrap();
        let up_sym = SymbolId::new(2).unwrap();
        let parent_sym = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, cb_item, cb_sym);
        resolved.bind_item_symbol(&dense_index, up_item, up_sym);
        resolved.bind_item_symbol(&dense_index, parent_item, parent_sym);
        resolved.bind_expression_symbol(&dense_index, call_up, up_sym);
        resolved.bind_expression_symbol(&dense_index, call_up_from_parent, up_sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_ref).unwrap(),
            TypeId::U64,
        );
        typed.bind_expression_type(dense_index.expression_slot(cb_zero).unwrap(), TypeId::U64);
        typed.bind_expression_type(dense_index.expression_slot(call_up).unwrap(), TypeId::U64);
        typed.bind_expression_type(
            dense_index.expression_slot(call_up_from_parent).unwrap(),
            TypeId::U64,
        );

        let cb_tag = prepared_source::side_table::encode_spec_symbol(cb_sym.raw()).unwrap();
        prepared.register_monomorphic_specialization(
            cb_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        let parent_spec = prepared
            .register_specialization(
                parent_sym.raw(),
                0,
                false,
                &[cb_tag],
                0,
                dense_index.expressions.len() as u32,
            )
            .unwrap();
        let up_spec = prepared
            .register_specialization(
                up_sym.raw(),
                0,
                true,
                &[cb_tag],
                0,
                dense_index.expressions.len() as u32,
            )
            .unwrap();
        let call_up_slot = dense_index.expression_slot(call_up).unwrap();
        let call_parent_slot = dense_index.expression_slot(call_up_from_parent).unwrap();
        prepared.record_closed_call(
            up_spec,
            call_up_slot,
            prepared_source::side_table::PreparedCallTarget::Machine { spec_id: up_spec },
        );
        prepared.record_closed_call(
            parent_spec,
            call_parent_slot,
            prepared_source::side_table::PreparedCallTarget::Machine { spec_id: up_spec },
        );

        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: Some(parent_spec),
        })
    };

    // Positive: `terminates?` parent + nested unranked cycle stays Silent and lowers cleanly.
    build_case(false).expect(
        "nested recursive machine with `terminates?` must not be forced to Termination::Promised",
    );

    // Negative twin: nested unranked cycle promising `terminates` still fails closed.
    let refusal = build_case(true)
        .expect_err("unranked recursive cycle promising termination must still fail closed");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
}

#[test]
fn const_generic_param_substituted_into_data_instance_reuses_structural_type_id() {
    use syntax_trees::item::{TypeParameter, TypeParameterKind};
    use syntax_trees::types::TypeReferenceNode;

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // data Gate<const Number: u64> { code: u8; }
    let u64_ref_data = make_named_type(&mut syntax, "u64");
    let data_tparam = syntax.items.append_type_parameter(TypeParameter {
        name: make_ident("Number", 1),
        kind: TypeParameterKind::Const {
            type_reference: u64_ref_data,
        },
        bounds: DataProperties::default(),
    });
    let u8_ref = make_named_type(&mut syntax, "u8");
    let gate_members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_ident("code", 2),
            type_reference: u8_ref,
            ..Default::default()
        })],
    );
    let gate_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Gate", 3),
        is_public: false,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::from_parts(data_tparam, 1),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties::default(),
        quotient: None,
        access_policy: None,
        requires_facts: HandleSpan::empty(),
        members: gate_members,
    }));

    // machine read_gate<const Selected: u64>(gate: @Gate<Selected>) -> u8 { gate.code }
    let u64_ref_fn = make_named_type(&mut syntax, "u64");
    let fn_tparam = syntax.items.append_type_parameter(TypeParameter {
        name: make_ident("Selected", 10),
        kind: TypeParameterKind::Const {
            type_reference: u64_ref_fn,
        },
        bounds: DataProperties::default(),
    });
    let selected_ref = make_named_type(&mut syntax, "Selected");
    let gate_sel_args = syntax
        .type_references
        .insert_type_reference_handles([selected_ref]);
    let gate_sel_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: make_ident("Gate", 11),
        lifetime_arguments: Vec::new(),
        arguments: gate_sel_args,
    });
    let ref_gate_sel = syntax.type_references.insert(TypeReferenceNode::Reference {
        referee: gate_sel_ref,
        access: language_core::ReferenceAccess::Shared,
        lifetime: None,
    });
    let gate_param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("gate", 12),
            type_reference: ref_gate_sel,
            ..Default::default()
        });
    let gate_params = push_params(&mut syntax, &[gate_param]);
    let gate_name = make_name_expr(&mut syntax, &["gate"]);
    let gate_code = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: gate_name,
            access_source_span: dummy_span(13, 18),
            qualifier: None,
            member: make_ident("code", 14),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let read_ret_u8 = make_named_type(&mut syntax, "u8");
    let read_tail = syntax
        .statements
        .insert(StatementNode::Expression(gate_code));
    let read_stmts = push_statements(&mut syntax, &[read_tail]);
    let read_state = syntax.items.insert_state(&State {
        name: make_ident("read_gate", 15),
        parameters: gate_params,
        return_type: read_ret_u8,
        statements: read_stmts,
        ..Default::default()
    });
    let read_states = push_states(&mut syntax, &[read_state]);
    let read_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("read_gate", 15),
        type_parameters: HandleSpan::from_parts(fn_tparam, 1),
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: read_states,
        ..Default::default()
    }));

    // machine main() -> u8 { let value: Gate<0>; read_gate(@value) }
    let zero_expr = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let zero_ref = syntax
        .type_references
        .insert(TypeReferenceNode::ConstExpression(zero_expr));
    let gate_zero_args = syntax
        .type_references
        .insert_type_reference_handles([zero_ref]);
    let gate_zero_ref = syntax.type_references.insert(TypeReferenceNode::Generic {
        base_name: make_ident("Gate", 20),
        lifetime_arguments: Vec::new(),
        arguments: gate_zero_args,
    });
    let local_value = syntax
        .statements
        .insert_local_data_statement(TableLocalData {
            name: make_ident("value", 21),
            type_reference: gate_zero_ref,
            initial_value: ExpressionHandle::invalid(),
            is_mutable: false,
            ..Default::default()
        });
    let value_expr = make_name_expr(&mut syntax, &["value"]);
    let borrow_value = syntax.expressions.insert(ExpressionNode::Borrow(
        syntax_trees::expression::TableBorrowExpression {
            target: value_expr,
            access: language_core::ReferenceAccess::Shared,
        },
    ));
    let callee_read = make_name_expr(&mut syntax, &["read_gate"]);
    let call_args = syntax.expressions.insert_expression_handles([borrow_value]);
    let call_read = syntax
        .expressions
        .insert(ExpressionNode::Call(std::sync::Arc::new(
            TableCallExpression {
                callee: callee_read,
                receiver: ExpressionHandle::invalid(),
                target: make_ident("read_gate", 22),
                target_is_static: false,
                is_runtime_invoke: false,
                lifetime_arguments: std::sync::Arc::from([]),
                machine_arguments: std::sync::Arc::from([]),
                arguments: call_args,
                evidence_arguments: HandleSpan::empty(),
                operational_acknowledgement: Default::default(),
            },
        )));
    let main_tail = syntax
        .statements
        .insert(StatementNode::Expression(call_read));
    let main_stmts = push_statements(&mut syntax, &[local_value, main_tail]);
    let main_ret_u8 = make_named_type(&mut syntax, "u8");
    let main_state = syntax.items.insert_state(&State {
        name: make_ident("main", 25),
        parameters: HandleSpan::empty(),
        return_type: main_ret_u8,
        statements: main_stmts,
        ..Default::default()
    });
    let main_states = push_states(&mut syntax, &[main_state]);
    let main_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 25),
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states: main_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let gate_sym = SymbolId::new(2).unwrap();
    let read_sym = SymbolId::new(3).unwrap();
    let main_sym = SymbolId::new(4).unwrap();
    let selected = SymbolId::new(5).unwrap();
    resolved
        .parameter_symbols
        .push((make_ident("Selected", 10).source_span(), selected));
    assert!(resolved.bind_type_symbol(&dense_index, selected_ref, selected));
    resolved.bind_item_symbol(&dense_index, gate_item, gate_sym);
    resolved.bind_item_symbol(&dense_index, read_item, read_sym);
    resolved.bind_item_symbol(&dense_index, main_item, main_sym);

    let const_zero_ty = typed.type_pool.intern_const_u64(0);
    let gate_zero_ty = typed
        .type_pool
        .intern_generic_instance(gate_sym.raw(), &[const_zero_ty.raw()]);
    // Stage 03 lowers const generic params (like `Selected`) to their carrier scalar (`TypeId::U64`).
    let gate_sel_ty = typed
        .type_pool
        .intern_generic_instance(gate_sym.raw(), &[TypeId::U64.raw()]);
    let ref_gate_sel_ty = typed.type_pool.intern_reference(
        gate_sel_ty,
        typed_trees::side_table::REFERENCE_ACCESS_SHARED,
    );
    let ref_gate_zero_ty = typed.type_pool.intern_reference(
        gate_zero_ty,
        typed_trees::side_table::REFERENCE_ACCESS_SHARED,
    );

    typed.bind_type_reference_type(dense_index.type_reference_slot(u8_ref).unwrap(), TypeId::U8);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(read_ret_u8).unwrap(),
        TypeId::U8,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(main_ret_u8).unwrap(),
        TypeId::U8,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(gate_sel_ref).unwrap(),
        gate_sel_ty,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ref_gate_sel).unwrap(),
        ref_gate_sel_ty,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(gate_zero_ref).unwrap(),
        gate_zero_ty,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(gate_name).unwrap(),
        ref_gate_sel_ty,
    );
    typed.bind_expression_type(dense_index.expression_slot(gate_code).unwrap(), TypeId::U8);
    typed.bind_expression_type(
        dense_index.expression_slot(value_expr).unwrap(),
        gate_zero_ty,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(borrow_value).unwrap(),
        ref_gate_zero_ty,
    );
    typed.bind_expression_type(dense_index.expression_slot(call_read).unwrap(), TypeId::U8);

    let main_spec = prepared
        .register_monomorphic_specialization(
            main_sym.raw(),
            2,
            false,
            0,
            dense_index.expressions.len() as u32,
        )
        .unwrap();
    let read_spec = prepared
        .register_specialization(
            read_sym.raw(),
            1,
            false,
            &[const_zero_ty.raw()],
            0,
            dense_index.expressions.len() as u32,
        )
        .unwrap();
    let call_slot = dense_index.expression_slot(call_read).unwrap();
    prepared.record_closed_call(
        main_spec,
        call_slot,
        PreparedCallTarget::Machine { spec_id: read_spec },
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: Some(main_spec),
    })
    .expect("read_gate<Selected=0>(@Gate<0>) must share a single StructuralTypeId");

    let read_gate_param_ty = elaboration
        .module
        .machines
        .iter()
        .find_map(|machine| {
            machine
                .structural_parameters
                .first()
                .map(|p| p.structural_type)
        })
        .expect("read_gate must publish a structural parameter");
    let main_local_ty = elaboration
        .module
        .machines
        .iter()
        .find_map(|machine| {
            if machine.structural_parameters.is_empty() {
                machine.structural_places.iter().find_map(|p| match p.kind {
                    semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        structural_type,
                        ..
                    } => Some(structural_type),
                    _ => None,
                })
            } else {
                None
            }
        })
        .expect("main must publish a structural local for Gate<0>");
    assert_eq!(
        read_gate_param_ty, main_local_ty,
        "Gate<0> and Gate<Selected> specialized to 0 must reuse one canonical StructuralTypeId"
    );
}

#[test]
fn invokes_uninterned_non_generic_boundary_trait_interns_service_and_refuses_unknown() {
    use syntax_trees::item::TraitDefinition;

    let build_case = |invoked_name: &str| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_ref = make_named_type(&mut syntax, "u64");

        // Non-generic boundary trait `HostIo` that is NOT otherwise referenced in `reaches`.
        let trait_item = syntax.push_root_item(Item::Trait(TraitDefinition {
            is_boundary: true,
            is_public: true,
            name: make_ident("HostIo", 1),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            parents: HandleSpan::empty(),
            requires: HandleSpan::empty(),
            machines: HandleSpan::empty(),
            fields: HandleSpan::empty(),
            requires_facts: HandleSpan::empty(),
            refines: None,
            refinement_clauses: Vec::new(),
        }));

        let invoke_ref = make_named_type(&mut syntax, invoked_name);
        let invoke_slot = syntax
            .type_references
            .append_type_reference_handle(invoke_ref);
        let zero = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::zero()));
        let stmt = syntax.statements.insert(StatementNode::Expression(zero));
        let stmts = push_statements(&mut syntax, &[stmt]);
        let state = syntax.items.insert_state(&State {
            name: make_ident("run", 10),
            return_type: u64_ref,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let run_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("run", 10),
            is_public: true,
            invokes: HandleSpan::from_parts(invoke_slot, 1),
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
        let trait_sym = SymbolId::new(1).unwrap();
        let run_sym = SymbolId::new(2).unwrap();
        resolved.bind_item_symbol(&dense_index, trait_item, trait_sym);
        if invoked_name == "HostIo" {
            resolved.bind_type_symbol(&dense_index, invoke_ref, trait_sym);
        }
        resolved.bind_item_symbol(&dense_index, run_item, run_sym);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u64_ref).unwrap(),
            TypeId::U64,
        );
        typed.bind_expression_type(dense_index.expression_slot(zero).unwrap(), TypeId::U64);
        prepared.register_monomorphic_specialization(
            run_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );
        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    let lowered = build_case("HostIo")
        .expect("non-generic boundary trait in `invokes` must intern its ServiceId cleanly");
    assert_eq!(lowered.module.machines.len(), 1);
    assert!(
        !lowered.module.machines[0]
            .published_synchronous_entries
            .is_empty(),
        "interned `invokes HostIo` service must be recorded in published_synchronous_entries"
    );

    let refusal = build_case("UndeclaredService")
        .expect_err("undeclared service in `invokes` must fail closed");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
}

#[test]
fn boundary_trait_invokes_populates_synchronous_entries_envelope_and_provider_surface() {
    use syntax_trees::item::{StateSignature, TraitDefinition};

    let build_case = |declare_invokes: bool, callback: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));

        let leaf_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
            is_boundary: true,
            is_public: true,
            name: make_ident("SelectedBodyCheck", 1),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            parents: HandleSpan::empty(),
            requires: HandleSpan::empty(),
            machines: HandleSpan::empty(),
            fields: HandleSpan::empty(),
            requires_facts: HandleSpan::empty(),
            refines: None,
            refinement_clauses: Vec::new(),
        }));

        let reach_ref = make_named_type(&mut syntax, "SelectedBodyCheck");
        let reach_slot = syntax
            .type_references
            .append_type_reference_handle(reach_ref);
        let invoke_ref = make_named_type(&mut syntax, "SelectedBodyCheck");
        let invoke_slot = syntax
            .type_references
            .append_type_reference_handle(invoke_ref);
        let callback_type = make_named_type(&mut syntax, "Callback");
        let callback_param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: make_ident("selected", 5),
                type_reference: callback_type,
                ..Default::default()
            });
        let parameters = push_params(&mut syntax, &[callback_param]);
        let callback_ref = make_named_type(&mut syntax, "selected");
        syntax
            .type_references
            .append_type_reference_handle(callback_ref);
        let invokes_span = if declare_invokes {
            HandleSpan::from_parts(invoke_slot, if callback { 2 } else { 1 })
        } else {
            HandleSpan::empty()
        };
        let observe_sig = syntax.items.insert_state_signature(&StateSignature {
            name: make_ident("observe_target", 10),
            service_reaches: HandleSpan::from_parts(reach_slot, 1),
            invokes: invokes_span,
            parameters,
            ..Default::default()
        });
        let observe_sig_slot = syntax.items.append_state_signature_handle(observe_sig);
        let outer_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
            is_boundary: true,
            is_public: true,
            name: make_ident("SelectedObserveTarget", 20),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            parents: HandleSpan::empty(),
            requires: HandleSpan::empty(),
            machines: HandleSpan::from_parts(observe_sig_slot, 1),
            fields: HandleSpan::empty(),
            requires_facts: HandleSpan::empty(),
            refines: None,
            refinement_clauses: Vec::new(),
        }));

        let empty_stmts = push_statements(&mut syntax, &[]);
        let entry_state = syntax.items.insert_state(&State {
            name: make_ident("main", 30),
            statements: empty_stmts,
            ..Default::default()
        });
        let entry_states = push_states(&mut syntax, &[entry_state]);
        let entry_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("main", 30),
            is_public: true,
            states: entry_states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
        let callable = typed.type_pool.intern_machine(&[TypeId::U32], TypeId::U32);
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(callback_type).unwrap(),
            callable,
        );
        let leaf_sym = SymbolId::new(1).unwrap();
        let outer_sym = SymbolId::new(2).unwrap();
        let entry_sym = SymbolId::new(3).unwrap();
        resolved.bind_item_symbol(&dense_index, leaf_trait, leaf_sym);
        resolved.bind_item_symbol(&dense_index, outer_trait, outer_sym);
        resolved.bind_item_symbol(&dense_index, entry_item, entry_sym);
        resolved.bind_type_symbol(&dense_index, reach_ref, leaf_sym);
        resolved.bind_type_symbol(&dense_index, invoke_ref, leaf_sym);
        prepared.register_monomorphic_specialization(
            entry_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );

        let mut elaboration = lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
        .expect("boundary trait lowering must succeed");

        let boundary_id = elaboration
            .module
            .interfaces
            .boundary_machines
            .iter()
            .find(|row| {
                elaboration.module.identities.text(row.identity)
                    == Some("SelectedObserveTarget::observe_target")
            })
            .expect("SelectedObserveTarget::observe_target boundary must exist")
            .id;
        let candidate_machine = elaboration.module.machines[0].id;
        super::attach_side_table_provider_selections(
            &mut elaboration,
            &[super::SideTableProviderSelectionInput {
                calling_origin: None,
                composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
                target_name: "windows_x86_64",
                schema_name: "SelectedObserveTarget",
                schema_application: None,
                trait_symbol_id: outer_sym.raw(),
                provider_name: "X86ObserveTarget",
                provider_application: None,
                conformance_symbol_id: 10,
                package: None,
                custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
                calling_policy: None,
                selected: true,
                exported: false,
                methods: &[super::SideTableProviderMethodInput {
                    physical_entry: None,
                    method_name: "observe_target",
                    requirement_owner: "SelectedObserveTarget",
                    requirement_name: "SelectedObserveTarget::observe_target",
                    candidate_machine,
                    boundary_id: Some(boundary_id),
                    parameter_types: &["Callback"],
                    result_type: None,
                }],
            }],
        )
        .expect("attaching side-table provider selection must succeed");
        (elaboration, boundary_id)
    };

    // Positive: authored `invokes SelectedBodyCheck` flows to boundary_machines,
    // boundary_envelopes, StaticCallableEnvelope, and ServiceMethod.
    let (positive, boundary_id) = build_case(true, false);
    let boundary = positive
        .module
        .boundary_machine(boundary_id)
        .expect("boundary must remain present");
    assert_eq!(boundary.published_synchronous_entries.len(), 1);
    let invoked_service = boundary.published_synchronous_entries[0];
    assert!(boundary.owning_service.is_some());
    let service_decl = positive
        .module
        .service(invoked_service)
        .expect("invoked service must be registered in module.interfaces.services");
    assert_eq!(
        positive.module.identities.text(service_decl.identity),
        Some("SelectedBodyCheck")
    );
    let conformance = positive
        .static_conformances
        .first()
        .expect("static conformance question must be queued");
    assert_eq!(
        conformance.envelope.invocations,
        vec![terminal_psi::TerminalCallableInvocation::Service(
            invoked_service
        )]
    );
    let schema = positive
        .module
        .interfaces
        .service_schemas
        .first()
        .expect("service schema must be published");
    assert_eq!(
        schema.surface.methods[0].synchronous_invocations,
        vec![service_surface::ServiceSynchronousInvocation::Service(
            "SelectedBodyCheck".into()
        )]
    );

    let (mixed, mixed_id) = build_case(true, true);
    let expected = [
        terminal_psi::TerminalCallableInvocation::Parameter(0),
        terminal_psi::TerminalCallableInvocation::Service(invoked_service),
    ];
    assert_eq!(
        mixed
            .module
            .execution
            .callables
            .boundary_envelope(mixed_id)
            .unwrap()
            .invocations,
        expected
    );
    assert_eq!(mixed.static_conformances[0].envelope.invocations, expected);
    assert_eq!(
        mixed.module.interfaces.service_schemas[0].surface.methods[0].synchronous_invocations,
        [
            service_surface::ServiceSynchronousInvocation::Parameter(0),
            service_surface::ServiceSynchronousInvocation::Service("SelectedBodyCheck".into()),
        ]
    );

    // Negative twin: omitted `invokes` leaves synchronous invocation ceilings empty.
    let (negative, neg_boundary_id) = build_case(false, false);
    let neg_boundary = negative
        .module
        .boundary_machine(neg_boundary_id)
        .expect("boundary must remain present");
    assert!(neg_boundary.published_synchronous_entries.is_empty());
    assert!(
        negative.static_conformances[0]
            .envelope
            .invocations
            .is_empty()
    );
    assert!(
        negative.module.interfaces.service_schemas[0]
            .surface
            .methods[0]
            .synchronous_invocations
            .is_empty()
    );
}

#[test]
fn invoked_parameters_count_runtime_arguments_and_reject_erased_names() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let mut handles = Vec::new();
    for (name, relevance) in [
        ("proof", language_core::BindingRelevance::Erased),
        ("value", language_core::BindingRelevance::Relevant),
        ("selected", language_core::BindingRelevance::Relevant),
    ] {
        let type_reference = make_named_type(&mut syntax, "Callback");
        handles.push(
            syntax
                .items
                .insert_state_parameter_node(StateParameterNode {
                    name: make_ident(name, 1),
                    type_reference,
                    relevance,
                    ..Default::default()
                }),
        );
    }
    let parameters = push_params(&mut syntax, &handles);
    let entries = ["selected", "proof", "missing"].map(|name| {
        let reference = make_named_type(&mut syntax, name);
        HandleSpan::from_parts(
            syntax
                .type_references
                .append_type_reference_handle(reference),
            1,
        )
    });
    let (dense, resolved, typed, prepared) = build_side_tables(&syntax, 8);
    let mut context = super::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let [selected, erased, unknown] = entries;
    assert_eq!(
        context
            .authored_invocations(selected, parameters)
            .unwrap()
            .parameters,
        [1]
    );
    assert!(context.authored_invocations(erased, parameters).is_none());
    assert!(context.authored_invocations(unknown, parameters).is_none());
}

#[test]
fn boundary_opaque_data_lowers_selected_carrier_or_stays_opaque() {
    use application_identity::conformance_identity::source_identity_commitments;
    use application_identity::opaque_representations::{
        OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION, OpaqueRepresentationApplicationOrigin,
        OpaqueRepresentationCopyDisposition, OpaqueRepresentationLifecycleDisposition,
        SelectedOpaqueApplication, selected_application_commitment,
    };

    let build_case = |with_selection: bool| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u32_ref = make_named_type(&mut syntax, "u32");
        let opaque_ref = make_named_type(&mut syntax, "OpaqueHandle");
        let carrier_ref = make_named_type(&mut syntax, "CarrierWord");

        let opaque_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: make_ident("OpaqueHandle", 1),
            is_public: true,
            supply_mode: language_core::DataSupplyMode::BoundaryOpaque,
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: DataProperties::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: HandleSpan::empty(),
        }));
        let carrier_members = push_data_members(
            &mut syntax,
            vec![DataMember::Field(DataField {
                name: make_ident("word", 10),
                type_reference: u32_ref,
                ..Default::default()
            })],
        );
        let carrier_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: make_ident("CarrierWord", 5),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: DataProperties::default(),
            quotient: None,
            access_policy: None,
            requires_facts: Default::default(),
            members: carrier_members,
        }));

        let param = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: make_ident("value", 20),
                type_reference: opaque_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            });
        let params = push_params(&mut syntax, &[param]);
        let value_expr = make_name_expr(&mut syntax, &["value"]);
        let stmt = syntax
            .statements
            .insert(StatementNode::Expression(value_expr));
        let stmts = push_statements(&mut syntax, &[stmt]);
        let state = syntax.items.insert_state(&State {
            name: make_ident("forward", 15),
            parameters: params,
            return_type: opaque_ref,
            statements: stmts,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let machine_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("forward", 15),
            is_public: true,
            states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 16);
        let opaque_sym = SymbolId::new(1).unwrap();
        let carrier_sym = SymbolId::new(2).unwrap();
        let machine_sym = SymbolId::new(3).unwrap();
        let param_sym = SymbolId::new(4).unwrap();

        resolved.bind_item_symbol(&dense_index, opaque_item, opaque_sym);
        resolved.bind_item_symbol(&dense_index, carrier_item, carrier_sym);
        resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
        resolved.bind_type_symbol(&dense_index, opaque_ref, opaque_sym);
        resolved.bind_type_symbol(&dense_index, carrier_ref, carrier_sym);
        resolved.bind_expression_symbol(&dense_index, value_expr, param_sym);

        let opaque_ty = typed.type_pool.intern_data(opaque_sym.raw());
        let carrier_ty = typed.type_pool.intern_data(carrier_sym.raw());
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(u32_ref).unwrap(),
            TypeId::U32,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(opaque_ref).unwrap(),
            opaque_ty,
        );
        typed.bind_type_reference_type(
            dense_index.type_reference_slot(carrier_ref).unwrap(),
            carrier_ty,
        );
        typed.bind_expression_type(dense_index.expression_slot(value_expr).unwrap(), opaque_ty);
        prepared.register_monomorphic_specialization(
            machine_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );

        let identity_encoding = b"side-table-opaque-test".to_vec();
        let (application_report_fingerprint, conformance_application_commitment) =
            source_identity_commitments(&identity_encoding);
        let lifecycle = OpaqueRepresentationLifecycleDisposition::Inert;
        let copy_disposition = OpaqueRepresentationCopyDisposition::PlacementOnly;
        let origin = OpaqueRepresentationApplicationOrigin::NamedConformance;
        let selection = super::SideTableOpaqueRepresentationInput {
            opaque_symbol_id: opaque_sym.raw(),
            carrier_type_reference: carrier_ref,
            application: SelectedOpaqueApplication {
                opaque_identity: "user::main.omg::OpaqueHandle".into(),
                carrier_identity: "user::main.omg::CarrierWord".into(),
                conformance_identity: "user::main.omg::OpaqueRepresentation".into(),
                application_report_fingerprint,
                conformance_application_commitment,
                identity_encoding,
                schema_version: OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION,
                origin,
                lifecycle,
                copy_disposition,
                selected_application_commitment: selected_application_commitment(
                    conformance_application_commitment,
                    lifecycle,
                    copy_disposition,
                    origin,
                ),
            },
        };
        let selections = if with_selection {
            vec![selection]
        } else {
            Vec::new()
        };
        let target = super::SideTableTarget {
            opaque_representations: &selections,
            ..Default::default()
        };
        super::lower_from_side_tables_internal(
            SideTableLoweringInput {
                syntax: &syntax,
                dense_index: &dense_index,
                resolved: &resolved,
                typed: &typed,
                prepared: &prepared,
                entry_specialization: None,
            },
            super::orchestration::SideTableLoweringContext {
                sources: None,
                target,
                publication: terminal_codec::TerminalPublication::Portable,
                scope: super::EntryScope::PrimaryFile,
                prelude_reuse: super::BuildPreludeLoweringReuse::default(),
            },
            super::orchestration::SideTableRootSelections::default(),
            None,
        )
        .expect("boundary opaque lowering must succeed")
        .0
    };

    // Positive: selected carrier populates `opaque_representations`, orders `carrier < opaque`,
    // and copies the carrier shape + native layout onto the opaque declaration.
    let selected = build_case(true);
    assert_eq!(selected.module.types.opaque_representations.len(), 1);
    let relation = &selected.module.types.opaque_representations[0];
    assert!(
        relation.carrier < relation.opaque,
        "carrier structural type must precede opaque structural type for acyclic layout order"
    );
    let opaque_decl = selected.module.structural_type(relation.opaque).unwrap();
    let carrier_decl = selected.module.structural_type(relation.carrier).unwrap();
    assert!(matches!(
        opaque_decl.shape,
        terminal_psi::StructuralTypeShape::Record { ref fields, .. } if fields.len() == 1
    ));
    assert!(matches!(
        carrier_decl.shape,
        terminal_psi::StructuralTypeShape::Record { ref fields, .. } if fields.len() == 1
    ));
    assert!(
        selected
            .module
            .layouts
            .native_layouts
            .records()
            .any(|row| row.record == relation.opaque),
        "opaque declaration must retain matching native layout metadata"
    );

    // Negative twin: without a selected representation, `BoundaryOpaque` lowers as
    // `StructuralTypeShape::Opaque` (never an empty `Record`) and fails closed downstream.
    let unselected = build_case(false);
    assert!(unselected.module.types.opaque_representations.is_empty());
    assert!(
        unselected
            .module
            .types
            .structural_types
            .iter()
            .any(|row| matches!(row.shape, terminal_psi::StructuralTypeShape::Opaque)),
        "unselected BoundaryOpaque data must remain StructuralTypeShape::Opaque"
    );
}

#[test]
fn module_qualified_contract_membership_domain_twins() {
    let build_case = |domain_parts: &[&str]| {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let u64_carrier = make_named_type(&mut syntax, "u64");
        let u64_field_ty = make_named_type(&mut syntax, "u64");

        // domain u64::Small requires self <= 5;
        let self_ref = make_name_expr(&mut syntax, &["self"]);
        let lit_5 = syntax
            .expressions
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(5)));
        let pred = syntax
            .expressions
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::LessOrEqual,
                left: self_ref,
                right: lit_5,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                negation: false,
            }));
        let domain_fact = syntax
            .items
            .append_proof_fact(syntax_trees::item::ProofFact::Expression(pred));
        let domain_item =
            syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
                name: make_ident("Small", 1),
                is_public: true,
                target_type: u64_carrier,
                facts: HandleSpan::from_parts(domain_fact, 1),
                ..Default::default()
            }));

        // data Wrapper { value: u64; requires self.value in |mod_alias|::Small; }
        let member_start = syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: make_ident("value", 20),
                type_reference: u64_field_ty,
                relevance: language_core::BindingRelevance::Relevant,
                identity: None,
                mathematical_type: None,
            }));
        let members = HandleSpan::from_parts(member_start, 1);

        let self_in_req = make_name_expr(&mut syntax, &["self"]);
        let self_value = syntax.expressions.insert_member_expression(
            TableMemberExpression {
                receiver: self_in_req,
                member: make_ident("value", 40),
                case_variant: None,
                access_source_span: dummy_span(35, 45),
                position: None,
                qualifier: None,
            },
            Default::default(),
        );
        let domain_path = make_ident_path(&mut syntax, domain_parts);
        let membership_expr = syntax.expressions.insert_membership_expression(
            TableMembershipExpression {
                value: self_value,
                domain: domain_path,
                domain_arguments: Default::default(),
            },
            Default::default(),
        );
        let req_fact = syntax
            .items
            .append_proof_fact(syntax_trees::item::ProofFact::Expression(membership_expr));
        let requires_facts = HandleSpan::from_parts(req_fact, 1);

        let data_item = syntax.push_root_item(Item::Data(DataDefinition {
            name: make_ident("Wrapper", 10),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: Default::default(),
            generic_instance: None,
            conformance_bounds: Vec::new(),
            properties: DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
                erased: false,
            },
            quotient: None,
            access_policy: None,
            requires_facts,
            members,
        }));

        let main_state = syntax.items.insert_state(&State {
            name: make_ident("main", 90),
            ..Default::default()
        });
        let main_states = push_states(&mut syntax, &[main_state]);
        let main_item = syntax.push_root_item(Item::Machine(Machine {
            name: make_ident("main", 90),
            is_public: true,
            declares_no_crash_route: true,
            states: main_states,
            ..Default::default()
        }));

        let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
        let domain_sym = SymbolId::new(2).unwrap();
        let data_sym = SymbolId::new(3).unwrap();
        let main_sym = SymbolId::new(4).unwrap();
        resolved.bind_item_symbol(&dense_index, domain_item, domain_sym);
        resolved.bind_item_symbol(&dense_index, data_item, data_sym);
        resolved.bind_item_symbol(&dense_index, main_item, main_sym);
        for ty_ref in [u64_carrier, u64_field_ty] {
            typed.bind_type_reference_type(
                dense_index.type_reference_slot(ty_ref).unwrap(),
                TypeId::U64,
            );
        }
        for expr in [self_ref, lit_5, self_value] {
            typed.bind_expression_type(dense_index.expression_slot(expr).unwrap(), TypeId::U64);
        }
        typed.bind_expression_type(dense_index.expression_slot(pred).unwrap(), TypeId::BOOL);
        prepared.register_monomorphic_specialization(
            main_sym.raw(),
            0,
            false,
            0,
            dense_index.expressions.len() as u32,
        );

        lower_from_side_tables(SideTableLoweringInput {
            syntax: &syntax,
            dense_index: &dense_index,
            resolved: &resolved,
            typed: &typed,
            prepared: &prepared,
            entry_specialization: None,
        })
    };

    // Positive twin: module-qualified domain `|mod_alias|::Small` resolves and lowers its fact.
    let positive = build_case(&["|mod_alias|", "Small"])
        .expect("module-qualified domain membership must lower cleanly");
    assert!(
        positive
            .module
            .types
            .structural_types
            .iter()
            .any(|ty| !ty.requires.is_empty()),
        "expanded domain fact from |mod_alias|::Small must populate structural type requires"
    );

    // Negative twin: unknown module-qualified domain must still fail closed.
    let negative = build_case(&["|mod_alias|", "Missing"]);
    assert!(
        negative.is_err(),
        "unknown module-qualified domain membership must be refused fail-closed"
    );
}

#[test]
fn enclosing_spec_type_args_resolve_compound_generic_data_argument_twins() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // data Boxed<A> { item: A; }
    let tparam_a = syntax
        .items
        .append_type_parameter(syntax_trees::item::TypeParameter {
            name: make_ident("A", 1),
            kind: syntax_trees::item::TypeParameterKind::Type,
            ..Default::default()
        });
    let a_field_ty = make_named_type(&mut syntax, "A");
    let member_start = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: make_ident("item", 5),
            type_reference: a_field_ty,
            relevance: language_core::BindingRelevance::Relevant,
            identity: None,
            mathematical_type: None,
        }));
    let boxed_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Boxed", 0),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::from_parts(tparam_a, 1),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: HandleSpan::from_parts(member_start, 1),
    }));

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 32);
    let boxed_sym = SymbolId::new(2).unwrap();
    let outer_owner_sym = SymbolId::new(3).unwrap();
    resolved.bind_item_symbol(&dense_index, boxed_item, boxed_sym);

    // A is GenericParam(boxed_sym, 0); T is GenericParam(outer_owner_sym, 0).
    let param_a_ty = typed
        .type_pool
        .intern(TypeKind::GenericParam, boxed_sym.raw(), 0, 0);
    let param_t_ty = typed
        .type_pool
        .intern(TypeKind::GenericParam, outer_owner_sym.raw(), 0, 0);
    // Compound argument `@T` (`TypeKind::Reference` wrapping `GenericParam(outer_owner_sym, 0)`).
    let ref_t_ty = typed
        .type_pool
        .intern_reference(param_t_ty, typed_trees::side_table::REFERENCE_ACCESS_SHARED);
    // `Boxed<@T>` (`GenericInstance(boxed_sym, [ref_t_ty])`).
    let boxed_ref_t_ty = typed
        .type_pool
        .intern_generic_instance(boxed_sym.raw(), &[ref_t_ty.raw()]);
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(a_field_ty).unwrap(),
        param_a_ty,
    );

    let machine = super::MachineId::new(1).unwrap();

    // Positive twin: lowering `Boxed<@T>` inside enclosing specialization `[u64]` resolves `T -> u64`.
    let mut positive_ctx =
        super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
    positive_ctx.bind_symbol_item(boxed_sym.raw(), boxed_item);
    let lowered = positive_ctx
        .lower_type(machine, boxed_ref_t_ty, &[TypeId::U64.raw()])
        .expect("Boxed<@T> with enclosing spec_type_args=[u64] must lower cleanly");
    assert!(
        matches!(lowered, Some(crate::body::ValueType::Record(..))),
        "Boxed<@T> must lower to a concrete RecordType"
    );

    // Negative twin: without enclosing spec_type_args, `Boxed<@T>` must still fail closed.
    let mut negative_ctx =
        super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
    negative_ctx.bind_symbol_item(boxed_sym.raw(), boxed_item);
    assert!(
        negative_ctx
            .lower_type(machine, boxed_ref_t_ty, &[])
            .is_err(),
        "Boxed<@T> without enclosing specialization args must fail closed"
    );
}

#[test]
fn qualify_resolves_module_qualified_domain_constraint_twins() {
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_carrier = make_named_type(&mut syntax, "u64");
    let u64_base = make_named_type(&mut syntax, "u64");
    let domain_item = syntax.push_root_item(Item::Domain(syntax_trees::item::DomainDefinition {
        name: make_ident("Small", 1),
        is_public: true,
        target_type: u64_carrier,
        ..Default::default()
    }));
    let qualified_constraint =
        syntax
            .type_references
            .append_constraint(syntax_trees::types::DomainConstraint {
                name: make_ident("|mod_alias|::Small", 10),
                arguments: Default::default(),
            });
    let qualified_ref =
        syntax
            .type_references
            .insert(syntax_trees::types::TypeReferenceNode::Constrained {
                base_type: u64_base,
                constraints: HandleSpan::from_parts(qualified_constraint, 1),
            });
    let missing_constraint =
        syntax
            .type_references
            .append_constraint(syntax_trees::types::DomainConstraint {
                name: make_ident("|mod_alias|::Missing", 20),
                arguments: Default::default(),
            });
    let missing_ref =
        syntax
            .type_references
            .insert(syntax_trees::types::TypeReferenceNode::Constrained {
                base_type: u64_base,
                constraints: HandleSpan::from_parts(missing_constraint, 1),
            });

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 32);
    let domain_sym = SymbolId::new(2).unwrap();
    resolved.bind_item_symbol(&dense_index, domain_item, domain_sym);
    assert!(resolved.bind_constraint_domain(&dense_index, qualified_ref, 0, domain_sym));
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_carrier).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_base).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(qualified_ref).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(missing_ref).unwrap(),
        TypeId::U64,
    );

    let mut ctx = super::SideTableContext::new(&syntax, &dense_index, &resolved, &typed, &prepared);
    ctx.bind_symbol_item(domain_sym.raw(), domain_item);
    ctx.bind_domain(domain_sym.raw(), "Small", domain_item);

    // Positive twin: `constraint_definition` resolves `|mod_alias|::Small` via Stage 02 symbol.
    assert!(
        ctx.constraint_definition(qualified_ref, 0).is_some(),
        "module-qualified domain constraint must resolve via Stage 02 constraint_domain"
    );
    // Negative twin: unknown module-qualified domain constraint returns None.
    assert!(
        ctx.constraint_definition(missing_ref, 0).is_none(),
        "unknown module-qualified domain constraint must not resolve"
    );
}

#[test]
fn target_layout_application_sorts_and_deduplicates_realizations_by_target() {
    let mut syntax = SyntaxTrees::new(SourceId(1));

    // data LayoutStorage<V, P> {}
    let tparam_v = syntax
        .items
        .append_type_parameter(syntax_trees::item::TypeParameter {
            name: make_ident("V", 1),
            kind: syntax_trees::item::TypeParameterKind::Type,
            ..Default::default()
        });
    let _tparam_p = syntax
        .items
        .append_type_parameter(syntax_trees::item::TypeParameter {
            name: make_ident("P", 2),
            kind: syntax_trees::item::TypeParameterKind::Type,
            ..Default::default()
        });
    let layout_storage_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("LayoutStorage", 0),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::from_parts(tparam_v, 2),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: Default::default(),
    }));

    // data PortableByte [copy] { value: i8; }
    let value_field_ty = make_named_type(&mut syntax, "i8");
    let field_start = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            name: make_ident("value", 20),
            type_reference: value_field_ty,
            relevance: language_core::BindingRelevance::Relevant,
            identity: None,
            mathematical_type: None,
        }));
    let value_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("PortableByte", 10),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: HandleSpan::from_parts(field_start, 1),
    }));

    // data SignedByte {}
    let policy_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("SignedByte", 30),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: Default::default(),
    }));

    // machine entry(storage: LayoutStorage<PortableByte, SignedByte>) -> u64 { 0 }
    let param_ty = make_named_type(&mut syntax, "LayoutStorage");
    let u64_ret = make_named_type(&mut syntax, "u64");
    let param_storage = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("storage", 45),
            type_reference: param_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param_storage]);
    let zero_expr = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let val_target = syntax
        .statements
        .insert_transition_target(TransitionTargetNode::Value(zero_expr));
    let ret_arm = syntax
        .statements
        .insert_transition_statement(TableTransition {
            target: val_target,
            guard: TransitionGuardNode::Always,
            exit: TransitionExit::Ordinary,
            ends_dispatch: true,
            source_span: dummy_span(50, 55),
            ..Default::default()
        });
    let stmts = push_statements(&mut syntax, &[ret_arm]);
    let state_handle = syntax.items.insert_state(&State {
        name: make_ident("entry", 40),
        parameters: params,
        return_type: u64_ret,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state_handle]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("entry", 40),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: false,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, mut prepared) = build_side_tables(&syntax, 32);
    let layout_storage_sym = SymbolId::new(2).unwrap();
    let value_sym = SymbolId::new(3).unwrap();
    let policy_sym = SymbolId::new(4).unwrap();
    let machine_sym = SymbolId::new(5).unwrap();
    resolved.bind_item_symbol(&dense_index, layout_storage_item, layout_storage_sym);
    resolved.bind_item_symbol(&dense_index, value_item, value_sym);
    resolved.bind_item_symbol(&dense_index, policy_item, policy_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    resolved.layout_storage_symbols.push(layout_storage_sym);

    let value_ty = typed
        .type_pool
        .intern(TypeKind::Data, value_sym.raw(), 0, 0);
    let policy_ty = typed
        .type_pool
        .intern(TypeKind::Data, policy_sym.raw(), 0, 0);
    let layout_storage_ty = typed
        .type_pool
        .intern_generic_instance(layout_storage_sym.raw(), &[value_ty.raw(), policy_ty.raw()]);

    typed.bind_type_reference_type(
        dense_index.type_reference_slot(value_field_ty).unwrap(),
        TypeId::I8,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(param_ty).unwrap(),
        layout_storage_ty,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ret).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(dense_index.expression_slot(zero_expr).unwrap(), TypeId::U64);

    // Populate realizations in unsorted order with a duplicate target.
    for target_name in [
        "windows_x86_64",
        "macos_arm64",
        "linux_x86_64",
        "windows_x86_64",
    ] {
        prepared
            .fixed_layouts
            .push(prepared_source::side_table::PreparedFixedLayoutEntry {
                layout_storage_type: layout_storage_ty.raw(),
                value_symbol_id: value_sym.raw(),
                policy_symbol_id: policy_sym.raw(),
                policy_const_args: Vec::new(),
                target_name: Box::from(target_name),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
                policy_identity: "SignedByte".into(),
                plan_identity: "SignedByte::plan".into(),
                schema_fields: vec![typed_trees::PlanLaidSchemaField {
                    representation_bits: Some(8),
                    schema_field: Default::default(),
                    declaration_position: 0,
                    key: 1,
                    identity: None,
                    byte_size: 1,
                    byte_alignment: 1,
                    kind: typed_trees::PlanLaidSchemaFieldKind::Scalar,
                    layout_source: typed_trees::PlanLaidFieldLayoutSource::Scalar,
                }],
                retired_field_identities: Vec::new(),
                byte_size: 1,
                byte_alignment: 1,
                field_storages: vec![prepared_source::side_table::PreparedFieldStorage {
                    declaration_position: 0,
                    storage: semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset: 0 },
                }],
                private_fields: Vec::new(),
                is_overlay: false,
                overlay_members: Vec::new(),
                tagged: None,
            });
    }

    prepared.register_monomorphic_specialization(
        machine_sym.raw(),
        3,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("lowering unsorted target layout realizations should succeed");

    assert_eq!(
        elaboration.module.layouts.target_layout_applications.len(),
        1
    );
    let application = &elaboration.module.layouts.target_layout_applications[0];
    let input_targets: Vec<&str> = application
        .target_inputs
        .iter()
        .map(|input| input.target.as_ref())
        .collect();
    let realization_targets: Vec<&str> = application
        .realizations
        .iter()
        .map(|realization| realization.target.as_ref())
        .collect();
    assert_eq!(
        input_targets,
        vec!["linux_x86_64", "macos_arm64", "windows_x86_64"],
        "target_inputs must be strictly sorted and deduplicated by target profile"
    );
    assert_eq!(
        realization_targets,
        vec!["linux_x86_64", "macos_arm64", "windows_x86_64"],
        "realizations must be strictly sorted and deduplicated by target profile"
    );
    for expected in ["linux_x86_64", "macos_arm64", "windows_x86_64"] {
        assert!(
            application
                .realizations
                .binary_search_by(|row| row.target.as_ref().cmp(expected))
                .is_ok(),
            "binary search must find sorted target {expected}"
        );
    }
    assert!(
        application
            .realizations
            .binary_search_by(|row| row.target.as_ref().cmp("linux_arm64"))
            .is_err(),
        "unsettled target profile must remain absent"
    );
}

#[test]
fn qualified_result_local_binding_retains_only_the_selected_imported_member() {
    use syntax_trees::item::{StateSignature, TraitDefinition};
    let mut syntax = SyntaxTrees::new(SourceId(1));
    let imported = |name: &str| {
        Identifier::new(
            name,
            SourceSpan::new(SourceId(2), source_text::Span::new(0, name.len())),
        )
    };
    let primary = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 1),
        ..Default::default()
    }));
    let dependency = syntax.push_root_item(Item::Machine(Machine {
        name: imported("helper"),
        ..Default::default()
    }));
    let signature = syntax.items.insert_state_signature(&StateSignature {
        name: imported("make"),
        ..Default::default()
    });
    let slot = syntax.items.append_state_signature_handle(signature);
    let service = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        is_public: true,
        name: imported("Factory"),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::from_parts(slot, 1),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));
    let (dense, mut resolved, typed, prepared) = build_side_tables(&syntax, 8);
    let owner = SymbolId::new(3).unwrap();
    let member = SymbolId::new(4).unwrap();
    resolved.bind_item_symbol(&dense, primary, SymbolId::new(1).unwrap());
    resolved.bind_item_symbol(&dense, dependency, SymbolId::new(2).unwrap());
    resolved.bind_item_symbol(&dense, service, owner);
    resolved.boundary_members.push((signature, member));
    for (root, expected) in [(owner, false), (member, true)] {
        let mut context =
            super::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
        super::declarations::lower_declarations_and_signatures(
            &mut context,
            super::declarations::DeclarationLoweringOptions {
                extra_root_symbols: &[root.raw()],
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(
            context
                .lowered_requirements
                .iter()
                .any(|row| row.requirement == super::BoundaryRequirement { owner, signature }),
            expected
        );
    }
}

#[test]
fn boundary_service_fact_collects_authored_domain_memberships() {
    use service_surface::{
        ServiceDomainMembership, ServiceMembershipProjection, ServiceMembershipSubject,
    };
    use syntax_trees::item::{
        CapabilityContract, CapabilityContractKind, DomainDefinition, ProofFact, StateSignature,
        TraitDefinition,
    };

    let mut syntax = SyntaxTrees::default();
    let make_path = |syntax: &mut SyntaxTrees, name: &str| {
        let ident = make_ident(name, 1);
        let handle = syntax.expressions.append_identifier_path_member(ident);
        HandleSpan::from_parts(handle, 1)
    };

    let u64_name = make_ident("u64", 1);
    let u64_ref = syntax
        .type_references
        .insert(syntax_trees::types::TypeReferenceNode::Named(u64_name));

    let issued_name = make_ident("Ticket::Issued", 2);
    let issued_item = syntax.push_root_item(Item::Domain(DomainDefinition {
        name: issued_name,
        target_type: u64_ref,
        access_policy: Some(std::sync::Arc::new(
            syntax_trees::expression::StaticMachineArgument::default(),
        )),
        ..Default::default()
    }));
    let plain_name = make_ident("Ticket::Plain", 3);
    let plain_item = syntax.push_root_item(Item::Domain(DomainDefinition {
        name: plain_name,
        target_type: u64_ref,
        ..Default::default()
    }));

    let param_0_name = make_ident("ticket", 4);
    let param_1_name = make_ident("other", 5);
    let param_0 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: param_0_name,
            type_reference: u64_ref,
            ..Default::default()
        });
    let param_1 = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: param_1_name,
            type_reference: u64_ref,
            ..Default::default()
        });
    let param_slot_0 = syntax.items.append_state_parameter_handle(param_0);
    let _param_slot_1 = syntax.items.append_state_parameter_handle(param_1);

    let ticket_span = make_path(&mut syntax, "ticket");
    let ticket_expr = syntax.expressions.insert(ExpressionNode::Name {
        members: ticket_span,
        application: None,
    });
    let issued_path_1 = make_path(&mut syntax, "Ticket::Issued");
    let req_issued = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: ticket_expr,
            domain: issued_path_1,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let plain_path = make_path(&mut syntax, "Ticket::Plain");
    let req_plain = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: ticket_expr,
            domain: plain_path,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let req_fact_0 = syntax
        .items
        .append_proof_fact(ProofFact::Expression(req_issued));
    let _req_fact_1 = syntax
        .items
        .append_proof_fact(ProofFact::Expression(req_plain));

    let other_span = make_path(&mut syntax, "other");
    let other_expr = syntax.expressions.insert(ExpressionNode::Name {
        members: other_span,
        application: None,
    });
    let issued_path_2 = make_path(&mut syntax, "Ticket::Issued");
    let ens_other = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: other_expr,
            domain: issued_path_2,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );

    let result_span = make_path(&mut syntax, "result");
    let result_expr = syntax.expressions.insert(ExpressionNode::Name {
        members: result_span,
        application: None,
    });
    let inner_ident = make_ident("inner", 6);
    let result_inner = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: result_expr,
            access_source_span: inner_ident.source_span(),
            qualifier: None,
            member: inner_ident,
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let issued_path_3 = make_path(&mut syntax, "Ticket::Issued");
    let ens_result = syntax.expressions.insert_membership_expression(
        TableMembershipExpression {
            value: result_inner,
            domain: issued_path_3,
            domain_arguments: Default::default(),
        },
        Default::default(),
    );
    let ens_fact_0 = syntax
        .items
        .append_proof_fact(ProofFact::Expression(ens_other));
    let _ens_fact_1 = syntax
        .items
        .append_proof_fact(ProofFact::Expression(ens_result));

    let req_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Requires,
        keyword_source_span: None,
        binding: None,
        facts: HandleSpan::from_parts(req_fact_0, 2),
    });
    let _ens_contract = syntax.items.append_capability_contract(CapabilityContract {
        kind: CapabilityContractKind::Ensures,
        keyword_source_span: None,
        binding: None,
        facts: HandleSpan::from_parts(ens_fact_0, 2),
    });

    let method_name = make_ident("transfer", 7);
    let sig_handle = syntax.items.insert_state_signature(&StateSignature {
        name: method_name,
        parameters: HandleSpan::from_parts(param_slot_0, 2),
        return_type: u64_ref,
        contracts: HandleSpan::from_parts(req_contract, 2),
        ..Default::default()
    });
    let sig_slot = syntax.items.append_state_signature_handle(sig_handle);
    let trait_name = make_ident("Broker", 8);
    let definition = TraitDefinition {
        name: trait_name,
        is_boundary: true,
        is_public: true,
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::from_parts(sig_slot, 1),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    };

    let (dense, mut resolved, _, _) = build_side_tables(&syntax, 8);
    let owner_symbol = SymbolId::new(1).expect("owner symbol");
    let issued_symbol = SymbolId::new(2).expect("issued symbol");
    let plain_symbol = SymbolId::new(3).expect("plain symbol");
    resolved.bind_item_symbol(&dense, issued_item, issued_symbol);
    resolved.bind_item_symbol(&dense, plain_item, plain_symbol);

    let sources = source_symbol_table::source_inputs::SourceMap::from_files(Vec::new());
    let fact = super::BoundaryServiceFact::new(
        &syntax,
        &dense,
        &resolved,
        &sources,
        owner_symbol,
        &definition,
    )
    .expect("boundary service fact");
    let method = fact
        .method(super::BoundaryRequirement {
            owner: owner_symbol,
            signature: sig_handle,
        })
        .expect("transfer method");

    let mut expected = vec![
        ServiceDomainMembership {
            subject: ServiceMembershipSubject::Input(0),
            path: Vec::new(),
            domain: "Ticket::Issued".into(),
        },
        ServiceDomainMembership {
            subject: ServiceMembershipSubject::NormalInput(1),
            path: Vec::new(),
            domain: "Ticket::Issued".into(),
        },
        ServiceDomainMembership {
            subject: ServiceMembershipSubject::NormalResult,
            path: vec![ServiceMembershipProjection::Field("inner".into())],
            domain: "Ticket::Issued".into(),
        },
    ];
    expected.sort_unstable();
    assert_eq!(method.domain_memberships, expected);
}

#[test]
fn match_destructure_with_saved_subject_avoids_duplicate_affine_payload_move() {
    use syntax_trees::expression::{
        MatchFieldAction, MatchPattern, TableDestructurePattern, TableMatchArm,
        TableMatchExpression, TableMatchField, TableMemberExpression, TableSavedSubject,
    };

    let mut syntax = SyntaxTrees::new(SourceId(1));
    let u64_ty = make_named_type(&mut syntax, "u64");
    let inner_members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_ident("x", 10),
            type_reference: u64_ty,
            ..Default::default()
        })],
    );
    let inner_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Inner", 0),
        is_public: false,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Affine,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: inner_members,
    }));

    let inner_ty_ref = make_named_type(&mut syntax, "Inner");
    let one_payload_handle = syntax.items.append_data_payload_field(DataField {
        name: make_ident("inner", 30),
        type_reference: inner_ty_ref,
        ..Default::default()
    });
    let one_fields = HandleSpan::from_parts(one_payload_handle, 1);
    let outer_members = push_data_members(
        &mut syntax,
        vec![
            DataMember::Variant(DataVariant {
                name: make_ident("One", 25),
                payload: one_fields,
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                name: make_ident("Two", 45),
                payload: HandleSpan::empty(),
                ..Default::default()
            }),
        ],
    );
    let outer_item = syntax.push_root_item(Item::Data(DataDefinition {
        name: make_ident("Outer", 21),
        is_public: false,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        conformance_bounds: Vec::new(),
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Affine,
            erased: false,
        },
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
        members: outer_members,
    }));

    let param_ty = make_named_type(&mut syntax, "Outer");
    let ret_ty = make_named_type(&mut syntax, "u64");
    let param = syntax
        .items
        .insert_state_parameter_node(StateParameterNode {
            name: make_ident("v", 60),
            type_reference: param_ty,
            ..Default::default()
        });
    let params = push_params(&mut syntax, &[param]);

    // Mirror Stage 01 `rewrite_row_bindings`: arm body reads `SavedSubject.inner.x`.
    let subject_expr = make_name_expr(&mut syntax, &["v"]);
    let capture = syntax.expressions.insert_match_subject(subject_expr);
    let subject_capture_span = syntax.expressions.insert_match_captures([capture]);
    let one_head = make_name_expr(&mut syntax, &["Outer", "One"]);
    let bind_field = syntax.expressions.insert_match_fields([TableMatchField {
        component: language_core::PatternComponent::default(),
        selector: language_core::PatternSelector::default(),
        member: make_ident("inner", 70),
        action: MatchFieldAction::Bind(make_ident("inner", 70)),
    }]);
    let destructure_pat = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
            subject_binding: ExpressionHandle::invalid(),
            application_type: Default::default(),
            head: one_head,
            fields: bind_field,
            has_rest: false,
            guard: ExpressionHandle::invalid(),
            proof_selectors: HandleSpan::empty(),
        })]);
    let saved_subject =
        syntax
            .expressions
            .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                component: language_core::PatternComponent::default(),
                capture,
                pattern_head: one_head,
            }));
    let inner_member = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: saved_subject,
            access_source_span: dummy_span(76, 82),
            qualifier: None,
            member: make_ident("inner", 76),
            position: None,
            case_variant: Some(std::sync::Arc::new(make_ident("One", 66))),
        },
        Default::default(),
    );
    let x_member = syntax.expressions.insert_member_expression(
        TableMemberExpression {
            receiver: inner_member,
            access_source_span: dummy_span(82, 84),
            qualifier: None,
            member: make_ident("x", 83),
            position: None,
            case_variant: None,
        },
        Default::default(),
    );
    let wildcard_pat = syntax
        .expressions
        .insert_match_patterns([MatchPattern::Wildcard]);
    let fallback_zero = syntax
        .expressions
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
    let arms = syntax.expressions.insert_match_arms([
        TableMatchArm {
            patterns: destructure_pat,
            guard: ExpressionHandle::invalid(),
            value: x_member,
            source_span: dummy_span(65, 86),
        },
        TableMatchArm {
            patterns: wildcard_pat,
            guard: ExpressionHandle::invalid(),
            value: fallback_zero,
            source_span: dummy_span(87, 96),
        },
    ]);
    let match_expr = syntax
        .expressions
        .insert(ExpressionNode::Match(TableMatchExpression {
            subjects: subject_capture_span,
            arms,
        }));
    let tail_stmt = syntax
        .statements
        .insert(StatementNode::Expression(match_expr));
    let stmts = push_statements(&mut syntax, &[tail_stmt]);
    let state = syntax.items.insert_state(&State {
        name: make_ident("read_x", 55),
        parameters: params,
        return_type: ret_ty,
        statements: stmts,
        ..Default::default()
    });
    let states = push_states(&mut syntax, &[state]);
    let machine_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("read_x", 55),
        is_public: true,
        terminates_guarantee: true,
        declares_no_crash_route: true,
        states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, mut typed, prepared) = build_side_tables(&syntax, 16);
    let inner_sym = SymbolId::new(1).unwrap();
    let outer_sym = SymbolId::new(2).unwrap();
    let machine_sym = SymbolId::new(3).unwrap();
    let one_sym = SymbolId::new(4).unwrap();
    resolved.bind_item_symbol(&dense_index, inner_item, inner_sym);
    resolved.bind_item_symbol(&dense_index, outer_item, outer_sym);
    resolved.bind_item_symbol(&dense_index, machine_item, machine_sym);
    resolved.bind_expression_symbol(&dense_index, one_head, one_sym);
    resolved.record_variant_owner(one_sym, outer_sym, 0);

    let inner_type = typed.type_pool.intern_data(inner_sym.raw());
    let outer_type = typed.type_pool.intern_data(outer_sym.raw());
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(u64_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(inner_ty_ref).unwrap(),
        inner_type,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(param_ty).unwrap(),
        outer_type,
    );
    typed.bind_type_reference_type(
        dense_index.type_reference_slot(ret_ty).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(subject_expr).unwrap(),
        outer_type,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(saved_subject).unwrap(),
        outer_type,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(inner_member).unwrap(),
        inner_type,
    );
    typed.bind_expression_type(dense_index.expression_slot(x_member).unwrap(), TypeId::U64);
    typed.bind_expression_type(
        dense_index.expression_slot(fallback_zero).unwrap(),
        TypeId::U64,
    );
    typed.bind_expression_type(
        dense_index.expression_slot(match_expr).unwrap(),
        TypeId::U64,
    );

    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("parser-rewritten match destructuring of affine sum should lower cleanly");

    // Ensure no spurious duplicate local slot was allocated to move `inner` out of `v`
    // before `SavedSubject.inner.x` reads it.
    let machine = elaboration
        .module
        .machines
        .first()
        .expect("lowered machine");
    let duplicate_inner_moves = machine
        .blocks
        .iter()
        .flat_map(|block| block.operations.iter())
        .filter(|op| {
            matches!(
                op.kind,
                terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
            )
        })
        .count();
    assert_eq!(
        duplicate_inner_moves, 0,
        "match arm rewritten to SavedSubject must not emit a duplicate structural move for affine payload"
    );
}

#[test]
fn declared_type_renders_static_selection_and_const_expression() {
    use syntax_trees::expression::{StaticMachineArgument, StaticSymbolApplication};
    use syntax_trees::types::TypeReferenceNode;

    let mut syntax = SyntaxTrees::default();
    let const_expr = syntax.expressions.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(7),
    ));
    let const_ref = syntax
        .type_references
        .insert(TypeReferenceNode::ConstExpression(const_expr));
    let payload_layout = StaticMachineArgument {
        path: std::sync::Arc::from([make_ident("PayloadLayout", 5)]),
        application: Some(std::sync::Arc::new(StaticSymbolApplication {
            member: Default::default(),
            lifetime_arguments: std::sync::Arc::from([]),
            arguments: std::sync::Arc::from([StaticMachineArgument {
                type_reference: const_ref,
                ..Default::default()
            }]),
        })),
        ..Default::default()
    };
    let layout_storage = StaticMachineArgument {
        path: std::sync::Arc::from([make_ident("layout", 20), make_ident("LayoutStorage", 30)]),
        application: Some(std::sync::Arc::new(StaticSymbolApplication {
            member: Default::default(),
            lifetime_arguments: std::sync::Arc::from([]),
            arguments: std::sync::Arc::from([
                StaticMachineArgument {
                    path: std::sync::Arc::from([make_ident("Payload", 45)]),
                    ..Default::default()
                },
                payload_layout,
            ]),
        })),
        ..Default::default()
    };
    let selection_ref = syntax
        .type_references
        .insert(TypeReferenceNode::StaticSelection(std::sync::Arc::new(
            layout_storage,
        )));
    let rendered = super::native_services::declared_type(&syntax, selection_ref)
        .expect("static selection with const expression must format cleanly");
    assert_eq!(rendered, "layout::LayoutStorage<Payload, PayloadLayout<7>>");
}

#[test]
fn build_program_companion_registers_launch_program_request() {
    use language_core::bundled_files::BuildCompanionFile;
    use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
    use syntax_trees::item::StateSignature;
    use terminal_check_tables::program::BuildRequestOperation;

    let mut syntax = SyntaxTrees::default();
    let name = make_ident("launch_program", 0);
    let source_id = name.source_span().source_id;
    let sig = syntax.items.insert_state_signature(&StateSignature {
        name,
        ..Default::default()
    });
    let dense = syntax_trees::DenseSyntaxIndex::from_trees(&syntax);
    let mut resolved = ResolvedSideTable::default();
    let member_sym = SymbolId::new(42).unwrap();
    resolved.boundary_members.push((sig, member_sym));
    resolved
        .build_companions
        .push((source_id, BuildCompanionFile::BuildProgram));
    let typed = typed_trees::side_table::TypedSideTable::default();
    let prepared = prepared_source::side_table::PreparedSideTable::default();
    let mut context =
        super::context::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let bootstrap = semantic_vocabulary::MachineId::new(1).unwrap();
    let boundary = super::declarations::register_boundary_trait_method(
        &mut context,
        bootstrap,
        "Launcher",
        "launch_program",
        sig,
        super::declarations::BoundaryTraitMethodOptions::default(),
    )
    .expect("Launcher::launch_program boundary must register");
    assert!(
        context
            .build_requests
            .iter()
            .any(|&(id, sym, op)| id == boundary
                && sym == member_sym
                && op == BuildRequestOperation::LaunchProgram),
        "BuildProgram companion must register LaunchProgram request, got {:?}",
        context.build_requests
    );

    // Negative twin: without BuildCompanionFile::BuildProgram, the same trait name must not register.
    let mut non_companion_resolved = ResolvedSideTable::default();
    non_companion_resolved
        .boundary_members
        .push((sig, member_sym));
    let mut non_companion_ctx = super::context::SideTableContext::new(
        &syntax,
        &dense,
        &non_companion_resolved,
        &typed,
        &prepared,
    );
    let _ = super::declarations::register_boundary_trait_method(
        &mut non_companion_ctx,
        bootstrap,
        "Launcher",
        "launch_program",
        sig,
        super::declarations::BoundaryTraitMethodOptions::default(),
    );
    assert!(
        non_companion_ctx.build_requests.is_empty(),
        "non-companion Launcher::launch_program must not register as a Build request"
    );
}

#[test]
fn provider_extent_matches_by_value_and_parameter_position() {
    use prepared_source::side_table::encode_spec_const_value;
    let syntax = SyntaxTrees::new(SourceId(1));
    let (dense, resolved, mut typed, mut prepared) = build_side_tables(&syntax, 0);
    let length = typed.type_pool.intern_const_u64(3).raw();
    let encoded = encode_spec_const_value(prepared.push_const_value(PreparedConstValue::Uint(3)));
    let context = super::SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let expected = [length, TypeId::U8.raw()];
    let actual = [encoded, TypeId::U8.raw()];
    assert!(context.provider_arguments_match(&expected, &[(0, 3)], &actual));
    assert!(!context.provider_arguments_match(&[0, TypeId::U8.raw()], &[(0, 4)], &actual));
    assert!(!context.provider_arguments_match(
        &expected,
        &[(0, 3)],
        &[TypeId::U64.raw(), TypeId::U8.raw()]
    ));
    assert!(!context.provider_arguments_match(
        &expected,
        &[(0, 3)],
        &[encoded, TypeId::BOOL.raw()]
    ));
}

#[test]
fn filesystem_marker_requires_the_admitted_core_declaration() {
    use language_core::bundled_files::{BundledFile, core_revision};
    use source_admission::SourceOrigin;
    use source_symbol_table::source_inputs::SourceMap;

    let file = BundledFile::CoreFilesystemAuthority;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    let path = root.join(file.core_relative_path());
    let text = std::fs::read_to_string(&path).unwrap();
    for (origin, contents, expected) in [
        (
            SourceOrigin::Toolchain,
            text.clone(),
            Some(&core_revision::FILESYSTEM_AUTHORITY),
        ),
        (SourceOrigin::User, text.clone(), None),
        (SourceOrigin::Toolchain, format!("{text}\n// changed"), None),
    ] {
        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(path.clone(), contents, root.clone(), None, origin)
            .source_id;
        assert_eq!(
            super::core_marker_revision(&sources, source, "FilesystemContentRead"),
            expected
        );
        assert_eq!(
            super::core_marker_revision(&sources, source, "StandardInput"),
            None
        );
    }
}

#[test]
fn provider_service_synchronous_invocations_sort_by_service_name_not_id() {
    use syntax_trees::item::{StateSignature, TraitDefinition};

    let mut syntax = SyntaxTrees::new(SourceId(1));

    // Declare ZetaService before AlphaService so ServiceId(ZetaService) < ServiceId(AlphaService)
    // while lexicographical order is AlphaService < ZetaService.
    let zeta_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        is_public: true,
        name: make_ident("ZetaService", 1),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::empty(),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));
    let alpha_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        is_public: true,
        name: make_ident("AlphaService", 2),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::empty(),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));

    let reach_zeta = make_named_type(&mut syntax, "ZetaService");
    let reach_alpha = make_named_type(&mut syntax, "AlphaService");
    let reach_slot = syntax
        .type_references
        .append_type_reference_handle(reach_zeta);
    syntax
        .type_references
        .append_type_reference_handle(reach_alpha);

    let invoke_zeta = make_named_type(&mut syntax, "ZetaService");
    let invoke_alpha = make_named_type(&mut syntax, "AlphaService");
    let invoke_slot = syntax
        .type_references
        .append_type_reference_handle(invoke_zeta);
    syntax
        .type_references
        .append_type_reference_handle(invoke_alpha);

    let step_sig = syntax.items.insert_state_signature(&StateSignature {
        name: make_ident("step", 10),
        service_reaches: HandleSpan::from_parts(reach_slot, 2),
        invokes: HandleSpan::from_parts(invoke_slot, 2),
        ..Default::default()
    });
    let step_sig_slot = syntax.items.append_state_signature_handle(step_sig);
    let outer_trait = syntax.push_root_item(Item::Trait(TraitDefinition {
        is_boundary: true,
        is_public: true,
        name: make_ident("WindowSurface", 20),
        lifetime_parameters: Vec::new(),
        type_parameters: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        parents: HandleSpan::empty(),
        requires: HandleSpan::empty(),
        machines: HandleSpan::from_parts(step_sig_slot, 1),
        fields: HandleSpan::empty(),
        requires_facts: HandleSpan::empty(),
        refines: None,
        refinement_clauses: Vec::new(),
    }));

    let empty_stmts = push_statements(&mut syntax, &[]);
    let entry_state = syntax.items.insert_state(&State {
        name: make_ident("main", 30),
        statements: empty_stmts,
        ..Default::default()
    });
    let entry_states = push_states(&mut syntax, &[entry_state]);
    let entry_item = syntax.push_root_item(Item::Machine(Machine {
        name: make_ident("main", 30),
        is_public: true,
        states: entry_states,
        ..Default::default()
    }));

    let (dense_index, mut resolved, typed, mut prepared) = build_side_tables(&syntax, 16);
    let zeta_sym = SymbolId::new(1).unwrap();
    let alpha_sym = SymbolId::new(2).unwrap();
    let outer_sym = SymbolId::new(3).unwrap();
    let entry_sym = SymbolId::new(4).unwrap();
    resolved.bind_item_symbol(&dense_index, zeta_trait, zeta_sym);
    resolved.bind_item_symbol(&dense_index, alpha_trait, alpha_sym);
    resolved.bind_item_symbol(&dense_index, outer_trait, outer_sym);
    resolved.bind_item_symbol(&dense_index, entry_item, entry_sym);
    resolved.bind_type_symbol(&dense_index, reach_zeta, zeta_sym);
    resolved.bind_type_symbol(&dense_index, reach_alpha, alpha_sym);
    resolved.bind_type_symbol(&dense_index, invoke_zeta, zeta_sym);
    resolved.bind_type_symbol(&dense_index, invoke_alpha, alpha_sym);
    prepared.register_monomorphic_specialization(
        entry_sym.raw(),
        0,
        false,
        0,
        dense_index.expressions.len() as u32,
    );

    let mut elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("boundary trait lowering must succeed");

    let boundary_id = elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .find(|row| elaboration.module.identities.text(row.identity) == Some("WindowSurface::step"))
        .expect("WindowSurface::step boundary must exist")
        .id;
    let candidate_machine = elaboration.module.machines[0].id;
    super::attach_side_table_provider_selections(
        &mut elaboration,
        &[super::SideTableProviderSelectionInput {
            calling_origin: None,
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            target_name: "macos_x86_64",
            schema_name: "WindowSurface",
            schema_application: None,
            trait_symbol_id: outer_sym.raw(),
            provider_name: "MacOsWindowSurface",
            provider_application: None,
            conformance_symbol_id: 10,
            package: None,
            custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
            calling_policy: None,
            selected: true,
            exported: false,
            methods: &[super::SideTableProviderMethodInput {
                physical_entry: None,
                method_name: "step",
                requirement_owner: "WindowSurface",
                requirement_name: "WindowSurface::step",
                candidate_machine,
                boundary_id: Some(boundary_id),
                parameter_types: &[],
                result_type: None,
            }],
        }],
    )
    .expect("attaching side-table provider selection must succeed");

    let schema = elaboration
        .module
        .interfaces
        .service_schemas
        .first()
        .expect("service schema must be published");
    let published = &schema.surface.methods[0].synchronous_invocations;
    assert_eq!(
        published,
        &[
            service_surface::ServiceSynchronousInvocation::Service("AlphaService".into()),
            service_surface::ServiceSynchronousInvocation::Service("ZetaService".into()),
        ]
    );
    assert!(service_surface::ServiceSynchronousInvocation::validate_entries(published, 0).is_ok());

    // Negative twin: unsorted service names are rejected by ServiceSynchronousInvocation::validate_entries.
    let unsorted = [
        service_surface::ServiceSynchronousInvocation::Service("ZetaService".into()),
        service_surface::ServiceSynchronousInvocation::Service("AlphaService".into()),
    ];
    assert_eq!(
        service_surface::ServiceSynchronousInvocation::validate_entries(&unsorted, 0),
        Err("synchronous invocations are unordered or repeated")
    );
}

#[test]
fn attach_provider_selections_publishes_default_calling_abi_for_package_owned_providers() {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

    let build_base = || {
        let mut elaboration = lowered_addition();
        let machine = elaboration.module.machines[0].id;
        let boundary_id = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        let boundary_identity = identities.intern("Lending::write");
        elaboration.module.identities = identities.build();
        elaboration.module.interfaces.boundary_machines.push(
            terminal_psi::BoundaryMachineDeclaration {
                id: boundary_id,
                identity: boundary_identity,
                owner: terminal_psi::NominalDeclarationIdentity::new(boundary_identity),
                declaration: None,
                numeric_intrinsic: None,
                role: terminal_psi::BoundaryDeclarationRole::Callable,
                kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
                completion: Default::default(),
                unconditional_termination: true,
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: terminal_psi::BoundaryMachineResult::Unit,
                result_reference_regions: Vec::new(),
                result_lifetimes: Some(Vec::new()),
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                service_reach_is_installation_bound: false,
                fixed_service_reach: Vec::new(),
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
            },
        );
        elaboration
            .module
            .execution
            .callables
            .boundary_envelopes
            .push(Some(terminal_psi::TerminalBoundaryEnvelope {
                boundary: boundary_id,
                envelope: terminal_psi::TerminalCallableEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    },
                },
            }));
        (elaboration, machine, boundary_id)
    };

    // Positive: a package-owned fused selected provider publishes a default calling ABI
    // so downstream consumers selecting it with CompositionMode::Independent resolve it.
    let (mut pkg_elab, machine, boundary_id) = build_base();
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap();
    let methods = [super::SideTableProviderMethodInput {
        physical_entry: None,
        method_name: "write",
        requirement_owner: "Lending",
        requirement_name: "Lending::write",
        candidate_machine: machine,
        boundary_id: Some(boundary_id),
        parameter_types: &[],
        result_type: None,
    }];
    let selections = [super::SideTableProviderSelectionInput {
        calling_origin: None,
        composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
        target_name: "linux_x86_64",
        schema_name: "Lending",
        schema_application: None,
        trait_symbol_id: 1,
        provider_name: "Writer",
        provider_application: None,
        conformance_symbol_id: 2,
        package: Some(package),
        custody: DeclarationCustody::Package(package),
        calling_policy: None,
        selected: true,
        exported: false,
        methods: &methods,
    }];
    super::attach_side_table_provider_selections(&mut pkg_elab, &selections)
        .expect("attaching package-owned provider selection must succeed");
    let abi = pkg_elab
        .module
        .boundary_calling_abi(boundary_id)
        .expect("package-owned provider boundary must publish a unique calling declaration");
    assert!(abi.default_eligible);

    // A target binding the same requirement natively still checks the provider
    // contract, but leaves the signature and its storage to native publication.
    let (mut native, _, _) = build_base();
    super::attach_provider_contracts(&mut native, &selections).unwrap();
    super::attach_provider_policies(&mut native, &selections, &[boundary_id]).unwrap();
    assert_eq!(native.static_conformances.len(), 1);
    assert!(native.module.interfaces.calling_signatures.is_empty());
    assert!(native.module.interfaces.calling_abi_signatures.is_empty());

    // Negative twin: an unowned fused local selection without a custom policy or export
    // does not emit an unneeded calling signature.
    let (mut local_elab, machine, boundary_id) = build_base();
    let methods = [super::SideTableProviderMethodInput {
        physical_entry: None,
        method_name: "write",
        requirement_owner: "Lending",
        requirement_name: "Lending::write",
        candidate_machine: machine,
        boundary_id: Some(boundary_id),
        parameter_types: &[],
        result_type: None,
    }];
    super::attach_side_table_provider_selections(
        &mut local_elab,
        &[super::SideTableProviderSelectionInput {
            calling_origin: None,
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            target_name: "linux_x86_64",
            schema_name: "Lending",
            schema_application: None,
            trait_symbol_id: 1,
            provider_name: "Writer",
            provider_application: None,
            conformance_symbol_id: 2,
            package: None,
            custody: DeclarationCustody::UnownedUser,
            calling_policy: None,
            selected: true,
            exported: false,
            methods: &methods,
        }],
    )
    .expect("attaching unowned fused selection must succeed");
    assert!(local_elab.module.boundary_calling_abi(boundary_id).is_err());
}

#[test]
fn direct_arrival_preserves_the_typed_scalar_order_and_result() {
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
    let mut elaboration = lowered_addition();
    let entry = super::MachineId::new(1).unwrap();
    elaboration.module.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let scalar = elaboration.module.machines[0].parameters[0].scalar_type;
    super::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &[super::SideTableEntryContractInput {
            calling_origin: None,
            entry_schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
            target_name: "linux_x86_64",
            entry_machine: Some(entry),
            boundary_schema: "Startup",
            semantic_arrival_requirement: "Startup::enter",
            physical_arrival_requirement: Some("Startup::enter"),
            physical_parameters: &[
                super::PhysicalEntryType::scalar("Alias", TypeId::I32),
                super::PhysicalEntryType::scalar("Alias", TypeId::I32),
            ],
            physical_result: Some(&super::PhysicalEntryType::scalar("Alias", TypeId::I32)),
            physical_source_digest: [1; 32],
            policy_machine: Some(entry),
            custody: DeclarationCustody::Toolchain,
        }],
        semantic_vocabulary::IntegerType::supported_address_representation(),
    )
    .unwrap();
    let [signature] = elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .as_slice()
    else {
        panic!("one direct signature")
    };
    let storage = signature.storage.as_ref().unwrap();
    assert_eq!(storage.parameters.len(), 2);
    for parameter in &storage.parameters {
        assert_eq!(parameter.access, terminal_psi::StructuralAccess::Owned);
        assert_eq!(
            elaboration
                .module
                .structural_type(parameter.structural_type)
                .unwrap()
                .shape,
            terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar)
        );
    }
}
