use super::clause_terms::ClauseUse;
use super::contracts::{ClauseScope, ResultTerm};
use super::*;
use crate::body::ExpressionKind;
use crate::source_state::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableNamePath,
};
use crate::source_state::expression::{
    TableBinaryExpression, TableBorrowExpression, TableRangeExpression,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
use language_core::ReferenceAccess;
use numeric_literals::{FloatFormat, IntegerLiteral};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, ScalarTerm, ScalarType, ValueId,
};
use symbols::SymbolNameRef;

fn machine() -> MachineId {
    MachineId::new(1).unwrap()
}

fn refused_expression(
    typed: &TypedTrees,
    caller: Option<SymbolHandle>,
    node: ExpressionNode,
) -> (terminal_check_tables::RefusalReason, String) {
    let mut typed = typed.clone();
    let handle = typed.expression_table.insert(node);
    let mut program = Program::new(&typed, false);
    let id = match caller {
        Some(symbol) => program.reserve_row(symbol).unwrap(),
        None => program.next_identity().unwrap(),
    };
    let refusal = program.expression(id, &[], handle, None).unwrap_err();
    (refusal.reason, refusal.detail)
}

#[test]
fn nested_signature_failure_preserves_later_ids_and_reuses_only_the_tail() {
    let (typed, [outer, inner]) = unit_machines();
    let mut program = Program::new(&typed, false);
    let completed = || machine::MachineRow {
        signature: Signature::unread(),
        context: Default::default(),
    };
    let first = program.next_identity().unwrap();
    let failed = program.read_row(outer, |program, id| {
        let nested = program.read_row(inner, |_, _| Ok(completed()))?;
        assert_eq!(nested.get(), id.get() + 1);
        assert_eq!(program.machine_symbol(id)?, outer);
        Err(refuse_at(id, Unserved::Machine("outer signature refused")))
    });
    assert!(failed.is_err());
    assert!(!program.row_is_read(first));
    let second = MachineId::new(first.get() + 1).unwrap();
    assert!(program.row_is_read(second));
    assert_eq!(program.machine_symbol(second).unwrap(), inner);
    assert!(program.complete_row(second, completed()).is_err());
    let tail = program.next_identity().unwrap();
    assert!(
        program
            .read_row(outer, |_, id| Err(refuse_at(
                id,
                Unserved::Machine("tail refused")
            )))
            .is_err()
    );
    assert_eq!(
        program.read_row(outer, |_, _| Ok(completed())).unwrap(),
        tail
    );
}

#[test]
fn each_expression_kind_outside_the_subset_is_refused_by_name() {
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};
    let (typed, [caller, _]) = unit_machines();
    let invalid = ExpressionHandle::invalid();
    let cases = [
        (
            ExpressionNode::Borrow(TableBorrowExpression {
                target: invalid,
                access: ReferenceAccess::Shared,
            }),
            ForeignIdentity,
            "reference formation without its retained contextual type",
        ),
        (
            ExpressionNode::Range(TableRangeExpression {
                start: invalid,
                end: invalid,
                end_inclusive: false,
            }),
            Violation,
            "range expression cannot be evaluated as a standalone value",
        ),
        (
            ExpressionNode::ZeroValue(TypeReferenceHandle::invalid()),
            ForeignIdentity,
            "zero value without a type reference",
        ),
        (
            ExpressionNode::TypeExpression(TypeReferenceHandle::invalid()),
            Violation,
            "type expression",
        ),
        (
            ExpressionNode::UndeterminedNaN(FloatFormat::F32),
            Unsupported,
            "expression undetermined NaN",
        ),
        (
            ExpressionNode::Name(TableNamePath::default()),
            ForeignIdentity,
            "name without a symbol",
        ),
    ];
    let wrong: Vec<_> = cases
        .into_iter()
        .map(|(node, expected_reason, expected_detail)| {
            (
                refused_expression(&typed, Some(caller), node),
                (expected_reason, expected_detail),
            )
        })
        .filter(|((reason, detail), (expected_reason, expected_detail))| {
            reason != expected_reason || detail != expected_detail
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// The record type the hand-built slots below name as type 1. A slot's
/// type is looked up before a place is read (a reference is written
/// through, not replaced), so the type must be a row of the program.
fn plain_record() -> RecordType {
    RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        cleanup: None,
        identity: String::from("point"),
        shape: crate::StorageShape::Record(Vec::new()),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    }
}

#[test]
fn zero_values_require_complete_types_and_cannot_invent_reference_backing() {
    use terminal_psi::StructuralAccess;
    let typed = TypedTrees::default();
    let mut program = Program::new(&typed, false);
    let source = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let empty = program.push_record_row(plain_record(), Default::default());
    assert!(matches!(
        program
            .zero_value(machine(), ValueType::record(empty), None, source)
            .unwrap()
            .kind,
        ExpressionKind::Zero
    ));
    for (shape, expected) in [
        (
            crate::StorageShape::Reference {
                referent: empty,
                access: StructuralAccess::SharedBorrow,
            },
            "zero-established reference without backing",
        ),
        (
            crate::StorageShape::ElementView {
                element: empty,
                qualification: crate::body::Qualification::NONE,
                access: Some(StructuralAccess::MutableBorrow),
            },
            "zero-established mutable sequence",
        ),
        (
            crate::StorageShape::Opaque,
            "opaque initialization requires boundary-supplied contents",
        ),
    ] {
        let record = program.push_record_row(
            RecordType {
                shape,
                ..plain_record()
            },
            Default::default(),
        );
        let refusal = program
            .zero_value(machine(), ValueType::record(record), None, source)
            .unwrap_err();
        assert!(refusal.detail.contains(expected), "{}", refusal.detail);
    }
    let missing = semantic_vocabulary::StructuralTypeId::new(999).unwrap();
    assert!(
        program
            .zero_value(machine(), ValueType::record(missing), None, source)
            .is_err()
    );
}

#[test]
fn a_record_domain_catalog_keeps_the_declared_predicate_and_its_presence() {
    use crate::source_inputs::SourceMap;
    use crate::source_state::domain::{DomainDefinition, ProofFact};
    use language_core::DomainPredicatePresence;
    use semantic_vocabulary::Proposition;
    use source_admission::SourceOrigin;
    use source_admission::SourceResolutionStratum;
    use source_provenance::DependencyScope;
    use source_text::SourceSpan;

    // Each domain's subject is the record `Point`: lowering refuses a
    // record domain whose subject type has no exact identity.
    let text = "Never Always Bare Point";
    let mut sources = SourceMap::default();
    let source = sources
        .add_checked_instance(
            "domains.omg".into(),
            text,
            "domains".into(),
            None,
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;
    let mut builder = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = builder.insert_children(
        root,
        [
            (SymbolKind::Domain, (0, 5)),
            (SymbolKind::Domain, (6, 12)),
            (SymbolKind::Domain, (13, 17)),
            (SymbolKind::Data, (18, 23)),
        ]
        .map(|(kind, (start, end))| {
            (
                kind,
                SymbolNameRef::Source(SourceSpan::new(source, source_text::Span::new(start, end))),
            )
        }),
    );
    let domains = declarations.handles().take(3).collect::<Vec<_>>();
    let point = declarations.handle_at(3);
    let subjects = domains
        .iter()
        .map(|domain| {
            builder
                .insert_children(
                    *domain,
                    [(SymbolKind::Parameter, SymbolNameRef::Static("value"))],
                )
                .handle_at(0)
        })
        .collect::<Vec<_>>();
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let target_type = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: point,
        name: "Point".into(),
    });
    typed.push_data_definition(crate::source_state::data::DataDefinition {
        symbol: point,
        name: "Point".into(),
        ..Default::default()
    });
    for (((&symbol, name), predicate), subject_symbol) in domains
        .iter()
        .zip(["Never", "Always", "Bare"])
        .zip([Some(false), Some(true), None])
        .zip(subjects)
    {
        let (predicate_presence, facts) = if let Some(value) = predicate {
            let expression = typed
                .expression_table
                .insert(ExpressionNode::Boolean(value));
            (
                DomainPredicatePresence::Present,
                typed
                    .proof_facts
                    .insert_many([ProofFact::Expression(expression)]),
            )
        } else {
            (DomainPredicatePresence::Absent, arena::HandleSpan::empty())
        };
        let semantic_id = typed.semantic_domains.intern(name);
        typed.push_domain_definition(DomainDefinition {
            symbol,
            name: name.into(),
            semantic_id,
            subject_symbol,
            target_type,
            predicate_presence,
            facts,
            ..Default::default()
        });
    }
    let unprepared_instance = crate::body::DomainInstance {
        declaration: domains[0],
        identity: typed.semantic_domains.intern("unprepared instance"),
    };
    let mut program = Program::new(&typed, false);
    let carrier = program.record(machine(), point).unwrap();
    program
        .declared_domains
        .extend(domains.iter().map(|&symbol| DeclaredDomain {
            schema_scope: None,
            instance: crate::body::DomainInstance {
                declaration: symbol,
                identity: typed.domain_definition(symbol).unwrap().semantic_id,
            },
            carrier,
            required_memberships: crate::body::DomainSet::EMPTY,
            predicate: None,
            content_projection: None,
            complete_predicate_theory: false,
        }));
    let bodies = arena::IdTable::default();
    let components = program.prepare_call_components(&bodies, None).unwrap();
    program.prepare_domain_predicates(machine()).unwrap();
    let elaboration = crate::lower_program(
        None,
        &bodies,
        &components,
        crate::body::Signatures {
            theorems: &program.theorem_parameters,
            machines: &program.signatures,
            declarations: &program.declarations,
            declaration_aliases: None,
            binder_crash_relaxations: None,
            boundaries: &program.boundaries,
        },
        &program.records,
        &[],
        &program.callables,
        &program.boundaries,
        &crate::publication::reach::ServiceMap::default(),
        &program.external_providers,
        &program.static_contracts,
        terminal_codec::TerminalPublication::Invocation,
        Some(program.typed),
        Some(&program),
    )
    .unwrap();
    let domains = &elaboration.program.module.types.structural_domains;
    let predicates = domains
        .iter()
        .map(|domain| {
            domain
                .predicate
                .as_ref()
                .map(|predicate| &predicate.proposition)
        })
        .collect::<Vec<_>>();
    assert_eq!(
        predicates,
        [
            Some(&Proposition::Falsehood),
            Some(&Proposition::Truth),
            Some(&Proposition::Truth)
        ]
    );
    assert_eq!(
        domains
            .iter()
            .map(|domain| domain.complete_predicate_theory)
            .collect::<Vec<_>>(),
        [true, true, true],
        "translated clauses and an authored empty declaration have complete theories"
    );
    // A complete theory grants no establishment route or membership.
    assert!(domains.iter().all(|domain| {
        domain
            .required_memberships
            .as_ref()
            .is_some_and(Vec::is_empty)
            && domain.establishment_routes.is_none()
    }));

    // The same declaration cannot lend its predicate to another instance
    // whose applied theory was never prepared.
    let mut unprepared = Program::new(&typed, false);
    let carrier = unprepared.record(machine(), point).unwrap();
    unprepared.declared_domains.push(DeclaredDomain {
        schema_scope: None,
        instance: unprepared_instance,
        carrier,
        required_memberships: crate::body::DomainSet::EMPTY,
        predicate: None,
        content_projection: None,
        complete_predicate_theory: false,
    });
    let refusal = unprepared.prepare_domain_predicates(machine()).unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        refusal.detail,
        "domain application is missing its prepared theory"
    );
}

fn unit_machines() -> (TypedTrees, [SymbolHandle; 2]) {
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::state::State;
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let machines = builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("served")),
            (SymbolKind::Machine, SymbolNameRef::Static("holder")),
        ],
    );
    let symbols = [machines.handle_at(0), machines.handle_at(1)];
    let states = symbols.map(|machine| {
        builder
            .insert_children(machine, [(SymbolKind::State, SymbolNameRef::Static("run"))])
            .handle_at(0)
    });
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    for (symbol, state) in symbols.into_iter().zip(states) {
        let states = typed.machine_states.insert_many([State {
            symbol: state,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol,
            states,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        });
    }
    (typed, symbols)
}

#[test]
fn a_demanded_machine_holding_an_unserved_request_is_refused_by_name() {
    use crate::source_state::deferred_refusals::DeferredRequest;
    let (mut typed, [served, holder]) = unit_machines();
    let state = typed.machine_states(typed.machine_by_symbol(holder).unwrap())[0].symbol;
    let authored =
        source_text::SourceSpan::new(source_text::SourceId(1), source_text::Span::new(13, 19));
    for source_span in [None, Some(authored)] {
        typed.record_deferred_refusal(
            state,
            DeferredRequest::ReceiverCallSelection,
            source_span.unwrap_or_default(),
        );
        let mut program = Program::new(&typed, false);
        // The twin without a row is read; nothing demanded the holder yet.
        program.machine(served).expect("a machine with no row");
        let refusal = program.machine(holder).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Unsupported
        );
        assert_eq!(refusal.source_span, source_span);
        assert_eq!(
            refusal.detail,
            "declaration holding a call selected by its receiver's type, which no pass serves yet \
             while reading the signature of `holder`"
        );
        let in_clause = program
            .unfold_definition(machine(), holder, holder, |_, _, _| Ok(()))
            .err()
            .expect("a clause still demands its callee");
        assert_eq!(in_clause.reason, refusal.reason);
        assert_eq!(in_clause.source_span, source_span);
        assert!(
            in_clause
                .detail
                .contains("declaration holding a call selected by its receiver's type")
        );
        typed.deferred_refusals.clear();
    }
    // The same declaration without the row is read like its twin.
    Program::new(&typed, false)
        .machine(holder)
        .expect("the holder once its request is served");
}

#[test]
fn a_call_bound_to_no_declaration_is_refused_before_its_target_is_read() {
    use crate::source_state::expression::TableCallExpression;
    use crate::source_state::name::Identifier;
    let (typed, [served, _]) = unit_machines();
    let call = |target_symbol| {
        ExpressionNode::Call(Box::new(TableCallExpression {
            authored_operator: None,
            operational_acknowledgement: Default::default(),
            runtime_call: None,
            authored_call_selection: None,
            authored_call_binding: None,
            build_selection: arena::Handle::invalid(),
            authored_machine_application: arena::Handle::invalid(),
            exact_coercion_target: TypeReferenceHandle::invalid(),
            requirement_application: TypeReferenceHandle::invalid(),
            receiver: ExpressionHandle::invalid(),
            target_symbol,
            static_machine_parameter: SymbolHandle::invalid(),
            callback_result_relation: SymbolHandle::invalid(),
            target: Identifier::generated("method"),
            static_requirement_dispatch: None,
            machine_arguments: Box::new([]),
            quotient_operation: None,
            private_layout_operation: None,
            installed_interrupt_operation: None,
            layout_query: None,
            native_code_layout: None,
            arguments: Default::default(),
            evidence_arguments: Box::new([]),
        }))
    };
    let refused_foreign = |node: ExpressionNode| {
        let mut copy = typed.clone();
        let handle = copy.expression_table.insert(node);
        let mut program = Program::new(&copy, false);
        let id = program.next_identity().unwrap();
        let refusal = program.expression(id, &[], handle, None).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        refusal.detail
    };
    assert_eq!(
        refused_foreign(call(SymbolHandle::invalid())),
        "call without a bound target"
    );
    // A handle of no symbol in this table is as unbound as an absent one.
    assert_eq!(
        refused_foreign(call(SymbolHandle::from_parts(9_999, 1))),
        "call without a bound target"
    );
    // The twin passes target validation and reaches authored-source
    // validation. This low-level reader has not admitted a caller.
    assert_eq!(
        refused_foreign(call(served)),
        "authored occurrence without its source machine"
    );
    for target_symbol in [SymbolHandle::invalid(), SymbolHandle::from_parts(9_999, 1)] {
        let mut statements = typed.clone();
        let handle =
            statements
                .statement_table
                .insert(crate::source_state::statement::StatementNode::Call(
                    Box::new(crate::source_state::statement::TableCall {
                        target_symbol,
                        ..Default::default()
                    }),
                ));
        let refusal = Program::new(&statements, false)
            .call_statement_at(machine(), &[], handle)
            .unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert_eq!(refusal.detail, "call without a bound target");
    }
    // Runtime calls intentionally have no declaration target. They still
    // require their actual authored owner, rather than acquiring one here.
    let runtime_call = Some(crate::source_state::callable_values::RuntimeCallBinding::default());
    assert_eq!(
        refused_foreign(ExpressionNode::Call(Box::new(TableCallExpression {
            authored_operator: None,
            runtime_call,
            ..Default::default()
        }))),
        "authored occurrence without its source machine"
    );
    let mut statements = typed.clone();
    let handle =
        statements
            .statement_table
            .insert(crate::source_state::statement::StatementNode::Call(
                Box::new(crate::source_state::statement::TableCall {
                    runtime_call,
                    ..Default::default()
                }),
            ));
    let refusal = Program::new(&statements, false)
        .call_statement_at(machine(), &[], handle)
        .unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        refusal.detail,
        "authored occurrence without its source machine"
    );
}

#[test]
fn both_runtime_call_forms_refuse_a_static_target_before_reading_the_callee() {
    let (typed, [caller, target]) = unit_machines();
    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    let source = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let expression = crate::source_state::expression::TableCallExpression {
        target_symbol: target,
        runtime_call: Some(Default::default()),
        ..Default::default()
    };
    let statement = crate::source_state::statement::TableCall {
        target_symbol: target,
        runtime_call: Some(Default::default()),
        ..Default::default()
    };
    let handle = ExpressionHandle::invalid();
    for read in [
        program.call_statement(id, &[], &statement, source),
        program.call_expression(id, &[], &expression, handle, source),
    ] {
        let refusal = read.unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert_eq!(
            refusal.detail,
            "runtime call with static dispatch or evidence"
        );
    }
}

#[test]
fn targetless_runtime_calls_keep_their_actual_authored_caller() {
    use crate::source_state::callable_values::{RuntimeCallBinding, RuntimeCallableContract};
    use crate::source_state::expression::{NamePath, TableCallExpression};
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::{StateParameter, StateSignature};
    use crate::source_state::statement::{StatementNode, TableCall};

    for statement in [false, true] {
        let (mut typed, [caller, _]) = unit_machines();
        let state = typed.machine_by_symbol(caller).unwrap().states.start();
        let state_symbol = typed.machine_states.get(state).symbol;
        let children = typed.symbols.insert_generated_children(
            state_symbol,
            [
                (SymbolKind::Parameter, "callback"),
                (SymbolKind::CallableContract, "contract"),
            ],
        );
        let (parameter, signature) = (children.handle_at(0), children.handle_at(1));
        let unit = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let no_services = typed.service_reach_rows.intern(Vec::new());
        let contract = typed
            .runtime_callable_contracts
            .insert(RuntimeCallableContract {
                signature: StateSignature {
                    symbol: signature,
                    service_reach_row: no_services,
                    return_type: unit,
                    contract_axes: language_core::CallableContractAxes::CLOSED_NONE,
                    ..Default::default()
                },
                lexical_owner: caller,
                resolved_source: None,
            });
        typed.authored_service_reach_rows.push(
            crate::source_state::signature::AuthoredServiceReachRow {
                owner: signature,
                keyword_source_spans: Vec::new(),
                targets: Vec::new(),
                installation_bound: false,
            },
        );
        let carrier = typed
            .type_reference_table
            .insert(TypeReferenceNode::Callable { contract });
        let parameters = typed.state_parameters.insert_many([StateParameter {
            symbol: parameter,
            type_reference: carrier,
            ..Default::default()
        }]);
        let callee = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("callback")],
            parameter,
            parameter,
        ));
        let runtime_call = Some(RuntimeCallBinding { callee, contract });
        let (body, node) = if statement {
            let body = typed
                .statement_table
                .insert_statements([StatementNode::Call(Box::new(TableCall {
                    runtime_call,
                    ..Default::default()
                }))]);
            (
                body,
                crate::source_state::SourceNode::Statement(body.start()),
            )
        } else {
            let handle = typed.expression_table.insert(ExpressionNode::Call(Box::new(
                TableCallExpression {
                    authored_operator: None,
                    runtime_call,
                    ..Default::default()
                },
            )));
            let body = typed
                .statement_table
                .insert_statements([StatementNode::Expression(handle)]);
            (body, crate::source_state::SourceNode::Expression(handle))
        };
        {
            let mut state = typed.machine_states.get_mut(state);
            state.parameters = parameters;
            state.statement_nodes = body;
        }
        let mut program = Program::new(&typed, false);
        let id = program.machine(caller).expect("admit the actual caller");
        let scalar_type = program.callable_type(id, contract).unwrap();
        let slots = [Slot {
            symbol: parameter,
            value_type: ValueType::plain(scalar_type),
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let read = match node {
            crate::source_state::SourceNode::Expression(handle) => {
                program.expression(id, &slots, handle, None)
            }
            crate::source_state::SourceNode::Statement(handle) => {
                program.call_statement_at(id, &slots, handle)
            }
        }
        .expect("a runtime call intentionally has no declaration target");
        assert!(matches!(
            read.kind,
            ExpressionKind::Call {
                callee: crate::body::CallTarget::Selected { .. },
                ..
            }
        ));
        assert!(matches!(read.source, crate::SourceOrigin::AuthoredNode {
            source_member, owner, node: source_node, ..
        } if source_member == id && owner == caller && source_node == node));
    }
}

#[test]
fn case_membership_is_refused_after_its_operands_read() {
    let (mut typed, [caller, _]) = unit_machines();
    let left = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let right = typed
        .expression_table
        .insert(ExpressionNode::Boolean(false));
    let node = ExpressionNode::Binary(TableBinaryExpression {
        policy: numerics::arithmetic::ArithmeticDomain::Exact,
        policy_operands: None,
        negation: false,
        left,
        operator: BinaryOperator::CaseMembership,
        right,
    });
    let (reason, detail) = refused_expression(&typed, Some(caller), node);
    assert_eq!(reason, terminal_check_tables::RefusalReason::Violation);
    assert_eq!(detail, "case membership");
}

/// Wholly anonymous arithmetic is exact (numeric_values.md: anonymous
/// integer-literal division "is rational division, not truncation"). An
/// `i32` context gets `(2147483647 + 1) - 1` as the literal 2147483647,
/// where `i32` operations would overflow. `7 / 2` is `7/2`, which no
/// `i32` holds, so it is rejected rather than truncated to 3; `(10 / 4) *
/// 2` is 5 but lands only through an `as`; a value outside the context's
/// type is rejected too; and a remainder, which has no anonymous meaning,
/// is refused as unsupported.
#[test]
fn wholly_anonymous_arithmetic_lands_exactly_or_is_refused() {
    let i32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let (mut typed, [caller, _]) = unit_machines();
    let literal = |typed: &mut TypedTrees, value| {
        typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(value)))
    };
    let binary = |typed: &mut TypedTrees, left, operator, right| {
        typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left,
                operator,
                right,
            }))
    };
    let (maximum, one) = (
        literal(&mut typed, i64::from(i32::MAX)),
        literal(&mut typed, 1),
    );
    let past = binary(&mut typed, maximum, BinaryOperator::Add, one);
    let exact = binary(&mut typed, past, BinaryOperator::Subtract, one);
    let (ten, four, two, seven) = (
        literal(&mut typed, 10),
        literal(&mut typed, 4),
        literal(&mut typed, 2),
        literal(&mut typed, 7),
    );
    let quarter = binary(&mut typed, ten, BinaryOperator::Divide, four);
    let cancelled = binary(&mut typed, quarter, BinaryOperator::Multiply, two);
    let half = binary(&mut typed, seven, BinaryOperator::Divide, two);
    let outside = binary(&mut typed, maximum, BinaryOperator::Add, seven);
    let remainder = binary(&mut typed, seven, BinaryOperator::Modulo, two);
    let mut program = Program::new(&typed, false);
    let read = |program: &mut Program<'_>, handle| {
        program.expression(
            machine(),
            &[],
            handle,
            Some(ValueType::Scalar(
                i32_type,
                crate::body::Qualification::NONE,
            )),
        )
    };
    let missing_owner = read(&mut program, exact).unwrap_err();
    assert_eq!(
        missing_owner.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert!(missing_owner.detail.contains("no reserved row"));
    program.reserve_row(caller).unwrap();
    let landed = read(&mut program, exact).unwrap();
    assert!(matches!(
        landed.kind,
        ExpressionKind::Integer(IntegerValue::Signed(value)) if value == i128::from(i32::MAX)
    ));
    assert_eq!(
        landed.result,
        Some(ValueType::Scalar(
            i32_type,
            crate::body::Qualification::NONE
        ))
    );
    // The spec makes the first three errors in the program, so they are
    // rejected; a remainder is an operator the reader has no anonymous
    // meaning for.
    use terminal_check_tables::RefusalReason::Violation;
    for (handle, reason, expected) in [
        (
            half,
            Violation,
            "this anonymous calculation has the exact value 7/2 and lands in `i32`",
        ),
        (
            cancelled,
            Violation,
            "this part of an anonymous calculation is fractional, and the calculation lands its exact value 5 in `i32` without `as`",
        ),
        (
            outside,
            Violation,
            "this anonymous calculation has the exact value 2147483654, which does not fit in `i32`",
        ),
        (
            remainder,
            Violation,
            "anonymous operation has no exact rational meaning",
        ),
    ] {
        let refusal = read(&mut program, handle).unwrap_err();
        assert_eq!(refusal.reason, reason);
        assert!(refusal.detail.starts_with(expected), "{}", refusal.detail);
    }
    // `as` acknowledges the fractional intermediate, and only that: the
    // completed value must still be an integer that fits.
    let explicit = |handle| {
        program.anonymous_value(
            machine(),
            handle,
            Some(i32_type),
            super::types::AnonymousLanding::ExplicitAs,
        )
    };
    assert_eq!(
        explicit(cancelled).unwrap().value,
        bignum::BigInt::from_i64(5)
    );
    for handle in [half, outside] {
        assert!(matches!(
            explicit(handle),
            Err(refusal) if refusal.reason == Violation
        ));
    }
}

/// `result` in a contract is taken by the owner identity stage 02
/// recorded, never by its spelling: a name spelled `result` with no
/// identity is refused as a spelling, the result of another callable and
/// a result in an entry clause are refused, and a body cannot name it.
#[test]
fn result_is_taken_by_its_owner_identity_never_by_its_spelling() {
    use crate::source_state::name::Identifier;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    let mut symbols = SymbolTableBuilder::default();
    let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
    let other = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("other"));
    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let mut members = arena::HandleSpan::empty();
    typed
        .expression_table
        .push_name_path_member(&mut members, Identifier::generated("result"));
    let mut name = |reserved_result_of| {
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                reserved_result_of,
                ..TableNamePath::default()
            }))
    };
    let spelled = name(SymbolHandle::invalid());
    let mine = name(owner);
    let theirs = name(other);
    let mut program = Program::new(&typed, false);
    let u32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let result = ValueId::new(2).unwrap();
    let exit = ClauseScope {
        logical: None,
        subject: None,
        formal_fields: false,
        slots: &[],
        values: &[],
        bound: &[],
        owner,
        result: ResultTerm::Named(result, u32_type, crate::body::Qualification::NONE),
    };
    let entry = ClauseScope {
        result: ResultTerm::Absent("result in an entry clause"),
        ..exit
    };
    assert_eq!(
        program
            .clause_term(machine(), &exit, mine, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine())),
        Ok((
            ScalarTerm::Value {
                id: result,
                scalar_type: u32_type
            },
            ValueType::plain(u32_type)
        ))
    );
    let mut refusal = |scope: &ClauseScope<'_>, handle| {
        program
            .clause_term(machine(), scope, handle, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine()))
            .unwrap_err()
    };
    assert_eq!(
        refusal(&exit, theirs).detail,
        "contract result of another callable"
    );
    let entry_result = refusal(&entry, mine);
    assert_eq!(
        entry_result.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(entry_result.detail, "result in an entry clause");
    let spelled_err = program
        .clause_term(machine(), &exit, spelled, ClauseUse::Scalar(None))
        .and_then(|term| term.scalar(machine()))
        .unwrap_err();
    assert_eq!(
        spelled_err.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(spelled_err.detail, "name without a symbol");
    let body_result = program.expression(machine(), &[], mine, None).unwrap_err();
    assert_eq!(
        body_result.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        body_result.detail,
        "reserved result outside a contract term"
    );
}

/// A case is named by the declaration its path ends at. `Packet::Alpha`
/// in value position, as a data `requires` writes `self in
/// Packet::Alpha`, carries the sum as its head and the case as its
/// symbol: it names the case. A path that ends at the sum itself, or at
/// a field, names none.
#[test]
fn a_case_is_named_by_the_last_segment_of_its_path() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let packet = builder
        .insert_children(root, [(SymbolKind::Data, SymbolNameRef::Static("Packet"))])
        .handle_at(0);
    let members = builder.insert_children(
        packet,
        [
            (SymbolKind::Variant, SymbolNameRef::Static("Alpha")),
            (SymbolKind::Field, SymbolNameRef::Static("tag")),
        ],
    );
    let (alpha, tag) = (members.handle_at(0), members.handle_at(1));
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let mut path = |head_symbol, symbol| {
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                head_symbol,
                symbol,
                ..TableNamePath::default()
            }))
    };
    let qualified = path(packet, alpha);
    let by_head = path(alpha, SymbolHandle::invalid());
    let the_sum = path(packet, packet);
    let a_field = path(packet, tag);
    let program = Program::new(&typed, false);
    assert_eq!(program.named_case(qualified), Some(alpha));
    assert_eq!(program.named_case(by_head), Some(alpha));
    assert_eq!(program.named_case(the_sum), None);
    assert_eq!(program.named_case(a_field), None);
}

/// Every clause names the scalar input's immutable identity. The body's
/// mutable working binding does not change the meaning of a guarantee
/// or crash guard. Borrowed observations still need their own storage
/// correspondence, and missing input metadata supplies no identity.
#[test]
fn a_mutable_scalar_formal_keeps_its_input_identity_in_every_clause() {
    use crate::source_state::name::Identifier;
    let mut typed = TypedTrees::default();
    let formal = SymbolHandle::from_arena_index(3);
    let mut members = arena::HandleSpan::empty();
    typed
        .expression_table
        .push_name_path_member(&mut members, Identifier::generated("x"));
    let named = typed
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members,
            symbol: formal,
            ..TableNamePath::default()
        }));
    let mut program = Program::new(&typed, false);
    let u32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let value = ValueId::new(1).unwrap();
    let slot = |assignable| Slot {
        symbol: formal,
        value_type: ValueType::Scalar(u32_type, crate::body::Qualification::NONE),
        assignable,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    };
    let (mutable, immutable) = ([slot(true)], [slot(false)]);
    let values = [Some(value)];
    let scope = |slots, formal_fields| ClauseScope {
        logical: None,
        subject: None,
        formal_fields,

        slots,
        values: &values,
        bound: &[],
        owner: SymbolHandle::invalid(),
        result: ResultTerm::Absent("result in an entry clause"),
    };
    let term = Ok((
        ScalarTerm::Value {
            id: value,
            scalar_type: u32_type,
        },
        ValueType::plain(u32_type),
    ));
    let mut read = |scope: &ClauseScope<'_>| {
        program
            .clause_term(machine(), scope, named, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine()))
    };
    assert_eq!(read(&scope(&mutable, true)), term);
    assert_eq!(read(&scope(&mutable, false)), term);
    assert_eq!(read(&scope(&immutable, false)), term);
    let missing = ClauseScope {
        values: &[],
        ..scope(&mutable, false)
    };
    let missing_refusal = read(&missing).unwrap_err();
    assert_eq!(
        missing_refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(missing_refusal.detail, "formal identity");
    // A borrowed formal named bare is the reference itself; only `$x`
    // reads the scalar it refers to, which is storage at the formal's
    // place rather than an immutable input value.
    let borrowed = [Slot {
        borrowed: Some(language_core::ReferenceAccess::Mutable),
        ..slot(true)
    }];
    for formal_fields in [false, true] {
        let refusal = read(&scope(&borrowed, formal_fields)).unwrap_err();
        assert!(matches!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        ));
        assert!(
            refusal.detail.contains("Omega never inserts a dereference"),
            "{}",
            refusal.detail
        );
    }
    use crate::source_state::expression::{TableUnaryExpression, UnaryOperator};
    let dereferenced = typed
        .expression_table
        .insert(ExpressionNode::Unary(TableUnaryExpression {
            operator: UnaryOperator::Dereference,
            operand: named,
        }));
    let mut program = Program::new(&typed, false);
    let mut read = |scope: &ClauseScope<'_>| {
        program
            .clause_term(machine(), scope, dereferenced, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine()))
    };
    let ScalarType::Integer(integer) = u32_type else {
        unreachable!("u32 is an integer")
    };
    assert_eq!(
        read(&scope(&borrowed, true)),
        Ok((
            ScalarTerm::IntegerField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                root: semantic_vocabulary::PlaceId::new(1).unwrap(),
                path: Vec::new(),
                scalar_type: integer,
            },
            ValueType::plain(u32_type),
        ))
    );
    assert_eq!(
        read(&scope(&borrowed, false)).unwrap_err().detail,
        "contract borrowed formal outside an admitted storage clause"
    );
    let non_borrowed_refusal = read(&scope(&mutable, true)).unwrap_err();
    assert_eq!(
        non_borrowed_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        non_borrowed_refusal.detail,
        "dereference of other than a borrowed formal in a clause"
    );
}

#[test]
fn old_retains_the_existing_scalar_or_storage_input_and_its_policy() {
    use crate::body::{DomainSet, Policy, Qualification};
    use crate::source_state::expression::TableCallExpression;
    use crate::source_state::name::Identifier;
    use crate::source_symbols::builtin_function_symbols;
    use semantic_vocabulary::PlaceId;
    use symbols::BuiltinFunction;
    let mut builder = SymbolTableBuilder::new();
    let owner = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        owner,
        builtin_type_symbols()
            .into_iter()
            .chain(builtin_function_symbols())
            .chain([
                (SymbolKind::Parameter, SymbolNameRef::Static("x")),
                (SymbolKind::Parameter, SymbolNameRef::Static("foreign")),
                (SymbolKind::Machine, SymbolNameRef::Static("old")),
            ]),
    );
    let declared = symbols::BUILTIN_TYPE_COUNT + BuiltinFunction::COUNT;
    let formal = children.handles().nth(declared).unwrap();
    let foreign = children.handles().nth(declared + 1).unwrap();
    let impostor = children.handles().nth(declared + 2).unwrap();
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let builtin = typed
        .symbols
        .builtin_function_symbol(BuiltinFunction::ContentOld)
        .unwrap();
    let name = |typed: &mut TypedTrees, symbol, spelled, reserved_result_of| {
        let mut members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut members, Identifier::generated(spelled));
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                symbol,
                reserved_result_of,
                ..Default::default()
            }))
    };
    let named = name(&mut typed, formal, "x", SymbolHandle::invalid());
    let foreign_name = name(&mut typed, foreign, "foreign", SymbolHandle::invalid());
    let result = name(&mut typed, SymbolHandle::invalid(), "result", owner);
    let foreign_result = name(&mut typed, SymbolHandle::invalid(), "result", impostor);
    let call = |typed: &mut TypedTrees, target_symbol, arguments: &[ExpressionHandle]| {
        let arguments = typed
            .expression_table
            .insert_expression_handles(arguments.iter().copied());
        typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                authored_operator: None,
                operational_acknowledgement: Default::default(),
                runtime_call: None,
                authored_call_selection: None,
                authored_call_binding: None,
                build_selection: arena::Handle::invalid(),
                authored_machine_application: arena::Handle::invalid(),
                exact_coercion_target: TypeReferenceHandle::invalid(),
                requirement_application: TypeReferenceHandle::invalid(),
                receiver: ExpressionHandle::invalid(),
                target_symbol,
                static_machine_parameter: SymbolHandle::invalid(),
                callback_result_relation: SymbolHandle::invalid(),
                target: Identifier::generated("old"),
                static_requirement_dispatch: None,
                machine_arguments: Box::new([]),
                quotient_operation: None,
                private_layout_operation: None,
                installed_interrupt_operation: None,
                layout_query: None,
                native_code_layout: None,
                arguments,
                evidence_arguments: Box::new([]),
            })))
    };
    let old = call(&mut typed, builtin, &[named]);
    let dereferenced = typed.expression_table.insert(ExpressionNode::Unary(
        crate::source_state::expression::TableUnaryExpression {
            operator: crate::source_state::expression::UnaryOperator::Dereference,
            operand: named,
        },
    ));
    let old_referent = call(&mut typed, builtin, &[dereferenced]);
    let literal = typed
        .expression_table
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let old_literal = call(&mut typed, builtin, &[literal]);
    let old_result = call(&mut typed, builtin, &[result]);
    let old_foreign_result = call(&mut typed, builtin, &[foreign_result]);
    let old_foreign = call(&mut typed, builtin, &[foreign_name]);
    let lookalike = call(&mut typed, impostor, &[named]);
    let missing_argument = call(&mut typed, builtin, &[]);
    let extra_argument = call(&mut typed, builtin, &[named, named]);
    let wrapped_sum = |typed: &mut TypedTrees, left| {
        typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                left,
                operator: BinaryOperator::Add,
                right: literal,
                policy: numerics::arithmetic::ArithmeticDomain::Wrapping,
                policy_operands: None,
                negation: false,
            }))
    };
    let computed = wrapped_sum(&mut typed, named);
    let old_computed = call(&mut typed, builtin, &[computed]);
    let using_old = wrapped_sum(&mut typed, old);
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let value = ValueId::new(1).unwrap();
    let reference = typed.type_reference_table.insert(TypeReferenceNode::Named {
        name: Identifier::generated("u32"),
        symbol: children.handle_at(7),
    });
    let parameter_type = typed
        .mathematical_types
        .insert(crate::source_state::mathematical::MathematicalType::Ordinary(reference));
    let logical_inputs = logical::MathematicalInputs::new(
        &typed,
        machine(),
        arena::RootRows::from_slice(&[crate::source_state::mathematical::MathematicalParameter {
            symbol: formal,
            name: Identifier::generated("x"),
            relevance: language_core::BindingRelevance::Relevant,
            ty: parameter_type,
        }]),
        logical::MathematicalAddressContext::Binding(None),
    )
    .unwrap();
    let same_input = typed
        .expression_table
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            left: old,
            operator: BinaryOperator::Equal,
            right: named,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            policy_operands: None,
            negation: false,
        }));
    let completion =
        crate::source_state::signature::SignatureContract {
            kind: crate::source_state::signature::SignatureContractKind::Ensures,
            facts: typed.proof_facts.insert_many([
                crate::source_state::domain::ProofFact::Expression(same_input),
            ]),
            ..Default::default()
        };
    let slot = || Slot {
        symbol: formal,
        value_type: ValueType::plain(scalar_type),
        assignable: true,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    };
    let slots = [slot()];
    let values = [Some(value)];
    let scope = ClauseScope {
        logical: None,
        slots: &slots,
        values: &values,
        bound: &[],
        owner,
        result: ResultTerm::Named(ValueId::new(2).unwrap(), scalar_type, Qualification::NONE),
        subject: None,
        formal_fields: false,
    };
    let mut program = Program::new(&typed, false);
    let input = (
        ScalarTerm::value(value, scalar_type),
        ValueType::plain(scalar_type),
    );
    assert_eq!(
        program
            .clause_term(machine(), &scope, old, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine())),
        Ok(input.clone())
    );
    for entry_fields in [false, true] {
        let before_result = ClauseScope {
            formal_fields: entry_fields,
            result: ResultTerm::Absent("result outside an ensures clause"),
            ..scope
        };
        assert_eq!(
            program
                .clause_term(machine(), &before_result, old, ClauseUse::Scalar(None))
                .and_then(|term| term.scalar(machine())),
            Ok(input.clone())
        );
    }
    let immutable = [Slot {
        assignable: false,
        ..slot()
    }];
    assert_eq!(
        program
            .clause_term(
                machine(),
                &ClauseScope {
                    slots: &immutable,
                    ..scope
                },
                old,
                ClauseUse::Scalar(None)
            )
            .and_then(|term| term.scalar(machine())),
        Ok(input)
    );
    let booleans = [Slot {
        value_type: ValueType::plain(ScalarType::Boolean),
        ..slot()
    }];
    assert_eq!(
        program
            .clause_term(
                machine(),
                &ClauseScope {
                    slots: &booleans,
                    ..scope
                },
                old,
                ClauseUse::Scalar(None)
            )
            .and_then(|term| term.scalar(machine())),
        Ok((
            ScalarTerm::value(value, ScalarType::Boolean),
            ValueType::plain(ScalarType::Boolean)
        ))
    );
    assert_eq!(
        program
            .clause_text(&slots, old)
            .render(&|_| "given".to_owned()),
        "old(given)"
    );
    let detail = |program: &mut Program<'_>, scope: &ClauseScope<'_>, expression| {
        program
            .clause_term(machine(), scope, expression, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine()))
            .unwrap_err()
            .detail
    };
    let invalid_policy_operand =
        |program: &mut Program<'_>, scope: &ClauseScope<'_>, expression| {
            let refusal = program
                .clause_term(machine(), scope, expression, ClauseUse::Scalar(None))
                .and_then(|term| term.scalar(machine()))
                .unwrap_err();
            assert!(matches!(
                refusal.reason,
                terminal_check_tables::RefusalReason::Violation
            ));
            assert_eq!(refusal.detail, crate::policy::QUALIFIED_OPERAND);
        };
    let no_input = "old of a subject without an admitted invocation input";
    let literal_refusal = program
        .clause_term(
            machine(),
            &scope,
            old_literal,
            ClauseUse::Scalar(Some(scalar_type)),
        )
        .and_then(|term| term.scalar(machine()))
        .unwrap_err();
    assert_eq!(
        literal_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(literal_refusal.detail, no_input);
    assert_eq!(detail(&mut program, &scope, old_computed), no_input);
    let old_result_refusal = program
        .clause_term(
            machine(),
            &scope,
            old_result,
            ClauseUse::Scalar(Some(scalar_type)),
        )
        .and_then(|term| term.scalar(machine()))
        .unwrap_err();
    assert_eq!(
        old_result_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        old_result_refusal.detail,
        "result has no callable-entry value"
    );
    assert_eq!(
        detail(&mut program, &scope, old_foreign_result),
        "contract result of another callable"
    );
    assert_eq!(
        detail(&mut program, &scope, lookalike),
        "call target is not a machine declaration"
    );
    for expression in [missing_argument, extra_argument] {
        let refusal = program
            .clause_term(machine(), &scope, expression, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine()))
            .unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert_eq!(refusal.detail, "old of other than one subject");
    }
    let no_foreign = detail(&mut program, &scope, old_foreign);
    let forged = [(
        foreign,
        ScalarTerm::value(ValueId::new(999).unwrap(), scalar_type),
    )];
    assert_eq!(
        detail(
            &mut program,
            &ClauseScope {
                bound: &forged,
                ..scope
            },
            old_foreign
        ),
        no_foreign
    );
    let copied_input = [(foreign, ScalarTerm::value(value, scalar_type))];
    assert_eq!(
        detail(
            &mut program,
            &ClauseScope {
                bound: &copied_input,
                ..scope
            },
            old_foreign
        ),
        no_foreign,
        "a matching value ID does not turn a static name into a runtime input"
    );
    let wrong_carrier = [(foreign, ScalarTerm::value(value, ScalarType::Boolean))];
    assert_eq!(
        detail(
            &mut program,
            &ClauseScope {
                bound: &wrong_carrier,
                ..scope
            },
            old_foreign
        ),
        no_foreign
    );
    let bound_constant = [(
        foreign,
        ScalarTerm::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(1),
        },
    )];
    assert_eq!(
        detail(
            &mut program,
            &ClauseScope {
                bound: &bound_constant,
                ..scope
            },
            old_foreign
        ),
        no_foreign
    );
    let erased = [Slot {
        erased: true,
        ..slot()
    }];
    assert_eq!(
        detail(
            &mut program,
            &ClauseScope {
                slots: &erased,
                ..scope
            },
            old
        ),
        no_input
    );
    assert_eq!(
        detail(
            &mut program,
            &ClauseScope {
                values: &[],
                ..scope
            },
            old
        ),
        "formal identity"
    );
    // `old($x)` is the entry revision of the place `x` refers to. `old(x)`
    // names the reference itself, which is no scalar value.
    let borrowed = [Slot {
        borrowed: Some(ReferenceAccess::Mutable),
        ..slot()
    }];
    let through_reference = ClauseScope {
        slots: &borrowed,
        ..scope
    };
    assert!(
        detail(&mut program, &through_reference, old).contains("Omega never inserts a dereference")
    );
    assert_eq!(
        program
            .clause_term(
                machine(),
                &through_reference,
                old_referent,
                ClauseUse::Scalar(None)
            )
            .and_then(|term| term.scalar(machine())),
        Ok((
            ScalarTerm::IntegerField {
                version: semantic_vocabulary::ContentPlaceVersion::Entry,
                root: PlaceId::new(1).unwrap(),
                path: Vec::new(),
                scalar_type: integer,
            },
            borrowed[0].value_type
        ))
    );
    let forged_field = [(
        foreign,
        ScalarTerm::IntegerField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: Vec::new(),
            scalar_type: integer,
        },
    )];
    assert!(
        program
            .clause_term(
                machine(),
                &ClauseScope {
                    slots: &borrowed,
                    bound: &forged_field,
                    ..scope
                },
                old_foreign,
                ClauseUse::Scalar(None)
            )
            .and_then(|term| term.scalar(machine()))
            .is_err(),
        "a bound constant cannot impersonate the runtime input's field"
    );
    let domain = [Slot {
        value_type: ValueType::Scalar(
            scalar_type,
            Qualification {
                policy: None,
                domains: DomainSet::EMPTY
                    .with(crate::body::DomainInstance {
                        declaration: foreign,
                        identity: semantic_vocabulary::SemanticDomainId::NULL,
                    })
                    .unwrap(),
            },
        ),
        ..slot()
    }];
    let domain_scope = ClauseScope {
        slots: &domain,
        ..scope
    };
    assert_eq!(
        program
            .clause_term(machine(), &domain_scope, old, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine())),
        Ok((ScalarTerm::value(value, scalar_type), domain[0].value_type))
    );
    for expression in [using_old, computed] {
        invalid_policy_operand(&mut program, &domain_scope, expression);
    }
    let erased_qualification = [(foreign, ScalarTerm::value(value, scalar_type))];
    assert_eq!(
        detail(
            &mut program,
            &ClauseScope {
                bound: &erased_qualification,
                ..domain_scope
            },
            old_foreign
        ),
        no_foreign
    );
    let qualified = [Slot {
        value_type: ValueType::Scalar(scalar_type, Qualification::of_policy(Policy::Wrapping)),
        ..slot()
    }];
    let qualified_scope = ClauseScope {
        slots: &qualified,
        ..scope
    };
    assert!(
        program
            .clause_term(machine(), &qualified_scope, old, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(machine()))
            .is_ok()
    );
    for expression in [using_old, computed] {
        invalid_policy_operand(&mut program, &qualified_scope, expression);
    }
    // A projected invocation keeps the same source input at normal
    // completion. Its guarantee is still an obligation of the ordinary
    // call/return body, rather than an entry premise or executable snapshot.
    let logical = logical_inputs.scope(
        machine(),
        logical::MathematicalAddressContext::Binding(None),
        &[],
    );
    let completion_scope = ClauseScope {
        logical: Some(logical.normal_return()),
        slots: &[],
        values: &[],
        result: ResultTerm::Absent("result of a Unit logical callable"),
        ..scope
    };
    for expression in [named, old] {
        assert_eq!(
            program
                .clause_term(
                    machine(),
                    &completion_scope,
                    expression,
                    ClauseUse::Scalar(None)
                )
                .and_then(|term| term.scalar(machine())),
            Ok((
                ScalarTerm::value(value, scalar_type),
                ValueType::plain(scalar_type)
            ))
        );
    }
    let no_logical_foreign = detail(&mut program, &completion_scope, old_foreign);
    assert_eq!(
        detail(
            &mut program,
            &ClauseScope {
                bound: &copied_input,
                ..completion_scope
            },
            old_foreign,
        ),
        no_logical_foreign,
        "a static substitution does not become a projected invocation input"
    );
    let (signature, names) = logical
        .signature(&mut program, owner, &[&completion])
        .unwrap();
    assert!(
        signature.requires.is_empty(),
        "the guarantee is not an entry fact"
    );
    assert_eq!(
        signature.ensures,
        [semantic_vocabulary::Proposition::Equal(
            ScalarTerm::value(value, scalar_type),
            ScalarTerm::value(value, scalar_type),
        )]
    );
    assert_eq!(names.ensures.len(), 1);
    let callee = MachineId::new(2).unwrap();
    let source = crate::SourceOrigin::Unpositioned(crate::Unpositioned::ConformanceWitness);
    let call = crate::body::Expression {
        call_context: None,
        kind: ExpressionKind::Call {
            callee: callee.into(),
            arguments: vec![crate::body::Expression {
                call_context: None,
                kind: ExpressionKind::Slot(0),
                result: Some(ValueType::plain(scalar_type)),
                source,
            }],
            designated: None,
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: Vec::new(),
            forwarded_binders: Vec::new(),
            proof_arguments: Vec::new(),
        },
        result: None,
        source,
    };
    let mut signatures = IdTable::default();
    signatures.push(signature.clone());
    signatures.push(crate::body::Signature {
        ensures: Vec::new(),
        ..signature.clone()
    });
    let mut bodies = IdTable::default();
    bodies.push(crate::callable_refinement_body(&signature, call));
    bodies.push(crate::body::Body {
        assembly_target_requirement: Default::default(),
        slots: signature.parameters.clone(),
        statements: Vec::new(),
    });
    let lowered = crate::lower_generic(
        machine(),
        &bodies,
        &signatures,
        &IdTable::default(),
        &[callee],
    )
    .unwrap();
    let table = lowered.tables.machines.get(machine()).unwrap();
    assert_eq!(table.invocations.len(), 1);
    assert_eq!(
        table
            .obligations
            .iter()
            .filter(|(_, row)| matches!(
                row.kind,
                terminal_check_tables::obligations::ObligationKind::NormalGuarantee { .. }
            ))
            .count(),
        1,
        "the required guarantee is owed after the abstract call returns"
    );
    assert_eq!(lowered.requirements, [callee]);
    assert!(
        program.expression(machine(), &slots, old, None).is_err(),
        "old has no executable implementation"
    );
}

/// Record constructs this slice does not serve are each refused under
/// their own name, and a member or literal the typed trees hold only as a
/// spelling is refused as a spelling, before anything is read from it.
#[test]
fn each_place_expression_outside_the_slice_is_refused_by_name() {
    use crate::source_state::expression::{
        TableMatchExpression, TableMemberExpression, TableStructLiteral,
    };
    let (typed, [caller, _]) = unit_machines();
    let member = |case_variant| {
        ExpressionNode::Member(TableMemberExpression {
            receiver: ExpressionHandle::invalid(),
            selection: crate::source_state::expression::MemberSelection::Unresolved,
            member: Default::default(),
            case_variant,
        })
    };
    let foreign_cases = [
        // A payload member is the payload field its symbol names; the
        // case it spells is never read, so one with no symbol is a
        // foreign identity like any other unresolved member or literal.
        (
            member(Some(Default::default())),
            "member without a field symbol",
        ),
        (member(None), "member without a field symbol"),
        (
            ExpressionNode::StructLiteral(TableStructLiteral {
                case_name: Some(Default::default()),
                ..Default::default()
            }),
            "case literal without a case symbol",
        ),
        (
            ExpressionNode::StructLiteral(TableStructLiteral::default()),
            "record literal without a type symbol",
        ),
        (
            ExpressionNode::SavedSubject(Default::default()),
            "saved subject",
        ),
    ];
    for (node, expected) in foreign_cases {
        let mut typed = typed.clone();
        let handle = typed.expression_table.insert(node);
        let mut program = Program::new(&typed, false);
        let id = program.reserve_row(caller).unwrap();
        let refusal = program.expression(id, &[], handle, None).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert_eq!(refusal.detail, expected);
    }

    // A match with no subject is a ladder of conditions; with no arms
    // at all, nothing covers the case where no condition holds.
    let mut typed = typed;
    let handle = typed
        .expression_table
        .insert(ExpressionNode::Match(TableMatchExpression::default()));
    let refusal = Program::new(&typed, false)
        .expression(machine(), &[], handle, None)
        .unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert!(
        refusal.detail.contains("this match has no `_` arm"),
        "{refusal:?}"
    );
}

/// A case arm needs a case head even when it has a guard, and a scalar
/// match needs enough arms to cover its subject.
#[test]
fn each_dispatch_form_outside_the_slice_is_refused_by_name_or_rejected() {
    use crate::source_state::expression::{TableDestructurePattern, TableMatchExpression};
    use semantic_vocabulary::StructuralTypeId;
    let (mut typed, [caller, _]) = unit_machines();
    let truth = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let capture = typed.expression_table.insert_match_subject(truth);
    let subjects = typed.expression_table.insert_match_captures([capture]);
    let scalar_match = typed
        .expression_table
        .insert(ExpressionNode::Match(TableMatchExpression {
            subjects,
            ..Default::default()
        }));
    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    // A scalar match is read; one whose arms do not cover its subject
    // is the program's error, not a form the reader cannot judge.
    let uncovered = program.expression(id, &[], scalar_match, None).unwrap_err();
    assert!(matches!(
        uncovered.reason,
        terminal_check_tables::RefusalReason::Violation
    ));
    assert!(uncovered.detail.contains("does not cover every value"));
    let record = authority::Opened::constructing(StructuralTypeId::new(1).unwrap());
    let pattern = |guard, head| TableDestructurePattern {
        guard,
        head,
        ..Default::default()
    };
    let mut detail = |pattern: TableDestructurePattern| {
        let refusal = program
            .case_pattern(
                id,
                record,
                &pattern,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            )
            .unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        refusal.detail
    };
    assert_eq!(
        detail(pattern(truth, ExpressionHandle::invalid())),
        "pattern head that is not a case"
    );
    assert_eq!(
        detail(pattern(ExpressionHandle::invalid(), truth)),
        "pattern head that is not a case"
    );
}

/// A store names a field by its symbol and a declaration without an
/// initializer names its type; what the typed trees hold only as a
/// spelling, a value of another type, and a destructuring binding are
/// each refused by name, as is a named constant.
#[test]
fn each_place_statement_outside_the_slice_is_refused_by_name() {
    use crate::source_state::expression::TableMemberExpression;
    use crate::source_state::name::Identifier;
    use crate::source_state::statement::{TableAssignment, TableLocalData};
    use semantic_vocabulary::StructuralTypeId;
    let mut builder = SymbolTableBuilder::new();
    let caller = builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("caller"));
    let children = builder.insert_children(
        caller,
        [
            (SymbolKind::Local, SymbolNameRef::Static("p")),
            (SymbolKind::Const, SymbolNameRef::Static("LIMIT")),
        ],
    );
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let local = children.handles().next().unwrap();
    let constant = children.handles().nth(1).unwrap();
    let name = |typed: &mut TypedTrees, symbol, spelled| {
        let mut members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut members, Identifier::generated(spelled));
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                symbol,
                ..TableNamePath::default()
            }))
    };
    let whole = name(&mut typed, local, "p");
    let whole_span =
        source_text::SourceSpan::new(source_text::SourceId(0), source_text::Span::new(14, 15));
    typed.expression_table.set_source_span(whole, whole_span);
    let named_constant = name(&mut typed, constant, "LIMIT");
    let projected = typed
        .expression_table
        .insert(ExpressionNode::Member(TableMemberExpression {
            receiver: whole,
            selection: crate::source_state::expression::MemberSelection::Unresolved,
            member: Default::default(),
            case_variant: None,
        }));
    let value = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let slots = [Slot {
        symbol: local,
        value_type: ValueType::record(StructuralTypeId::new(1).unwrap()),
        assignable: true,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    }];
    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    program.push_record_row(plain_record(), Default::default());
    let projected_refusal = program
        .assignment(
            id,
            &slots,
            &TableAssignment {
                target: projected,
                value,
            },
        )
        .unwrap_err();
    assert_eq!(
        projected_refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(projected_refusal.detail, "member without a field symbol");
    let mut assigned = |target| {
        program
            .assignment(id, &slots, &TableAssignment { target, value })
            .unwrap_err()
    };
    assert_eq!(assigned(whole).detail, "typing assigned value type");
    let non_place = assigned(value);
    assert_eq!(
        non_place.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(non_place.detail, "assignment to a projected place");
    // A binding that is not `mutable` is neither replaced nor stored into.
    let frozen = [Slot {
        symbol: local,
        value_type: ValueType::record(StructuralTypeId::new(1).unwrap()),
        assignable: false,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    }];
    let refused = program
        .assignment(
            id,
            &frozen,
            &TableAssignment {
                target: whole,
                value,
            },
        )
        .unwrap_err();
    assert_eq!(
        refused.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(refused.source_span, Some(whole_span));
    assert_eq!(
        refused.detail,
        "writing to an immutable owned binding requires `mutable`"
    );
    let mut declared = |role, initial_value| {
        program
            .local(
                id,
                &slots,
                &TableLocalData {
                    role,
                    symbol: constant,
                    name: Identifier::generated("q"),
                    type_reference: TypeReferenceHandle::invalid(),
                    initial_value,
                    is_mutable: false,
                    type_is_inferred: false,
                    is_operand_capture: false,
                    relevance: language_core::BindingRelevance::Relevant,
                    reflected_query_origin: None,
                    ..Default::default()
                },
            )
            .map(drop)
            .unwrap_err()
    };
    let untyped = declared(
        language_core::LocalBindingRole::Value,
        ExpressionHandle::invalid(),
    );
    assert_eq!(
        untyped.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        untyped.detail,
        "uninitialized local without a declared type"
    );
    let record_pattern = declared(language_core::LocalBindingRole::RecordPattern, whole);
    assert_eq!(
        record_pattern.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(record_pattern.detail, "record pattern binding");
    let arm_pattern = declared(language_core::LocalBindingRole::ArmPattern, whole);
    assert_eq!(
        arm_pattern.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(arm_pattern.detail, "arm pattern binding");
    assert_eq!(
        program
            .expression(id, &slots, named_constant, None)
            .unwrap_err()
            .detail,
        "expression const"
    );
    // A contract clause can neither name a record formal whole nor
    // project it: clauses over places belong to a later slice.
    let values = crate::body::formal_values(
        slots
            .iter()
            .map(|slot| (slot.value_type, slot.erased, slot.borrowed.is_some())),
        None,
    );
    let scope = ClauseScope {
        logical: None,
        subject: None,
        formal_fields: false,
        slots: &slots,
        values: &values,
        bound: &[],
        owner: SymbolHandle::invalid(),
        result: ResultTerm::Absent("result in an entry clause"),
    };
    let mut term = |handle| {
        program
            .clause_term(id, &scope, handle, ClauseUse::Scalar(None))
            .and_then(|term| term.scalar(id))
            .unwrap_err()
            .detail
    };
    assert_eq!(
        term(projected),
        "contract clause that projects a formal or result"
    );
    assert_eq!(
        term(whole),
        "contract record formal named whole in a clause"
    );
}

/// `let { a, b as _ } = p;`: the marker is served when its roster names
/// every field of the subject's record by symbol, bound or waived alike.
/// A roster that omits a field, a row without a field symbol, and a roster
/// resolved against no record or another one are each refused, whatever
/// the rows are spelled.
#[test]
fn a_record_pattern_is_covered_by_field_symbols_never_by_spellings() {
    use crate::source_state::expression::{MatchFieldAction, TableMatchField};
    use crate::source_state::name::Identifier;
    use crate::source_state::statement::TableLocalData;
    use semantic_vocabulary::StructuralTypeId;
    let mut builder = SymbolTableBuilder::new();
    let caller = builder.insert_root(SymbolKind::Machine, SymbolNameRef::Static("caller"));
    let children = builder.insert_children(
        caller,
        [
            (SymbolKind::Local, SymbolNameRef::Static("p")),
            (SymbolKind::Data, SymbolNameRef::Static("Point")),
            (SymbolKind::Data, SymbolNameRef::Static("Other")),
        ],
    );
    let local = children.handles().next().unwrap();
    let point = children.handles().nth(1).unwrap();
    let other = children.handles().nth(2).unwrap();
    let fields = builder.insert_children(
        point,
        [
            (SymbolKind::Field, SymbolNameRef::Static("a")),
            (SymbolKind::Field, SymbolNameRef::Static("b")),
        ],
    );
    let (a, b) = (fields.handle_at(0), fields.handle_at(1));
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let mut members = arena::HandleSpan::empty();
    typed
        .expression_table
        .push_name_path_member(&mut members, Identifier::generated("p"));
    let subject = typed
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members,
            symbol: local,
            ..TableNamePath::default()
        }));
    let literal = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let row = |field_symbol, member: &str, bound: bool| TableMatchField {
        component: language_core::PatternComponent::Fields,
        member: Identifier::generated(member),
        field_symbol,
        action: if bound {
            MatchFieldAction::Bind(Identifier::generated(member))
        } else {
            MatchFieldAction::Waive
        },
    };
    let mut roster = |rows: Vec<TableMatchField>| typed.expression_table.insert_match_fields(rows);
    let full = roster(vec![row(b, "b", false), row(a, "a", true)]);
    let partial = roster(vec![row(a, "a", true)]);
    let duplicate = roster(vec![
        row(a, "a", true),
        row(a, "a", false),
        row(b, "b", false),
    ]);
    let spelled = roster(vec![
        row(a, "a", true),
        row(SymbolHandle::invalid(), "b", true),
    ]);
    let foreign = roster(vec![
        row(a, "a", true),
        row(b, "b", true),
        row(other, "c", false),
    ]);
    let slots = [Slot {
        symbol: local,
        value_type: ValueType::record(StructuralTypeId::new(1).unwrap()),
        assignable: false,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    }];
    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    program.push_record_row(
        plain_record(),
        places::RecordSource {
            declaration: point,
            fields: vec![a, b],
            ..Default::default()
        },
    );
    let mut read = |pattern_subject, pattern_fields, initial_value| {
        program.record_pattern(
            id,
            &slots,
            &TableLocalData {
                role: language_core::LocalBindingRole::RecordPattern,
                initial_value,
                pattern_fields,
                pattern_subject,
                ..Default::default()
            },
        )
    };
    let crate::body::Statement::Decompose {
        subject: decomposed,
    } = read(point, full, subject)
        .unwrap()
        .expect("the owned affine record must be decomposed")
    else {
        panic!("a complete record pattern decomposes its actual subject");
    };
    assert!(matches!(
        decomposed.kind,
        crate::body::ExpressionKind::Slot(0)
    ));
    assert_eq!(decomposed.result, Some(slots[0].value_type));
    let mut refusal = |pattern_subject, pattern_fields, initial_value| {
        read(pattern_subject, pattern_fields, initial_value).unwrap_err()
    };
    let omitted = refusal(point, partial, subject);
    assert_eq!(
        omitted.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(omitted.detail, "record pattern that omits a field");
    let repeated = refusal(point, duplicate, subject);
    assert_eq!(
        repeated.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(repeated.detail, "record pattern repeats a field");
    let missing_symbol = refusal(point, spelled, subject);
    assert_eq!(
        missing_symbol.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        missing_symbol.detail,
        "record pattern field without a symbol"
    );
    let foreign_symbol = refusal(point, foreign, subject);
    assert_eq!(
        foreign_symbol.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        foreign_symbol.detail,
        "record pattern field without a symbol"
    );
    let unresolved = refusal(SymbolHandle::invalid(), full, subject);
    assert_eq!(
        unresolved.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        unresolved.detail,
        "record pattern without a resolved subject"
    );
    let wrong_record = refusal(other, full, subject);
    assert_eq!(
        wrong_record.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        wrong_record.detail,
        "record pattern resolved against another record"
    );
    let not_a_place = refusal(point, full, literal);
    assert_eq!(
        not_a_place.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        not_a_place.detail,
        "record pattern over a value that is not a place"
    );
}

// A captured scalar remains a value; a captured reference keeps the
// original storage and access instead of snapshotting the referent.
#[test]
fn operand_captures_keep_their_complete_binding_type() {
    use crate::source_state::statement::TableLocalData;
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Local, SymbolNameRef::Static("capture")),
            (SymbolKind::Parameter, SymbolNameRef::Static("input")),
            (SymbolKind::Machine, SymbolNameRef::Static("caller")),
        ]),
    );
    let u32_symbol = children.handle_at(7);
    let mut bindings = children.handles().skip(symbols::BUILTIN_TYPE_COUNT);
    let local_symbol = bindings.next().unwrap();
    let input_symbol = bindings.next().unwrap();
    let caller = bindings.next().unwrap();
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let carrier = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: Default::default(),
    });
    let reference = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: carrier,
            access: ReferenceAccess::Shared,
            lifetime: None,
        });
    let other_carrier = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: children.handle_at(6),
        name: Default::default(),
    });
    let other_reference = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: other_carrier,
            access: ReferenceAccess::Shared,
            lifetime: None,
        });
    let exclusive = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: carrier,
            access: ReferenceAccess::Mutable,
            lifetime: None,
        });
    let initial = typed
        .expression_table
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let mut members = arena::HandleSpan::empty();
    typed.expression_table.push_name_path_member(
        &mut members,
        crate::source_state::name::Identifier::generated("input"),
    );
    let borrowed_name = typed
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members,
            symbol: input_symbol,
            ..Default::default()
        }));
    let inferred = typed.type_reference_table.insert(TypeReferenceNode::Unit);
    let computed = typed.expression_table.insert(ExpressionNode::Binary(
        crate::source_state::expression::TableBinaryExpression {
            left: borrowed_name,
            operator: crate::source_state::expression::BinaryOperator::Subtract,
            right: initial,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            policy_operands: None,
            negation: false,
        },
    ));
    let borrowed = [Slot {
        symbol: input_symbol,
        value_type: ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        )),
        assignable: false,
        homed: true,
        erased: false,
        borrowed: Some(ReferenceAccess::Shared),
        borrowed_regions: crate::body::Regions::NONE,
    }];
    let local = TableLocalData {
        symbol: local_symbol,
        type_reference: carrier,
        initial_value: initial,
        is_operand_capture: true,
        relevance: language_core::BindingRelevance::Relevant,
        ..Default::default()
    };
    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    let (slot, statement) = program.local(id, &[], &local).unwrap();
    assert_eq!(
        slot.value_type,
        ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap()
        ))
    );
    assert!(!slot.assignable && !slot.homed && slot.borrowed.is_none());
    assert!(matches!(statement, crate::Statement::Bind { slot: 0, .. }));
    let (computed_slot, statement) = program
        .local(
            id,
            &[Slot {
                borrowed: None,
                ..borrowed[0]
            }],
            &TableLocalData {
                type_reference: inferred,
                type_is_inferred: true,
                initial_value: computed,
                ..local.clone()
            },
        )
        .unwrap();
    assert_eq!(computed_slot.value_type, slot.value_type);
    assert!(matches!(
        statement,
        crate::Statement::Bind {
            slot: 1,
            value: crate::Expression {
                kind: crate::ExpressionKind::Strict { .. },
                ..
            }
        }
    ));
    let (captured, statement) = program
        .local(
            id,
            &borrowed,
            &TableLocalData {
                type_reference: reference,
                initial_value: borrowed_name,
                ..local.clone()
            },
        )
        .unwrap();
    assert_eq!(captured.borrowed, Some(ReferenceAccess::Shared));
    assert!(captured.homed);
    assert!(matches!(
        statement,
        crate::Statement::CaptureReference {
            slot: 1,
            original: 0
        }
    ));
    let mut refusal = |local: &TableLocalData| {
        let refusal = program.local(id, &borrowed, local).map(drop).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        refusal.detail
    };
    for (type_reference, type_is_inferred) in [
        (exclusive, false),
        (exclusive, true),
        (other_reference, true),
    ] {
        assert_eq!(
            refusal(&TableLocalData {
                type_reference,
                type_is_inferred,
                initial_value: borrowed_name,
                ..local.clone()
            }),
            "reference capture without matching storage and access"
        );
    }
    assert_eq!(
        refusal(&TableLocalData {
            is_mutable: true,
            ..local.clone()
        }),
        "operand capture without its immutable value binding"
    );
    assert_eq!(
        refusal(&TableLocalData {
            type_reference: TypeReferenceHandle::invalid(),
            ..local.clone()
        }),
        "operand capture without its retained initializer and type"
    );
    assert_eq!(
        refusal(&TableLocalData {
            initial_value: ExpressionHandle::invalid(),
            ..local
        }),
        "operand capture without its retained initializer and type"
    );
}

/// A type is `u32` by its builtin slot. A declaration spelled `u32` is a
/// different symbol and is refused as nominal; a `Named` type with no
/// symbol is refused as a spelling.
#[test]
fn scalar_types_come_from_builtin_slots_not_spellings() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols()
            .into_iter()
            .chain([(SymbolKind::Data, SymbolNameRef::Static("u32"))]),
    );
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let u32_slot = children.handles().nth(7).unwrap();
    let impostor = children.handles().nth(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let named = |typed: &mut TypedTrees, symbol| {
        typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol,
            name: crate::source_state::name::Identifier::generated("u32"),
        })
    };
    let builtin = named(&mut typed, u32_slot);
    let nominal = named(&mut typed, impostor);
    let unresolved = named(&mut typed, SymbolHandle::invalid());
    let atomic_symbol = typed
        .symbols
        .builtin_atom_symbol(symbols::BuiltinTypeAtom::AtomicU32)
        .unwrap();
    let atomic = named(&mut typed, atomic_symbol);
    let f32_symbol = typed
        .symbols
        .builtin_atom_symbol(symbols::BuiltinTypeAtom::F32)
        .unwrap();
    let f64_symbol = typed
        .symbols
        .builtin_atom_symbol(symbols::BuiltinTypeAtom::F64)
        .unwrap();
    let f32_type = named(&mut typed, f32_symbol);
    let f64_type = named(&mut typed, f64_symbol);
    let reference = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: builtin,
            access: ReferenceAccess::Shared,
            lifetime: None,
        });
    assert_eq!(
        typed.primitive_type_reference(builtin),
        Some(symbols::PrimitiveType::Integer(
            numerics::integer_carrier::FixedInteger::unsigned(32)
        ))
    );
    assert_eq!(typed.primitive_type_reference(nominal), None);
    assert_eq!(typed.primitive_type_reference(unresolved), None);
    assert_eq!(typed.primitive_type_reference(atomic), None);
    assert_eq!(
        typed.primitive_type_reference(f32_type),
        Some(symbols::PrimitiveType::F32)
    );
    assert_eq!(
        typed.primitive_type_reference(f64_type),
        Some(symbols::PrimitiveType::F64)
    );
    assert_eq!(typed.type_reference_symbol(builtin), u32_slot);
    assert_eq!(typed.type_reference_symbol(nominal), impostor);
    let program = Program::new(&typed, false);
    assert_eq!(
        program.scalar_type(machine(), f32_type),
        Ok(ScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary32
        ))
    );
    assert_eq!(
        program.scalar_type(machine(), f64_type),
        Ok(ScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary64
        ))
    );
    assert_eq!(
        program.scalar_type(machine(), builtin),
        Ok(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap()
        ))
    );
    let refusal_of = |handle| program.scalar_type(machine(), handle).unwrap_err();
    let nominal_refusal = refusal_of(nominal);
    assert_eq!(
        nominal_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        nominal_refusal.detail,
        "expected a scalar type, not a nominal type"
    );
    let unresolved_refusal = refusal_of(unresolved);
    assert_eq!(
        unresolved_refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        unresolved_refusal.detail,
        "scalar type reference without a symbol"
    );
    let atomic_refusal = refusal_of(atomic);
    assert_eq!(
        atomic_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        atomic_refusal.detail,
        "atomic storage is not a scalar value type"
    );
    let reference_refusal = refusal_of(reference);
    assert_eq!(
        reference_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        reference_refusal.detail,
        "expected a scalar type, not a reference type"
    );
    assert_eq!(
        super::types::atom_type(symbols::BuiltinTypeAtom::SyscallResult, machine())
            .unwrap_err()
            .reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        super::types::atom_type(symbols::BuiltinTypeAtom::UInt, machine())
            .unwrap_err()
            .reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        super::types::atom_type(symbols::BuiltinTypeAtom::Slice, machine())
            .unwrap_err()
            .reason,
        terminal_check_tables::RefusalReason::Violation
    );
    let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
    let mut program = Program::new(&typed, false);
    assert_eq!(
        program.scalar_type(machine(), unit_ref).unwrap_err().reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        program
            .declared_value_shape(machine(), unit_ref, &[])
            .unwrap_err()
            .reason,
        terminal_check_tables::RefusalReason::Violation
    );
    let wrapping_lit = numeric_literals::IntegerLiteral::from_value(1).with_landing(
        numeric_literals::IntegerLanding {
            landed_type: numeric_literals::LandedIntegerType::U8,
            domain: numerics::arithmetic::ArithmeticDomain::Wrapping,
        },
    );
    assert_eq!(
        Program::require_exact_integer_literal(machine(), &wrapping_lit)
            .unwrap_err()
            .reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        program.result_type(machine(), TypeReferenceHandle::invalid()),
        Ok(None)
    );
}

/// `requires embed(rest) + embed(count) * 10 <= 99` over two `u8`
/// formals compares mathematical integers: each `embed` keeps its
/// formal's carrier, the literals are unbounded integers, and no
/// operation is a carrier operation that could overflow. `>=` is the
/// same order from the other side and `==` holds its operands in the
/// vocabulary's order.
///
/// The same sum without `embed` keeps both exact `u8` operations for
/// Stage 06 to prove representable before the clause can supply facts.
/// The separate refusal controls cover mathematical division, a formal
/// used without embedding in a mathematical term, a machine named
/// `embed`, and a guard that cannot restate the mathematical comparison.
#[test]
fn a_comparison_of_embedded_integers_is_a_mathematical_proposition() {
    use crate::source_state::expression::TableCallExpression;
    use crate::source_state::name::Identifier;
    use crate::source_symbols::builtin_function_symbols;
    use semantic_vocabulary::{IntegerMathLiteral, IntegerMathTerm, Proposition};
    use symbols::BuiltinFunction;
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols()
            .into_iter()
            .chain(builtin_function_symbols())
            .chain([
                (SymbolKind::Parameter, SymbolNameRef::Static("rest")),
                (SymbolKind::Parameter, SymbolNameRef::Static("count")),
                (SymbolKind::Machine, SymbolNameRef::Static("embed")),
            ]),
    );
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let builtin = typed
        .symbols
        .builtin_function_symbol(BuiltinFunction::IntegerEmbed)
        .unwrap();
    let declared = symbols::BUILTIN_TYPE_COUNT + BuiltinFunction::COUNT;
    let rest = children.handles().nth(declared).unwrap();
    let count = children.handles().nth(declared + 1).unwrap();
    let impostor = children.handles().nth(declared + 2).unwrap();
    let name = |typed: &mut TypedTrees, symbol, spelled| {
        let mut members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut members, Identifier::generated(spelled));
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                symbol,
                ..TableNamePath::default()
            }))
    };
    let call = |typed: &mut TypedTrees, target_symbol, argument| {
        let arguments = typed.expression_table.insert_expression_handles([argument]);
        typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                authored_operator: None,
                operational_acknowledgement: Default::default(),
                runtime_call: None,
                authored_call_selection: None,
                authored_call_binding: None,
                build_selection: arena::Handle::invalid(),
                authored_machine_application: arena::Handle::invalid(),
                exact_coercion_target: TypeReferenceHandle::invalid(),
                requirement_application: TypeReferenceHandle::invalid(),
                receiver: ExpressionHandle::invalid(),
                target_symbol,
                static_machine_parameter: SymbolHandle::invalid(),
                callback_result_relation: SymbolHandle::invalid(),
                target: Identifier::generated("embed"),
                static_requirement_dispatch: None,
                machine_arguments: Box::new([]),
                quotient_operation: None,
                private_layout_operation: None,
                installed_interrupt_operation: None,
                layout_query: None,
                native_code_layout: None,
                arguments,
                evidence_arguments: Box::new([]),
            })))
    };
    let literal = |typed: &mut TypedTrees, value| {
        typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(value)))
    };
    let binary = |typed: &mut TypedTrees, left, operator, right| {
        typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left,
                operator,
                right,
            }))
    };
    let (rest_name, count_name) = (
        name(&mut typed, rest, "rest"),
        name(&mut typed, count, "count"),
    );
    let embedded_rest = call(&mut typed, builtin, rest_name);
    let embedded_count = call(&mut typed, builtin, count_name);
    let (ten, limit) = (literal(&mut typed, 10), literal(&mut typed, 99));
    let tens = binary(&mut typed, embedded_count, BinaryOperator::Multiply, ten);
    let packed = binary(&mut typed, embedded_rest, BinaryOperator::Add, tens);
    let within = binary(&mut typed, packed, BinaryOperator::LessOrEqual, limit);
    let at_least = binary(&mut typed, limit, BinaryOperator::GreaterOrEqual, packed);
    let exactly = binary(&mut typed, packed, BinaryOperator::Equal, limit);
    let carrier_tens = binary(&mut typed, count_name, BinaryOperator::Multiply, ten);
    let carrier_sum = binary(&mut typed, rest_name, BinaryOperator::Add, carrier_tens);
    let carrier = binary(&mut typed, carrier_sum, BinaryOperator::LessOrEqual, limit);
    let halves = binary(&mut typed, embedded_rest, BinaryOperator::Divide, ten);
    let divided = binary(&mut typed, halves, BinaryOperator::LessOrEqual, limit);
    let mixed_sum = binary(&mut typed, embedded_rest, BinaryOperator::Add, count_name);
    let mixed = binary(&mut typed, mixed_sum, BinaryOperator::LessOrEqual, limit);
    let spelled = call(&mut typed, impostor, rest_name);
    let spelled_embed = binary(&mut typed, spelled, BinaryOperator::LessOrEqual, limit);
    let carrier_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let u8_type = ScalarType::Integer(carrier_type);
    let slot = |symbol| Slot {
        symbol,
        value_type: ValueType::Scalar(u8_type, crate::body::Qualification::NONE),
        assignable: false,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    };
    let slots = [slot(rest), slot(count)];
    let values = [ValueId::new(1), ValueId::new(2)];
    let scope = || ClauseScope {
        logical: None,
        subject: None,
        formal_fields: true,
        slots: &slots,
        values: &values,
        bound: &[],
        owner: SymbolHandle::invalid(),
        result: ResultTerm::Absent("result in an entry clause"),
    };
    let mut program = Program::new(&typed, false);
    let served = scope();
    let embedded = |value: u64| IntegerMathTerm::MathValue {
        source_type: carrier_type,
        value: ValueId::new(value).unwrap(),
    };
    let integer = |value: u128| {
        IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::new(false, value).unwrap())
    };
    let sum = IntegerMathTerm::Add(
        Box::new(embedded(1)),
        Box::new(IntegerMathTerm::Multiply(
            Box::new(embedded(2)),
            Box::new(integer(10)),
        )),
    );
    let bounded = Proposition::IntegerMathLessOrEqual(sum.clone(), integer(99));
    assert_eq!(
        program.clause(machine(), &served, within),
        Ok(bounded.clone())
    );
    assert_eq!(program.clause(machine(), &served, at_least), Ok(bounded));
    let equal = program.clause(machine(), &served, exactly).unwrap();
    let Proposition::IntegerMathEqual(left, right) = &equal else {
        panic!("an equality of mathematical integers: {equal:?}");
    };
    assert!(left <= right, "operands in the vocabulary's order");
    assert!([left, right].contains(&&sum) && [left, right].contains(&&integer(99)));
    terminal_codec::canonical_proposition_order_key(&equal).expect("an encodable clause");
    // The authored clause, each formal left open for a call's argument.
    assert_eq!(
        program
            .clause_text(&slots, within)
            .render(&|position| ["a", "b"][position].to_owned()),
        "embed(a) + embed(b) * 10 <= 99"
    );
    let formal = |position| ScalarTerm::Value {
        id: ValueId::new(position).unwrap(),
        scalar_type: u8_type,
    };
    let carrier_literal = |value| ScalarTerm::Integer {
        scalar_type: carrier_type,
        value: IntegerValue::Unsigned(value),
    };
    let carrier_tens = ScalarTerm::ExactIntegerMultiply {
        scalar_type: carrier_type,
        left: Box::new(formal(2)),
        right: Box::new(carrier_literal(10)),
    };
    let carrier_sum = ScalarTerm::ExactIntegerAdd {
        scalar_type: carrier_type,
        left: Box::new(formal(1)),
        right: Box::new(carrier_tens),
    };
    assert_eq!(
        program.clause(machine(), &served, carrier),
        Ok(Proposition::LessOrEqual(carrier_sum, carrier_literal(99)))
    );
    let zero_over_ten = IntegerMathTerm::Quotient(Box::new(integer(0)), Box::new(integer(10)));
    assert_eq!(
        program.clause(machine(), &served, divided),
        Ok(Proposition::Implication {
            premise: Box::new(Proposition::IntegerMathEqual(
                zero_over_ten.clone(),
                zero_over_ten,
            )),
            conclusion: Box::new(Proposition::IntegerMathLessOrEqual(
                embedded(1),
                integer(990),
            )),
        })
    );
    let mixed_refusal = program.clause(machine(), &served, mixed).unwrap_err();
    assert_eq!(
        mixed_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(
        mixed_refusal.detail,
        "runtime value in a mathematical term without embed"
    );
    let spelled_refusal = program
        .clause(machine(), &served, spelled_embed)
        .unwrap_err();
    assert_eq!(
        spelled_refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(
        spelled_refusal.detail,
        "call target is not a machine declaration"
    );
}

#[test]
fn integer_literal_landing_rejects_missing_mismatched_and_out_of_range_destinations() {
    use numeric_literals::{IntegerLanding, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::values::RigidType;

    let (mut typed, [caller, _]) = unit_machines();
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let u8_scalar = ScalarType::Integer(u8_type);
    let u8_value = crate::body::ValueType::plain(u8_scalar);

    let anon_small = typed
        .expression_table
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(3)));
    let anon_large = typed
        .expression_table
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(300)));
    let suffixed_u64 = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_value(3).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U64,
            domain: ArithmeticDomain::Exact,
        }),
    ));
    let suffixed_u8 = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_value(3).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U8,
            domain: ArithmeticDomain::Exact,
        }),
    ));

    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();

    // Positive twins: an anonymous literal lands in an expected integer carrier,
    // and a suffixed literal matching that carrier succeeds.
    let landed_anon = program
        .expression(id, &[], anon_small, Some(u8_value))
        .unwrap();
    assert_eq!(landed_anon.result, Some(u8_value));
    assert_eq!(
        landed_anon.kind,
        ExpressionKind::Integer(IntegerValue::Unsigned(3))
    );
    let landed_suffixed = program
        .expression(id, &[], suffixed_u8, Some(u8_value))
        .unwrap();
    assert_eq!(landed_suffixed.result, Some(u8_value));

    let clause_scope = ClauseScope {
        logical: None,
        subject: None,
        formal_fields: false,
        slots: &[],
        values: &[],
        bound: &[],
        owner: caller,
        result: ResultTerm::Absent("result in an entry clause"),
    };
    let (clause_term, clause_type) = program
        .clause_term(
            id,
            &clause_scope,
            anon_small,
            ClauseUse::Scalar(Some(u8_scalar)),
        )
        .unwrap()
        .scalar(id)
        .unwrap();
    assert_eq!(clause_type, u8_value);
    assert_eq!(
        clause_term,
        ScalarTerm::Integer {
            scalar_type: u8_type,
            value: IntegerValue::Unsigned(3),
        }
    );

    // Negative twins: missing expected type, rigid/non-integer destinations,
    // mismatched suffix, and out-of-range values are program rejections
    // (`Violation`), never `Unsupported`.
    let expect_rejected = |refusal: crate::Refusal, expected_fragment: &str| {
        assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
        assert!(
            refusal.detail.contains(expected_fragment),
            "expected `{expected_fragment}` in `{}`",
            refusal.detail
        );
    };

    expect_rejected(
        program.expression(id, &[], anon_small, None).unwrap_err(),
        "this anonymous integer literal has no expected integer type",
    );
    expect_rejected(
        program
            .expression(
                id,
                &[],
                anon_small,
                Some(crate::body::ValueType::Rigid(RigidType(1))),
            )
            .unwrap_err(),
        "this anonymous integer literal has no expected integer type",
    );
    expect_rejected(
        program
            .expression(
                id,
                &[],
                anon_small,
                Some(crate::body::ValueType::plain(ScalarType::Boolean)),
            )
            .unwrap_err(),
        "this integer literal cannot land in `bool`",
    );
    expect_rejected(
        program
            .expression(id, &[], suffixed_u64, Some(u8_value))
            .unwrap_err(),
        "this literal has scalar carrier `u64` but its context requires `u8`",
    );
    expect_rejected(
        program
            .expression(id, &[], anon_large, Some(u8_value))
            .unwrap_err(),
        "this integer literal has value 300, which does not fit in `u8`",
    );
    expect_rejected(
        program
            .clause_term(id, &clause_scope, anon_small, ClauseUse::Scalar(None))
            .err()
            .expect("missing expected type in clause must reject"),
        "this anonymous integer literal has no expected integer type",
    );
    expect_rejected(
        program
            .clause_term(
                id,
                &clause_scope,
                anon_large,
                ClauseUse::Scalar(Some(u8_scalar)),
            )
            .err()
            .expect("out-of-range literal in clause must reject"),
        "this integer literal has value 300, which does not fit in `u8`",
    );
}

#[test]
fn cast_and_domain_removal_violations_reject_instead_of_refusing_unsupported() {
    use crate::source_state::data::DataDefinition;
    use crate::source_state::domain::{
        AccessPlanJudgment, CleanupSelection, DomainAccessPolicy, DomainDefinition,
    };
    use crate::source_state::expression::{StaticMachineArgument, TableCastExpression};
    use crate::source_state::static_applications::StaticMachineApplicationHandle;
    use crate::source_state::types::{
        DomainConstraint, DomainConstraintSubject, TypeConstraintNode,
    };
    use language_core::cast_form::{CastEntry, CastEntryKind};
    use language_core::{CastForm, DomainPredicatePresence};
    use numeric_literals::{IntegerLanding, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;
    use terminal_check_tables::RefusalReason;

    let mut sources = crate::source_inputs::SourceMap::default();
    let src_id = sources
        .add_checked_instance(
            "casts.omg".into(),
            "served",
            "casts".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let mut builder = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (
                SymbolKind::Machine,
                SymbolNameRef::Source(source_text::SourceSpan::new(
                    src_id,
                    source_text::Span::new(0, 6),
                )),
            ),
            (SymbolKind::Data, SymbolNameRef::Static("Pair")),
            (SymbolKind::Domain, SymbolNameRef::Static("Plain")),
            (SymbolKind::Domain, SymbolNameRef::Static("Guarded")),
            (SymbolKind::Domain, SymbolNameRef::Static("Cleaned")),
            (SymbolKind::Data, SymbolNameRef::Static("QuotientCarrier")),
            (SymbolKind::Data, SymbolNameRef::Static("Quotient")),
            (SymbolKind::Parameter, SymbolNameRef::Static("pair_arg")),
            (SymbolKind::Parameter, SymbolNameRef::Static("u_arg")),
            (SymbolKind::BuiltinType, SymbolNameRef::Static("u")),
            (SymbolKind::Parameter, SymbolNameRef::Static("carrier_arg")),
            (SymbolKind::Machine, SymbolNameRef::Static("unit_fn")),
        ]),
    );
    let declared = u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let caller = children.handle_at(declared);
    let pair = children.handle_at(declared + 1);
    let plain_domain = children.handle_at(declared + 2);
    let guarded_domain = children.handle_at(declared + 3);
    let cleaned_domain = children.handle_at(declared + 4);
    let quotient_carrier = children.handle_at(declared + 5);
    let quotient = children.handle_at(declared + 6);
    let pair_arg = children.handle_at(declared + 7);
    let u_arg = children.handle_at(declared + 8);
    let u_sym = children.handle_at(declared + 9);
    let carrier_arg = children.handle_at(declared + 10);
    let unit_fn = children.handle_at(declared + 11);
    let _unit_state = builder
        .insert_children(unit_fn, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let caller_state = builder
        .insert_children(caller, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);

    let symbols = builder.finish();
    let builtin =
        |atom: symbols::BuiltinTypeAtom| children.handle_at(u32::try_from(atom.ordinal()).unwrap());
    let u8_sym = builtin(symbols::BuiltinTypeAtom::U8);
    let u64_sym = builtin(symbols::BuiltinTypeAtom::U64);
    let bool_sym = builtin(symbols::BuiltinTypeAtom::Bool);
    let f64_sym = builtin(symbols::BuiltinTypeAtom::F64);

    let mut typed = TypedTrees {
        symbols,
        ..Default::default()
    };

    let named = |typed: &mut TypedTrees, symbol, name: &str| {
        typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol,
            name: name.into(),
        })
    };
    let u8_ref = named(&mut typed, u8_sym, "u8");
    let u64_ref = named(&mut typed, u64_sym, "u64");
    let bool_ref = named(&mut typed, bool_sym, "bool");
    let f64_ref = named(&mut typed, f64_sym, "f64");
    let u_ref = named(&mut typed, u_sym, "u");
    let pair_ref = named(&mut typed, pair, "Pair");
    let quotient_ref = named(&mut typed, quotient, "Quotient");

    typed.push_data_definition(DataDefinition {
        symbol: pair,
        name: "Pair".into(),
        ..Default::default()
    });
    typed.push_data_definition(DataDefinition {
        symbol: quotient_carrier,
        name: "QuotientCarrier".into(),
        ..Default::default()
    });
    typed.push_data_definition(DataDefinition {
        symbol: quotient,
        name: "Quotient".into(),
        ..Default::default()
    });

    let plain_id = typed.semantic_domains.intern("Plain");
    let guarded_id = typed.semantic_domains.intern("Guarded");
    let cleaned_id = typed.semantic_domains.intern("Cleaned");
    typed.push_domain_definition(DomainDefinition {
        symbol: plain_domain,
        name: "Plain".into(),
        semantic_id: plain_id,
        target_type: u8_ref,
        predicate_presence: DomainPredicatePresence::Absent,
        ..Default::default()
    });
    typed.push_domain_definition(DomainDefinition {
        symbol: guarded_domain,
        name: "Guarded".into(),
        semantic_id: guarded_id,
        target_type: u8_ref,
        predicate_presence: DomainPredicatePresence::Absent,
        access_policy: Some(DomainAccessPolicy {
            selection: StaticMachineArgument::default(),
            source_span: Default::default(),
            plan: AccessPlanJudgment::Unevaluated,
        }),
        ..Default::default()
    });
    typed.push_domain_definition(DomainDefinition {
        symbol: cleaned_domain,
        name: "Cleaned".into(),
        semantic_id: cleaned_id,
        target_type: u8_ref,
        predicate_presence: DomainPredicatePresence::Absent,
        cleanup_selection: Some(CleanupSelection {
            application: StaticMachineApplicationHandle::invalid(),
            authorization: None,
            subject: u8_ref,
        }),
        ..Default::default()
    });

    let plain_constraint =
        typed
            .type_reference_table
            .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                name: "Plain".into(),
                symbol: plain_domain,
                semantic_id: plain_id,
                subject: DomainConstraintSubject::Declared,
                ..Default::default()
            })]);
    let u8_in_plain_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Constrained {
            base_type: u8_ref,
            constraints: plain_constraint,
        });

    let u8_lit = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_value(5).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U8,
            domain: ArithmeticDomain::Exact,
        }),
    ));
    let bool_lit = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let make_name = |typed: &mut TypedTrees, symbol, label: &'static str| {
        let mut members = arena::HandleSpan::empty();
        typed.expression_table.push_name_path_member(
            &mut members,
            crate::source_state::name::Identifier::generated(label),
        );
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                head_symbol: symbol,
                symbol,
                ..Default::default()
            }))
    };
    let u_name = make_name(&mut typed, u_arg, "u_arg");
    let pair_name = make_name(&mut typed, pair_arg, "pair_arg");
    let carrier_name = make_name(&mut typed, carrier_arg, "carrier_arg");
    let caller_states = typed
        .machine_states
        .insert_many([crate::source_state::state::State {
            symbol: caller_state,
            ..Default::default()
        }]);
    typed.push_machine(crate::source_state::machine::Machine {
        symbol: caller,
        states: caller_states,
        body_is_present: true,
        body_status: crate::source_state::machine::MachineBodyStatus::Complete,
        ..Default::default()
    });
    let unit_call = typed.expression_table.insert(ExpressionNode::Call(Box::new(
        crate::source_state::expression::TableCallExpression {
            target_symbol: caller,
            target: "served".into(),
            ..Default::default()
        },
    )));

    let make_cast = |typed: &mut TypedTrees,
                     value: ExpressionHandle,
                     target_type: TypeReferenceHandle,
                     domain: ArithmeticDomain,
                     form: CastForm,
                     result_type: TypeReferenceHandle| {
        typed
            .expression_table
            .insert(ExpressionNode::Cast(TableCastExpression {
                value,
                target_type,
                operand_type: Default::default(),
                recast_storage_type: Default::default(),
                result_type,
                target_label: arena::HandleSpan::empty(),
                domain,
                semantic_domain: arena::HandleSpan::empty(),
                semantic_domain_arguments: arena::HandleSpan::empty(),
                semantic_domain_symbol: SymbolHandle::invalid(),
                semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
                form,
            }))
    };

    let valid_widen = make_cast(
        &mut typed,
        u8_lit,
        u64_ref,
        ArithmeticDomain::Exact,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let valid_policy = make_cast(
        &mut typed,
        u8_lit,
        u8_ref,
        ArithmeticDomain::Wrapping,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let policy_on_bool = make_cast(
        &mut typed,
        bool_lit,
        bool_ref,
        ArithmeticDomain::Wrapping,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let policy_on_unbounded = make_cast(
        &mut typed,
        u_name,
        u_ref,
        ArithmeticDomain::Wrapping,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let cast_to_record = make_cast(
        &mut typed,
        u8_lit,
        pair_ref,
        ArithmeticDomain::Exact,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let cast_of_record = make_cast(
        &mut typed,
        pair_name,
        u8_ref,
        ArithmeticDomain::Exact,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let cast_into_domain_type = make_cast(
        &mut typed,
        u8_lit,
        u8_in_plain_ref,
        ArithmeticDomain::Exact,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let cast_u8_to_bool = make_cast(
        &mut typed,
        u8_lit,
        bool_ref,
        ArithmeticDomain::Exact,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let cast_bool_to_f64 = make_cast(
        &mut typed,
        bool_lit,
        f64_ref,
        ArithmeticDomain::Exact,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let valid_quotient = make_cast(
        &mut typed,
        carrier_name,
        quotient_ref,
        ArithmeticDomain::Exact,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let bad_quotient = make_cast(
        &mut typed,
        pair_name,
        quotient_ref,
        ArithmeticDomain::Exact,
        CastForm::Value,
        TypeReferenceHandle::invalid(),
    );
    let domain_cast_unit =
        typed
            .expression_table
            .insert(ExpressionNode::Cast(TableCastExpression {
                value: unit_call,
                target_type: u8_ref,
                operand_type: Default::default(),
                recast_storage_type: Default::default(),
                result_type: u8_in_plain_ref,
                target_label: arena::HandleSpan::empty(),
                domain: ArithmeticDomain::Exact,
                semantic_domain: arena::HandleSpan::empty(),
                semantic_domain_arguments: arena::HandleSpan::empty(),
                semantic_domain_symbol: plain_domain,
                semantic_domain_id: plain_id,
                form: CastForm::Entry(CastEntry {
                    kind: CastEntryKind::Add,
                    first: true,
                    after_carrier: false,
                    slice_element: false,
                }),
            }));
    typed.expression_table.set_resolved_domain_cast(
        domain_cast_unit,
        crate::source_state::expression::ResolvedDomainCast {
            operand: unit_call,
            input_type: u8_ref,
            result_type: u8_in_plain_ref,
            slice_element: false,
            added_domains: vec![crate::source_state::expression::ResolvedDomainEntry {
                symbol: plain_domain,
                semantic_id: plain_id,
                arguments: arena::HandleSpan::empty(),
                entry: ExpressionHandle::invalid(),
            }],
            removed_domains: Vec::new(),
            entry_handles: Vec::new(),
            adds_trapping_policy: false,
        },
    );

    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    let u8_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u_type = ScalarType::Integer(IntegerType::unbounded(IntegerSign::Unsigned));
    let u8_value = crate::body::ValueType::plain(u8_type);
    let pair_record = program.record(id, pair).unwrap();
    let carrier_record = program.record(id, quotient_carrier).unwrap();
    let quotient_record = program.record(id, quotient).unwrap();
    let (
        crate::body::ValueType::Record(carrier_id, ..),
        crate::body::ValueType::Record(quotient_id, ..),
    ) = (carrier_record, quotient_record)
    else {
        unreachable!()
    };
    program
        .quotients
        .push(crate::read::quotients::QuotientRecord {
            record: quotient_id,
            declaration: quotient,
            identity: "Quotient".to_owned(),
            carrier: carrier_id,
            relation: SymbolHandle::invalid(),
            relation_name: "rel".to_owned(),
            formula: semantic_vocabulary::Proposition::Conjunction(Vec::new()),
            rows: Vec::new(),
        });
    let slots = [
        Slot {
            symbol: pair_arg,
            value_type: pair_record,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        },
        Slot {
            symbol: u_arg,
            value_type: crate::body::ValueType::plain(u_type),
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        },
        Slot {
            symbol: carrier_arg,
            value_type: carrier_record,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        },
    ];
    let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);

    // Positive twins: exact widening, fixed-width policy cast, and removing an unrestricted domain.
    assert_eq!(
        program
            .expression(id, &slots, valid_widen, None)
            .unwrap()
            .result,
        Some(crate::body::ValueType::plain(u64_type))
    );
    assert_eq!(
        program
            .expression(id, &slots, valid_policy, None)
            .unwrap()
            .result,
        Some(crate::body::ValueType::Scalar(
            u8_type,
            crate::body::Qualification::of_policy(crate::body::Policy::Wrapping)
        ))
    );
    program
        .domain_removal(
            id,
            crate::body::DomainInstance {
                declaration: plain_domain,
                identity: plain_id,
            },
            u8_value,
            no_span,
        )
        .unwrap();

    // Negative twins: every spec-forbidden cast or domain removal rejects with `Violation`.
    let expect_violation = |refusal: crate::Refusal, expected: &str| {
        assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
        assert!(
            refusal.detail.contains(expected),
            "expected `{expected}` in `{}`",
            refusal.detail
        );
    };

    expect_violation(
        program
            .expression(id, &slots, policy_on_bool, None)
            .unwrap_err(),
        "names an arithmetic policy for a type that cannot carry one",
    );
    expect_violation(
        program
            .expression(id, &slots, policy_on_unbounded, None)
            .unwrap_err(),
        "names an arithmetic policy for a type that cannot carry one",
    );
    expect_violation(
        program
            .expression(id, &slots, cast_to_record, None)
            .unwrap_err(),
        "carrier cast targets a non-scalar type",
    );
    expect_violation(
        program
            .expression(id, &slots, cast_of_record, None)
            .unwrap_err(),
        "carrier cast's operand is not a scalar",
    );
    expect_violation(
        program
            .expression(id, &slots, cast_into_domain_type, None)
            .unwrap_err(),
        "carrier cast targets cannot spell a declared domain",
    );
    expect_violation(
        program
            .expression(id, &slots, cast_u8_to_bool, None)
            .unwrap_err(),
        "no exact conversion between its operand and target scalar types",
    );
    expect_violation(
        program
            .expression(id, &slots, cast_bool_to_f64, None)
            .unwrap_err(),
        "no exact conversion between its operand and target scalar types",
    );
    program.mathematical = true;
    assert_eq!(
        program
            .expression(id, &slots, valid_quotient, None)
            .unwrap()
            .result,
        Some(quotient_record)
    );
    expect_violation(
        program
            .expression(id, &slots, bad_quotient, None)
            .unwrap_err(),
        "quotient cast's operand does not match",
    );
    program.mathematical = false;
    expect_violation(
        program
            .expression(id, &slots, domain_cast_unit, None)
            .unwrap_err(),
        "domain cast cannot qualify a Unit value",
    );
    expect_violation(
        program
            .domain_removal(
                id,
                crate::body::DomainInstance {
                    declaration: guarded_domain,
                    identity: guarded_id,
                },
                u8_value,
                no_span,
            )
            .unwrap_err(),
        "removal of a domain governed by an access policy",
    );
    expect_violation(
        program
            .domain_removal(
                id,
                crate::body::DomainInstance {
                    declaration: cleaned_domain,
                    identity: cleaned_id,
                },
                u8_value,
                no_span,
            )
            .unwrap_err(),
        "removal of a domain with cleanup obligations",
    );
}

#[test]
fn type_qualification_violations_reject_instead_of_refusing_unsupported() {
    use crate::source_state::domain::DomainDefinition;
    use crate::source_state::types::{
        DomainConstraint, DomainConstraintSubject, TypeConstraintNode,
    };
    use language_core::DomainPredicatePresence;
    use numerics::arithmetic::ArithmeticDomain;
    use terminal_check_tables::RefusalReason;

    let mut sources = crate::source_inputs::SourceMap::default();
    let src_id = sources
        .add_checked_instance(
            "casts.omg".into(),
            "served",
            "casts".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let mut builder = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (
                SymbolKind::Machine,
                SymbolNameRef::Source(source_text::SourceSpan::new(
                    src_id,
                    source_text::Span::new(0, 6),
                )),
            ),
            (SymbolKind::Domain, SymbolNameRef::Static("Tag")),
            (SymbolKind::BuiltinType, SymbolNameRef::Static("u")),
        ]),
    );
    let declared = u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let caller = children.handle_at(declared);
    let tag_domain = children.handle_at(declared + 1);
    let u_sym = children.handle_at(declared + 2);
    let symbols = builder.finish();
    let builtin =
        |atom: symbols::BuiltinTypeAtom| children.handle_at(u32::try_from(atom.ordinal()).unwrap());
    let u64_sym = builtin(symbols::BuiltinTypeAtom::U64);
    let bool_sym = builtin(symbols::BuiltinTypeAtom::Bool);

    let mut typed = TypedTrees {
        symbols,
        ..Default::default()
    };
    let named = |typed: &mut TypedTrees, symbol, name: &str| {
        typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol,
            name: name.into(),
        })
    };
    let u64_ref = named(&mut typed, u64_sym, "u64");
    let bool_ref = named(&mut typed, bool_sym, "bool");
    let u_ref = named(&mut typed, u_sym, "u");

    let tag_id = typed.semantic_domains.intern("Tag");
    typed.push_domain_definition(DomainDefinition {
        symbol: tag_domain,
        name: "Tag".into(),
        semantic_id: tag_id,
        target_type: u64_ref,
        predicate_presence: DomainPredicatePresence::Absent,
        ..Default::default()
    });

    let tag_constraint = DomainConstraint {
        name: "Tag".into(),
        symbol: tag_domain,
        semantic_id: tag_id,
        subject: DomainConstraintSubject::Declared,
        ..Default::default()
    };

    let constrained =
        |typed: &mut TypedTrees, base_type: TypeReferenceHandle, items: Vec<TypeConstraintNode>| {
            let constraints = typed.type_reference_table.insert_constraints(items);
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                })
        };

    let valid_policy = constrained(
        &mut typed,
        u64_ref,
        vec![TypeConstraintNode::ArithmeticDomain(
            ArithmeticDomain::Wrapping,
        )],
    );
    let valid_domain = constrained(
        &mut typed,
        u64_ref,
        vec![TypeConstraintNode::Domain(tag_constraint.clone())],
    );
    let two_policies = constrained(
        &mut typed,
        u64_ref,
        vec![
            TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Wrapping),
            TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Saturating),
        ],
    );
    let policy_on_bool = constrained(
        &mut typed,
        bool_ref,
        vec![TypeConstraintNode::ArithmeticDomain(
            ArithmeticDomain::Wrapping,
        )],
    );
    let policy_on_unbounded = constrained(
        &mut typed,
        u_ref,
        vec![TypeConstraintNode::ArithmeticDomain(
            ArithmeticDomain::Wrapping,
        )],
    );
    let duplicate_domain = constrained(
        &mut typed,
        u64_ref,
        vec![
            TypeConstraintNode::Domain(tag_constraint.clone()),
            TypeConstraintNode::Domain(tag_constraint),
        ],
    );
    let unknown_named = constrained(
        &mut typed,
        u64_ref,
        vec![TypeConstraintNode::Named("NoSuchDomain".into())],
    );

    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    // Positive twins: a fixed-width integer accepts one policy or one declared domain.
    assert_eq!(
        program.value_type(id, valid_policy).unwrap(),
        crate::body::ValueType::Scalar(
            u64_scalar,
            crate::body::Qualification::of_policy(crate::body::Policy::Wrapping)
        )
    );
    assert!(program.value_type(id, valid_domain).is_ok());

    let expect_violation = |refusal: crate::Refusal, expected: &str| {
        assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
        assert!(
            refusal.detail.contains(expected),
            "expected `{expected}` in `{}`",
            refusal.detail
        );
    };

    expect_violation(
        program.value_type(id, two_policies).unwrap_err(),
        "more than one arithmetic policy",
    );
    expect_violation(
        program.value_type(id, policy_on_bool).unwrap_err(),
        "arithmetic policy to a non-integer carrier",
    );
    expect_violation(
        program.value_type(id, policy_on_unbounded).unwrap_err(),
        "arithmetic policy to an unbounded integer",
    );
    expect_violation(
        program.value_type(id, duplicate_domain).unwrap_err(),
        "more than once",
    );
    expect_violation(
        program.value_type(id, unknown_named).unwrap_err(),
        "names no visible domain declaration",
    );
}

#[test]
fn clause_call_and_packed_dispatch_violations_reject_instead_of_refusing_unsupported() {
    use crate::source_state::data::DataDefinition;
    use crate::source_state::expression::{TableBorrowExpression, TableCallExpression};
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::signature::StateParameter;
    use crate::source_state::state::State;
    use crate::source_state::statement::StatementNode;
    use numeric_literals::{IntegerLanding, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;
    use terminal_check_tables::RefusalReason;

    let mut sources = crate::source_inputs::SourceMap::default();
    let src_id = sources
        .add_checked_instance(
            "clause_calls.omg".into(),
            "caller helper unit_fn Pair Other",
            "clause_calls".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let span =
        |start, end| source_text::SourceSpan::new(src_id, source_text::Span::new(start, end));

    let mut builder = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Machine, SymbolNameRef::Source(span(0, 6))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(7, 13))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(14, 21))),
            (SymbolKind::Data, SymbolNameRef::Source(span(22, 26))),
            (SymbolKind::Data, SymbolNameRef::Source(span(27, 32))),
            (SymbolKind::Parameter, SymbolNameRef::Static("p")),
            (SymbolKind::Parameter, SymbolNameRef::Static("other_arg")),
            (SymbolKind::Parameter, SymbolNameRef::Static("u8_arg")),
            (SymbolKind::Machine, SymbolNameRef::Static("record_helper")),
            (SymbolKind::Parameter, SymbolNameRef::Static("rec_formal")),
            (
                SymbolKind::Parameter,
                SymbolNameRef::Static("borrowed_formal"),
            ),
        ]),
    );
    let declared = u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let caller = children.handle_at(declared);
    let helper = children.handle_at(declared + 1);
    let unit_fn = children.handle_at(declared + 2);
    let pair = children.handle_at(declared + 3);
    let other = children.handle_at(declared + 4);
    let helper_param = children.handle_at(declared + 5);
    let other_arg = children.handle_at(declared + 6);
    let u8_arg = children.handle_at(declared + 7);
    let record_helper = children.handle_at(declared + 8);
    let rec_formal = children.handle_at(declared + 9);
    let borrowed_formal = children.handle_at(declared + 10);

    let helper_state = builder
        .insert_children(helper, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let unit_state = builder
        .insert_children(unit_fn, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let rec_state = builder
        .insert_children(
            record_helper,
            [(SymbolKind::State, SymbolNameRef::Static("run"))],
        )
        .handle_at(0);

    let symbols = builder.finish();
    let builtin =
        |atom: symbols::BuiltinTypeAtom| children.handle_at(u32::try_from(atom.ordinal()).unwrap());
    let u8_sym = builtin(symbols::BuiltinTypeAtom::U8);
    let u64_sym = builtin(symbols::BuiltinTypeAtom::U64);

    let mut typed = TypedTrees {
        symbols,
        ..Default::default()
    };
    let named = |typed: &mut TypedTrees, symbol, name: &str| {
        typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol,
            name: name.into(),
        })
    };
    let u8_ref = named(&mut typed, u8_sym, "u8");
    let _u64_ref = named(&mut typed, u64_sym, "u64");
    let pair_ref = named(&mut typed, pair, "Pair");

    typed.push_data_definition(DataDefinition {
        symbol: pair,
        name: "Pair".into(),
        ..Default::default()
    });
    typed.push_data_definition(DataDefinition {
        symbol: other,
        name: "Other".into(),
        ..Default::default()
    });

    let make_name = |typed: &mut TypedTrees, symbol, label: &'static str| {
        let mut members = arena::HandleSpan::empty();
        typed.expression_table.push_name_path_member(
            &mut members,
            crate::source_state::name::Identifier::generated(label),
        );
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                head_symbol: symbol,
                symbol,
                ..Default::default()
            }))
    };

    let helper_ret = make_name(&mut typed, helper_param, "p");
    let helper_params = typed.state_parameters.insert_many([StateParameter {
        symbol: helper_param,
        name: "p".into(),
        type_reference: u8_ref,
        ..Default::default()
    }]);
    let helper_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(helper_ret)]);
    let helper_states = typed.machine_states.insert_many([State {
        symbol: helper_state,
        parameters: helper_params,
        return_type: u8_ref,
        statement_nodes: helper_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: helper,
        states: helper_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    let unit_states = typed.machine_states.insert_many([State {
        symbol: unit_state,
        return_type: TypeReferenceHandle::invalid(),
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: unit_fn,
        states: unit_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    let u8_lit = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_value(7).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U8,
            domain: ArithmeticDomain::Exact,
        }),
    ));
    let bool_lit = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let rec_params = typed.state_parameters.insert_many([StateParameter {
        symbol: rec_formal,
        name: "rec_formal".into(),
        type_reference: pair_ref,
        ..Default::default()
    }]);
    let rec_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(u8_lit)]);
    let rec_states = typed.machine_states.insert_many([State {
        symbol: rec_state,
        parameters: rec_params,
        return_type: u8_ref,
        statement_nodes: rec_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: record_helper,
        states: rec_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    let other_name = make_name(&mut typed, other_arg, "other_arg");
    let shared_other_borrow =
        typed
            .expression_table
            .insert(ExpressionNode::Borrow(TableBorrowExpression {
                target: other_name,
                access: ReferenceAccess::Shared,
            }));
    let mutable_other_borrow =
        typed
            .expression_table
            .insert(ExpressionNode::Borrow(TableBorrowExpression {
                target: other_name,
                access: ReferenceAccess::Mutable,
            }));

    let u8_name = make_name(&mut typed, u8_arg, "u8_arg");
    let one_u8_name_arg = typed.expression_table.insert_expression_handles([u8_name]);
    let one_u8_arg = typed.expression_table.insert_expression_handles([u8_lit]);
    let one_bool_arg = typed.expression_table.insert_expression_handles([bool_lit]);
    let one_other_arg = typed
        .expression_table
        .insert_expression_handles([other_name]);

    let call_unresolved = TableCallExpression {
        target_symbol: SymbolHandle::invalid(),
        ..Default::default()
    };
    let call_non_machine = TableCallExpression {
        target_symbol: pair,
        ..Default::default()
    };
    let call_valid_helper = TableCallExpression {
        target_symbol: helper,
        arguments: one_u8_arg,
        ..Default::default()
    };
    let call_u8_name = TableCallExpression {
        target_symbol: helper,
        arguments: one_u8_name_arg,
        ..Default::default()
    };
    let call_wrong_arity = TableCallExpression {
        target_symbol: helper,
        arguments: arena::HandleSpan::empty(),
        ..Default::default()
    };
    let call_wrong_scalar = TableCallExpression {
        target_symbol: helper,
        arguments: one_bool_arg,
        ..Default::default()
    };
    let call_unit = TableCallExpression {
        target_symbol: unit_fn,
        ..Default::default()
    };
    let call_wrong_record = TableCallExpression {
        target_symbol: record_helper,
        arguments: one_other_arg,
        ..Default::default()
    };

    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let u8_value = crate::body::ValueType::plain(u8_scalar);
    let pair_record = program.record(id, pair).unwrap();
    let other_record = program.record(id, other).unwrap();

    let slots = [
        Slot {
            symbol: other_arg,
            value_type: other_record,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        },
        Slot {
            symbol: u8_arg,
            value_type: u8_value,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        },
    ];
    let scope = ClauseScope {
        logical: None,
        subject: None,
        formal_fields: true,
        slots: &slots,
        values: &[],
        bound: &[],
        owner: caller,
        result: ResultTerm::Absent("result in test"),
    };
    let call_span = span(0, 6);

    // Positive twins: resolved helper call, shared borrow projection, and matching scalar binding.
    assert_eq!(
        program
            .selected_clause_machine(id, Some(call_span), &call_valid_helper)
            .unwrap(),
        helper
    );
    assert!(
        program
            .unfold(id, &scope, call_span, &[u8_lit], &call_valid_helper)
            .is_ok()
    );
    assert!(
        program
            .shared_borrowed_clause_projection(
                id,
                &scope,
                borrowed_formal,
                other_record,
                shared_other_borrow,
            )
            .is_ok()
    );
    let mut good_bound = [(
        helper_param,
        ScalarTerm::value(ValueId::new(1).unwrap(), u8_scalar),
    )];
    assert!(
        program
            .bind_call_arguments(id, &scope, &call_valid_helper, &mut good_bound)
            .is_ok()
    );

    let expect_violation = |refusal: crate::Refusal, expected: &str| {
        assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
        assert!(
            refusal.detail.contains(expected),
            "expected `{expected}` in `{}`",
            refusal.detail
        );
    };

    // Negative twins in `clause_calls.rs`: all reject with `Violation`, never `Unsupported`.
    expect_violation(
        program
            .selected_clause_machine(id, Some(call_span), &call_unresolved)
            .unwrap_err(),
        "names no resolved target declaration",
    );
    expect_violation(
        program
            .selected_clause_machine(id, Some(call_span), &call_non_machine)
            .unwrap_err(),
        "targets a declaration that is not a machine",
    );
    expect_violation(
        program
            .unfold(id, &scope, call_span, &[], &call_wrong_arity)
            .err()
            .expect("wrong arity in unfold must reject"),
        "expects 1 argument(s), got 0",
    );
    expect_violation(
        program
            .unfold(id, &scope, call_span, &[], &call_unit)
            .err()
            .expect("Unit callee in clause must reject"),
        "returns Unit and has no value",
    );
    expect_violation(
        program
            .unfold(id, &scope, call_span, &[other_name], &call_wrong_record)
            .err()
            .expect("record type mismatch in clause must reject"),
        "expects the `Pair` data type but got `Other`",
    );
    expect_violation(
        program
            .shared_borrowed_clause_projection(
                id,
                &scope,
                borrowed_formal,
                other_record,
                mutable_other_borrow,
            )
            .err()
            .expect("mutable borrow in clause must reject"),
        "must be a shared borrow",
    );
    expect_violation(
        program
            .shared_borrowed_clause_projection(
                id,
                &scope,
                borrowed_formal,
                pair_record,
                shared_other_borrow,
            )
            .err()
            .expect("borrowed type mismatch in clause must reject"),
        "expects the `Pair` data type but got `Other`",
    );
    let mut bad_arity_bound = [(
        helper_param,
        ScalarTerm::value(ValueId::new(1).unwrap(), u8_scalar),
    )];
    expect_violation(
        program
            .bind_call_arguments(id, &scope, &call_wrong_arity, &mut bad_arity_bound)
            .unwrap_err(),
        "expects 1 argument(s), got 0",
    );
    let mut bad_type_bound = [(
        helper_param,
        ScalarTerm::value(ValueId::new(1).unwrap(), u8_scalar),
    )];
    expect_violation(
        program
            .bind_call_arguments(id, &scope, &call_wrong_scalar, &mut bad_type_bound)
            .unwrap_err(),
        "scalar carrier `bool` but the parameter it is passed for requires `u8`",
    );

    let qualified_u8_slots = [Slot {
        symbol: u8_arg,
        value_type: crate::body::ValueType::Scalar(
            u8_scalar,
            crate::body::Qualification {
                policy: Some(crate::body::Policy::Wrapping),
                domains: crate::body::DomainSet::EMPTY,
            },
        ),
        assignable: false,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::NONE,
    }];
    let qualified_u8_values = [Some(ValueId::new(1).unwrap())];
    let qualified_scope = ClauseScope {
        logical: None,
        subject: None,
        formal_fields: true,
        slots: &qualified_u8_slots,
        values: &qualified_u8_values,
        bound: &[],
        owner: caller,
        result: ResultTerm::Absent("result in test"),
    };
    let mut bad_qual_bound = [(
        helper_param,
        ScalarTerm::value(ValueId::new(1).unwrap(), u8_scalar),
    )];
    expect_violation(
        program
            .bind_call_arguments(id, &qualified_scope, &call_u8_name, &mut bad_qual_bound)
            .unwrap_err(),
        "Wrapping",
    );
}

#[test]
fn spec_ruled_query_template_and_domain_cast_refusals_reject_as_violations() {
    use crate::source_state::data::{MachineParameterContract, TypeParameter, TypeParameterKind};
    use crate::source_state::expression::{
        DataLayoutQueryRequest, NativeCodeLayoutRequest, StaticMachineArgument,
        StaticSymbolApplication, TableCallExpression,
    };
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::signature::{StateParameter, StateSignature};
    use crate::source_state::state::State;
    use crate::source_state::statement::StatementNode;
    use language_core::data_layout_queries::DataLayoutQueryKind;
    use numeric_literals::{IntegerLanding, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;
    use terminal_check_tables::RefusalReason;

    let mut sources = crate::source_inputs::SourceMap::default();
    let src_id = sources
        .add_checked_instance(
            "queries_and_templates.omg".into(),
            "owner_a owner_b F G concrete_u8 concrete_u64",
            "queries_and_templates".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let span =
        |start, end| source_text::SourceSpan::new(src_id, source_text::Span::new(start, end));

    let mut builder = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Machine, SymbolNameRef::Source(span(0, 7))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(8, 15))),
            (
                SymbolKind::MachineParameter,
                SymbolNameRef::Source(span(16, 17)),
            ),
            (
                SymbolKind::MachineParameter,
                SymbolNameRef::Source(span(18, 19)),
            ),
            (SymbolKind::Machine, SymbolNameRef::Source(span(20, 31))),
            (SymbolKind::MachineParameter, SymbolNameRef::Static("H")),
            (SymbolKind::Parameter, SymbolNameRef::Static("a")),
            (SymbolKind::Parameter, SymbolNameRef::Static("b")),
            (SymbolKind::Parameter, SymbolNameRef::Static("x")),
        ]),
    );
    let declared = u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let owner_a = children.handle_at(declared);
    let owner_b = children.handle_at(declared + 1);
    let fn_param_a = children.handle_at(declared + 2);
    let fn_param_b = children.handle_at(declared + 3);
    let concrete_u8 = children.handle_at(declared + 4);
    let fn_param_u64 = children.handle_at(declared + 5);
    let owner_a_arg = children.handle_at(declared + 6);
    let owner_b_arg = children.handle_at(declared + 7);
    let concrete_u8_arg = children.handle_at(declared + 8);

    let owner_a_state = builder
        .insert_children(owner_a, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let owner_b_state = builder
        .insert_children(owner_b, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let concrete_u8_state = builder
        .insert_children(
            concrete_u8,
            [(SymbolKind::State, SymbolNameRef::Static("run"))],
        )
        .handle_at(0);

    let symbols = builder.finish();
    let builtin =
        |atom: symbols::BuiltinTypeAtom| children.handle_at(u32::try_from(atom.ordinal()).unwrap());
    let u8_sym = builtin(symbols::BuiltinTypeAtom::U8);
    let u64_sym = builtin(symbols::BuiltinTypeAtom::U64);

    let mut typed = TypedTrees {
        symbols,
        ..Default::default()
    };
    let named = |typed: &mut TypedTrees, symbol, name: &str| {
        typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol,
            name: name.into(),
        })
    };
    let u8_ref = named(&mut typed, u8_sym, "u8");
    let u64_ref = named(&mut typed, u64_sym, "u64");

    let u8_formal_sig = typed.state_parameters.insert_many([StateParameter {
        name: "p".into(),
        symbol: SymbolHandle::invalid(),
        type_reference: u8_ref,
        ..Default::default()
    }]);
    let fn_sig_u8 = StateSignature {
        parameters: u8_formal_sig,
        return_type: u8_ref,
        ..Default::default()
    };
    let u64_formal_sig = typed.state_parameters.insert_many([StateParameter {
        name: "q".into(),
        symbol: SymbolHandle::invalid(),
        type_reference: u64_ref,
        ..Default::default()
    }]);
    let fn_sig_u64 = StateSignature {
        parameters: u64_formal_sig,
        return_type: u64_ref,
        ..Default::default()
    };
    let owner_a_tparams = typed.data_type_parameters.insert_many([
        TypeParameter {
            name: "F".into(),
            symbol: fn_param_a,
            kind: TypeParameterKind::Machine {
                contract: MachineParameterContract::Structural(Box::new(fn_sig_u8.clone())),
            },
            bounds: Default::default(),
        },
        TypeParameter {
            name: "H".into(),
            symbol: fn_param_u64,
            kind: TypeParameterKind::Machine {
                contract: MachineParameterContract::Structural(Box::new(fn_sig_u64)),
            },
            bounds: Default::default(),
        },
    ]);
    let owner_b_tparams = typed.data_type_parameters.insert_many([TypeParameter {
        name: "G".into(),
        symbol: fn_param_b,
        kind: TypeParameterKind::Machine {
            contract: MachineParameterContract::Structural(Box::new(fn_sig_u8)),
        },
        bounds: Default::default(),
    }]);

    let lit_u8 = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_value(1).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U8,
            domain: ArithmeticDomain::Exact,
        }),
    ));
    let lit_bool = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let one_arg_u8 = typed.expression_table.insert_expression_handles([lit_u8]);

    let owner_a_params = typed.state_parameters.insert_many([StateParameter {
        name: "a".into(),
        symbol: owner_a_arg,
        type_reference: u8_ref,
        ..Default::default()
    }]);
    let owner_a_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(lit_u8)]);
    let owner_a_states = typed.machine_states.insert_many([State {
        symbol: owner_a_state,
        parameters: owner_a_params,
        return_type: u8_ref,
        statement_nodes: owner_a_stmts,
        ..Default::default()
    }]);
    let owner_b_params = typed.state_parameters.insert_many([StateParameter {
        name: "b".into(),
        symbol: owner_b_arg,
        type_reference: u8_ref,
        ..Default::default()
    }]);
    let owner_b_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(lit_u8)]);
    let owner_b_states = typed.machine_states.insert_many([State {
        symbol: owner_b_state,
        parameters: owner_b_params,
        return_type: u8_ref,
        statement_nodes: owner_b_stmts,
        ..Default::default()
    }]);
    let concrete_u8_params = typed.state_parameters.insert_many([StateParameter {
        name: "x".into(),
        symbol: concrete_u8_arg,
        type_reference: u8_ref,
        ..Default::default()
    }]);
    let concrete_u8_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(lit_u8)]);
    let concrete_u8_states = typed.machine_states.insert_many([State {
        symbol: concrete_u8_state,
        parameters: concrete_u8_params,
        return_type: u8_ref,
        statement_nodes: concrete_u8_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: owner_a,
        type_parameters: owner_a_tparams,
        states: owner_a_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });
    typed.push_machine(Machine {
        symbol: owner_b,
        type_parameters: owner_b_tparams,
        states: owner_b_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });
    typed.push_machine(Machine {
        symbol: concrete_u8,
        states: concrete_u8_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(owner_a).unwrap();
    let source = crate::SourceOrigin::of(span(0, 7));

    let expect_violation = |refusal: crate::Refusal, expected: &str| {
        assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
        assert!(
            refusal.detail.contains(expected),
            "expected `{expected}` in `{}`",
            refusal.detail
        );
    };

    // 1. `layout_query`: positive size_of::<u64>(), negative extra value argument.
    let valid_layout_query = DataLayoutQueryRequest::Type {
        kind: DataLayoutQueryKind::Size,
        operand: StaticMachineArgument {
            type_reference: u64_ref,
            ..StaticMachineArgument::default()
        },
    };
    let empty_call = TableCallExpression::default();
    assert!(
        program
            .layout_query(id, &empty_call, &valid_layout_query, source)
            .is_ok()
    );
    let extra_arg_call = TableCallExpression {
        arguments: one_arg_u8,
        ..TableCallExpression::default()
    };
    expect_violation(
        program
            .layout_query(id, &extra_arg_call, &valid_layout_query, source)
            .unwrap_err(),
        "layout query requires exactly one type operand and no value, receiver, or evidence arguments",
    );

    // 2. `machine_address_query` & `native_code_layout_query`: positive closed machine,
    //    negative extra value argument and open application.
    let closed_machine_arg = StaticMachineArgument {
        symbol: concrete_u8,
        ..StaticMachineArgument::default()
    };
    let open_machine_arg = StaticMachineArgument {
        symbol: concrete_u8,
        application: Some(Box::new(StaticSymbolApplication {
            member: Default::default(),
            lifetime_arguments: Default::default(),
            arguments: Default::default(),
        })),
        ..StaticMachineArgument::default()
    };
    assert!(
        program
            .machine_address_query(id, &closed_machine_arg, source)
            .is_ok()
    );
    expect_violation(
        program
            .machine_address_query(id, &open_machine_arg, source)
            .unwrap_err(),
        "`address_of` requires a closed executable machine application",
    );
    let code_layout_closed = NativeCodeLayoutRequest {
        operand: closed_machine_arg.clone(),
        discards_result: false,
    };
    let code_layout_open = NativeCodeLayoutRequest {
        operand: open_machine_arg,
        discards_result: false,
    };
    expect_violation(
        program
            .native_code_layout_query(
                id,
                ExpressionHandle::invalid(),
                &extra_arg_call,
                &code_layout_closed,
                None,
                source,
            )
            .unwrap_err(),
        "`code_layout` requires no value, receiver, or evidence arguments",
    );
    expect_violation(
        program
            .native_code_layout_query(
                id,
                ExpressionHandle::invalid(),
                &empty_call,
                &code_layout_open,
                None,
                source,
            )
            .unwrap_err(),
        "`code_layout` requires a closed executable machine application",
    );

    // 3. `scalar_domain_cast_type`: positive matching carrier, negative carrier change.
    let u8_value = crate::body::ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
    ));
    assert!(
        program
            .scalar_domain_cast_type(id, u8_ref, u8_value, source)
            .is_ok()
    );
    expect_violation(
        program
            .scalar_domain_cast_type(id, u64_ref, u8_value, source)
            .unwrap_err(),
        "domain cast cannot change the scalar carrier type",
    );

    // 4. `mathematical_application` & `passed_machine`: positive parameter and generic applications,
    //    negative twins for out-of-scope parameter, extra machine args, wrong arity, mistyped arg,
    //    const-literal machine arg, wrong machine arity, and signature mismatch.
    program.mathematical = true;
    let param_machine_arg = StaticMachineArgument {
        symbol: fn_param_a,
        ..StaticMachineArgument::default()
    };
    let valid_param_call = program
        .mathematical_application(id, &[], fn_param_a, &[], &[lit_u8], source)
        .unwrap();
    assert!(valid_param_call.is_some());
    let valid_generic_call = program
        .mathematical_application(
            id,
            &[],
            owner_b,
            std::slice::from_ref(&param_machine_arg),
            &[lit_u8],
            source,
        )
        .unwrap();
    assert!(valid_generic_call.is_some());

    expect_violation(
        program
            .mathematical_application(id, &[], fn_param_b, &[], &[lit_u8], source)
            .unwrap_err(),
        "call names a machine parameter of another machine",
    );
    expect_violation(
        program
            .mathematical_application(
                id,
                &[],
                fn_param_a,
                std::slice::from_ref(&param_machine_arg),
                &[lit_u8],
                source,
            )
            .unwrap_err(),
        "machine parameter does not accept machine arguments",
    );
    expect_violation(
        program
            .mathematical_application(id, &[], fn_param_a, &[], &[], source)
            .unwrap_err(),
        "machine parameter expects 1 value argument(s), got 0",
    );
    expect_violation(
        program
            .mathematical_application(id, &[], fn_param_a, &[], &[lit_bool], source)
            .unwrap_err(),
        "scalar carrier `bool` but the parameter it is passed for requires `u8`",
    );
    expect_violation(
        program
            .mathematical_application(
                id,
                &[],
                owner_b,
                &[param_machine_arg.clone(), param_machine_arg],
                &[lit_u8],
                source,
            )
            .unwrap_err(),
        "generic mathematical machine expects 1 machine argument(s), got 2",
    );
    let wrong_sig_machine_arg = StaticMachineArgument {
        symbol: fn_param_u64,
        ..StaticMachineArgument::default()
    };
    expect_violation(
        program
            .mathematical_application(
                id,
                &[],
                owner_b,
                &[wrong_sig_machine_arg],
                &[lit_u8],
                source,
            )
            .unwrap_err(),
        "machine argument signature differs from the declared machine parameter signature",
    );
    let const_literal_machine_arg = StaticMachineArgument {
        const_literal: Some(IntegerLiteral::from_value(7)),
        ..StaticMachineArgument::default()
    };
    expect_violation(
        program
            .mathematical_application(
                id,
                &[],
                owner_b,
                &[const_literal_machine_arg],
                &[lit_u8],
                source,
            )
            .unwrap_err(),
        "machine argument cannot be a constant literal or evidence projection",
    );
}

#[test]
fn spec_ruled_quotient_refusals_reject_as_violations() {
    use crate::body::{DomainInstance, DomainSet, Qualification};
    use crate::source_state::data::{
        DataDefinition, DataProperties, QuotientDefinition, QuotientEquivalenceSelection,
    };
    use crate::source_state::expression::{
        BinaryOperator, QuotientOperationKind, QuotientOperationRequest, QuotientTheoremRole,
        QuotientTheoremSelection, StaticMachineArgument, TableBinaryExpression,
        TableCallExpression, TableNamePath,
    };
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::signature::{
        SignatureContract, SignatureContractKind, StateParameter,
    };
    use crate::source_state::state::State;
    use crate::source_state::statement::StatementNode;
    use crate::source_state::trait_definition::{Conformance, TraitDefinition};
    use language_core::Multiplicity;
    use numeric_literals::{IntegerLanding, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;
    use semantic_vocabulary::SemanticDomainId;
    use terminal_check_tables::RefusalReason;

    let mut sources = crate::source_inputs::SourceMap::default();
    let src_id = sources
        .add_checked_instance(
            "quotients.omg".into(),
            "caller rep cong bad_cong rel other_rel MereEquivalence OtherTrait GoodConf WrongCarrierConf AffineData",
            "quotients".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let span =
        |start, end| source_text::SourceSpan::new(src_id, source_text::Span::new(start, end));

    let mut builder = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Machine, SymbolNameRef::Source(span(0, 6))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(7, 10))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(11, 15))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(16, 24))),
            (SymbolKind::Function, SymbolNameRef::Source(span(25, 28))),
            (SymbolKind::Function, SymbolNameRef::Source(span(29, 38))),
            (SymbolKind::Trait, SymbolNameRef::Source(span(39, 54))),
            (SymbolKind::Trait, SymbolNameRef::Source(span(55, 65))),
            (SymbolKind::Conformance, SymbolNameRef::Source(span(66, 74))),
            (SymbolKind::Conformance, SymbolNameRef::Source(span(75, 91))),
            (SymbolKind::Data, SymbolNameRef::Source(span(92, 102))),
            (SymbolKind::Parameter, SymbolNameRef::Static("x")),
            (SymbolKind::Parameter, SymbolNameRef::Static("left")),
            (SymbolKind::Parameter, SymbolNameRef::Static("right")),
            (SymbolKind::Parameter, SymbolNameRef::Static("extra")),
        ]),
    );
    let declared = u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let caller = children.handle_at(declared);
    let rep = children.handle_at(declared + 1);
    let cong = children.handle_at(declared + 2);
    let bad_cong = children.handle_at(declared + 3);
    let rel = children.handle_at(declared + 4);
    let other_rel = children.handle_at(declared + 5);
    let mere_eq_trait = children.handle_at(declared + 6);
    let other_trait = children.handle_at(declared + 7);
    let good_conf = children.handle_at(declared + 8);
    let wrong_carrier_conf = children.handle_at(declared + 9);
    let affine_data = children.handle_at(declared + 10);
    let rep_param = children.handle_at(declared + 11);
    let cong_left = children.handle_at(declared + 12);
    let cong_right = children.handle_at(declared + 13);
    let cong_extra = children.handle_at(declared + 14);

    let rep_state = builder
        .insert_children(rep, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let cong_state = builder
        .insert_children(cong, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let bad_cong_state = builder
        .insert_children(
            bad_cong,
            [(SymbolKind::State, SymbolNameRef::Static("run"))],
        )
        .handle_at(0);

    let symbols = builder.finish();
    let builtin =
        |atom: symbols::BuiltinTypeAtom| children.handle_at(u32::try_from(atom.ordinal()).unwrap());
    let u8_sym = builtin(symbols::BuiltinTypeAtom::U8);

    let mut typed = TypedTrees {
        symbols,
        ..Default::default()
    };
    let named = |typed: &mut TypedTrees, symbol, name: &str| {
        typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol,
            name: name.into(),
        })
    };
    let u8_ref = named(&mut typed, u8_sym, "u8");
    let rel_ref = named(&mut typed, rel, "rel");

    typed.push_trait_definition(TraitDefinition {
        symbol: mere_eq_trait,
        name: "MereEquivalence".into(),
        ..Default::default()
    });
    typed.push_trait_definition(TraitDefinition {
        symbol: other_trait,
        name: "OtherTrait".into(),
        ..Default::default()
    });
    let good_conf_args = typed
        .type_reference_table
        .insert_type_reference_handles([u8_ref, rel_ref]);
    let wrong_arity_args = typed
        .type_reference_table
        .insert_type_reference_handles([u8_ref]);
    typed.push_conformance(Conformance {
        symbol: good_conf,
        trait_symbol: mere_eq_trait,
        arguments: good_conf_args,
        ..Default::default()
    });
    typed.push_conformance(Conformance {
        symbol: wrong_carrier_conf,
        trait_symbol: mere_eq_trait,
        arguments: wrong_arity_args,
        ..Default::default()
    });
    typed.push_data_definition(DataDefinition {
        symbol: affine_data,
        name: "AffineData".into(),
        properties: DataProperties {
            multiplicity: Multiplicity::Affine,
        },
        ..Default::default()
    });

    let make_name = |typed: &mut TypedTrees, symbol, label: &str| {
        let mut members = arena::HandleSpan::empty();
        typed.expression_table.push_name_path_member(
            &mut members,
            crate::source_state::name::Identifier::generated(label),
        );
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                head_symbol: symbol,
                symbol,
                ..Default::default()
            }))
    };

    let lit_u8 = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_value(1).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U8,
            domain: ArithmeticDomain::Exact,
        }),
    ));
    let lit_bool = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let rep_ret = make_name(&mut typed, rep_param, "x");
    let rep_params = typed.state_parameters.insert_many([StateParameter {
        symbol: rep_param,
        name: "x".into(),
        type_reference: u8_ref,
        ..Default::default()
    }]);
    let rep_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(rep_ret)]);
    let rep_states = typed.machine_states.insert_many([State {
        symbol: rep_state,
        parameters: rep_params,
        return_type: u8_ref,
        statement_nodes: rep_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: rep,
        states: rep_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    // Valid congruence theorem for a pass-through u8 parameter: `ensures rep(left) == rep(left)`.
    let left_name = make_name(&mut typed, cong_left, "left");
    let left_args = typed
        .expression_table
        .insert_expression_handles([left_name]);
    let call_rep_left =
        typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                target_symbol: rep,
                arguments: left_args,
                ..Default::default()
            })));
    let cong_eq = typed
        .expression_table
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            policy: ArithmeticDomain::Exact,
            policy_operands: None,
            negation: false,
            operator: BinaryOperator::Equal,
            left: call_rep_left,
            right: call_rep_left,
        }));
    let cong_facts = typed
        .proof_facts
        .insert_many([crate::source_state::domain::ProofFact::Expression(cong_eq)]);
    let cong_contracts = typed.signature_contracts.insert_many([SignatureContract {
        kind: SignatureContractKind::Ensures,
        facts: cong_facts,
        ..Default::default()
    }]);
    let cong_params = typed.state_parameters.insert_many([StateParameter {
        symbol: cong_left,
        name: "left".into(),
        type_reference: u8_ref,
        ..Default::default()
    }]);
    let cong_states = typed.machine_states.insert_many([State {
        symbol: cong_state,
        parameters: cong_params,
        return_type: TypeReferenceHandle::invalid(),
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: cong,
        states: cong_states,
        contracts: cong_contracts,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    // Invalid congruence theorem: unexpected extra parameter.
    let bad_cong_params = typed.state_parameters.insert_many([
        StateParameter {
            symbol: cong_right,
            name: "right".into(),
            type_reference: u8_ref,
            ..Default::default()
        },
        StateParameter {
            symbol: cong_extra,
            name: "extra".into(),
            type_reference: u8_ref,
            ..Default::default()
        },
    ]);
    let bad_cong_states = typed.machine_states.insert_many([State {
        symbol: bad_cong_state,
        parameters: bad_cong_params,
        return_type: TypeReferenceHandle::invalid(),
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: bad_cong,
        states: bad_cong_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    let one_u8_arg = typed.expression_table.insert_expression_handles([lit_u8]);
    let one_bool_arg = typed.expression_table.insert_expression_handles([lit_bool]);

    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();
    let source = crate::SourceOrigin::of(span(0, 6));
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let u8_value = crate::body::ValueType::plain(u8_scalar);

    let expect_violation = |refusal: crate::Refusal, expected: &str| {
        assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
        assert!(
            refusal.detail.contains(expected),
            "expected `{expected}` in `{}`",
            refusal.detail
        );
    };

    // 1. `quotient_equivalence`: positive closed MereEquivalence; negative missing / wrong relation / wrong trait / wrong carrier.
    let good_selection = QuotientEquivalenceSelection {
        relation: vec!["rel".into()],
        relation_symbol: rel,
        relation_arguments: Default::default(),
        trait_name: "MereEquivalence".into(),
        trait_symbol: mere_eq_trait,
        trait_arguments: Default::default(),
        conformance_name: "GoodConf".into(),
        conformance_symbol: good_conf,
        conformance_arguments: Default::default(),
    };
    let good_quotient = QuotientDefinition {
        carrier: u8_ref,
        relation: vec!["rel".into()],
        relation_symbol: rel,
        relation_arguments: Default::default(),
        equivalence: Some(good_selection.clone()),
    };
    assert!(
        program
            .quotient_equivalence(id, &good_quotient, u8_value)
            .is_ok()
    );
    expect_violation(
        program
            .quotient_equivalence(
                id,
                &QuotientDefinition {
                    equivalence: None,
                    ..good_quotient.clone()
                },
                u8_value,
            )
            .unwrap_err(),
        "quotient that selects no equivalence of its relation",
    );
    expect_violation(
        program
            .quotient_equivalence(
                id,
                &QuotientDefinition {
                    equivalence: Some(QuotientEquivalenceSelection {
                        relation_symbol: other_rel,
                        ..good_selection.clone()
                    }),
                    ..good_quotient.clone()
                },
                u8_value,
            )
            .unwrap_err(),
        "quotient equivalence selection names a different relation",
    );
    expect_violation(
        program
            .quotient_equivalence(
                id,
                &QuotientDefinition {
                    equivalence: Some(QuotientEquivalenceSelection {
                        conformance_symbol: other_trait,
                        ..good_selection.clone()
                    }),
                    ..good_quotient.clone()
                },
                u8_value,
            )
            .unwrap_err(),
        "quotient's equivalence is no declared conformance",
    );
    expect_violation(
        program
            .quotient_equivalence(
                id,
                &QuotientDefinition {
                    equivalence: Some(QuotientEquivalenceSelection {
                        conformance_symbol: wrong_carrier_conf,
                        ..good_selection
                    }),
                    ..good_quotient
                },
                u8_value,
            )
            .unwrap_err(),
        "quotient MereEquivalence conformance must apply to carrier and relation",
    );

    // 2. `check_custody_free_copy_carrier`: positive plain u8; negative domain-qualified scalar and affine data.
    assert!(
        program
            .check_custody_free_copy_carrier(id, u8_value, &mut Vec::new())
            .is_ok()
    );
    let qualified_u8 = u8_value
        .qualified(Qualification {
            policy: None,
            domains: DomainSet::EMPTY
                .with(DomainInstance {
                    declaration: rel,
                    identity: SemanticDomainId::NULL,
                })
                .unwrap(),
        })
        .unwrap();
    expect_violation(
        program
            .check_custody_free_copy_carrier(id, qualified_u8, &mut Vec::new())
            .unwrap_err(),
        "executable quotient carrier with domain-qualified custody",
    );
    let affine_record = program.record(id, affine_data).unwrap();
    expect_violation(
        program
            .check_custody_free_copy_carrier(id, affine_record, &mut Vec::new())
            .unwrap_err(),
        "executable quotient carrier must be copyable without cleanup",
    );

    // 3. `quotient_operation_call` & `validate_executable_congruence`: positive call;
    //    negative const-literal selector, non-machine selector, missing theorem, wrong arity, wrong type, extra congruence params.
    let rep_arg = StaticMachineArgument {
        symbol: rep,
        ..Default::default()
    };
    let cong_sel = QuotientTheoremSelection {
        role: QuotientTheoremRole::Congruence,
        application: StaticMachineArgument {
            symbol: cong,
            ..Default::default()
        },
    };
    let good_request = QuotientOperationRequest {
        kind: QuotientOperationKind::Lift,
        representative_operation: rep_arg.clone(),
        theorem_evidence: vec![cong_sel.clone()].into_boxed_slice(),
    };
    let valid_call = TableCallExpression {
        arguments: one_u8_arg,
        ..Default::default()
    };
    program
        .quotient_operation_call(
            id,
            &[],
            ExpressionHandle::invalid(),
            &valid_call,
            &good_request,
            source,
            Some(u8_value),
        )
        .unwrap();
    expect_violation(
        program
            .quotient_operation_call(
                id,
                &[],
                ExpressionHandle::invalid(),
                &valid_call,
                &QuotientOperationRequest {
                    representative_operation: StaticMachineArgument {
                        const_literal: Some(IntegerLiteral::from_value(5)),
                        ..Default::default()
                    },
                    ..good_request.clone()
                },
                source,
                Some(u8_value),
            )
            .unwrap_err(),
        "quotient operation cannot select a constant literal or evidence projection",
    );
    expect_violation(
        program
            .quotient_operation_call(
                id,
                &[],
                ExpressionHandle::invalid(),
                &valid_call,
                &QuotientOperationRequest {
                    representative_operation: StaticMachineArgument {
                        symbol: affine_data,
                        ..Default::default()
                    },
                    ..good_request.clone()
                },
                source,
                Some(u8_value),
            )
            .unwrap_err(),
        "quotient operation that selects something other than a machine",
    );
    expect_violation(
        program
            .quotient_operation_call(
                id,
                &[],
                ExpressionHandle::invalid(),
                &valid_call,
                &QuotientOperationRequest {
                    theorem_evidence: Vec::new().into_boxed_slice(),
                    ..good_request.clone()
                },
                source,
                Some(u8_value),
            )
            .unwrap_err(),
        "quotient operation that selects other than a congruence and one transport",
    );
    expect_violation(
        program
            .quotient_operation_call(
                id,
                &[],
                ExpressionHandle::invalid(),
                &TableCallExpression::default(),
                &good_request,
                source,
                Some(u8_value),
            )
            .unwrap_err(),
        "quotient operation argument count does not match representative",
    );
    expect_violation(
        program
            .quotient_operation_call(
                id,
                &[],
                ExpressionHandle::invalid(),
                &TableCallExpression {
                    arguments: one_bool_arg,
                    ..Default::default()
                },
                &good_request,
                source,
                Some(u8_value),
            )
            .unwrap_err(),
        "quotient operation argument type does not match representative parameter",
    );
    expect_violation(
        program
            .quotient_operation_call(
                id,
                &[],
                ExpressionHandle::invalid(),
                &valid_call,
                &QuotientOperationRequest {
                    theorem_evidence: vec![QuotientTheoremSelection {
                        role: QuotientTheoremRole::Congruence,
                        application: StaticMachineArgument {
                            symbol: bad_cong,
                            ..Default::default()
                        },
                    }]
                    .into_boxed_slice(),
                    ..good_request
                },
                source,
                Some(u8_value),
            )
            .unwrap_err(),
        "quotient congruence theorem has unexpected extra parameters",
    );
}

#[test]
fn spec_ruled_family_and_float_meaning_refusals_reject_as_violations() {
    use crate::read::contracts::{ClauseScope, ResultTerm};
    use crate::source_state::data::{
        DataDefinition, DataField, DataMember, TypeParameter, TypeParameterKind,
    };
    use crate::source_state::expression::{TableCallExpression, TableNamePath};
    use crate::source_state::machine::{Machine, MachineBodyStatus};
    use crate::source_state::signature::StateParameter;
    use crate::source_state::state::State;
    use crate::source_state::statement::{StatementNode, TableLocalData};
    use language_core::BindingRelevance;
    use terminal_check_tables::RefusalReason;

    let mut sources = crate::source_inputs::SourceMap::default();
    let src_id = sources
        .add_checked_instance(
            "families_and_floats.omg".into(),
            "caller thm_empty thm_plain IndexedFamily PlainData bad_wrapper",
            "families_and_floats".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let span =
        |start, end| source_text::SourceSpan::new(src_id, source_text::Span::new(start, end));

    let mut builder = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Machine, SymbolNameRef::Source(span(0, 6))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(7, 16))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(17, 26))),
            (SymbolKind::Data, SymbolNameRef::Source(span(27, 40))),
            (SymbolKind::Data, SymbolNameRef::Source(span(41, 50))),
            (SymbolKind::Machine, SymbolNameRef::Source(span(51, 62))),
            (SymbolKind::Parameter, SymbolNameRef::Static("n")),
            (SymbolKind::Parameter, SymbolNameRef::Static("ev")),
            (SymbolKind::Local, SymbolNameRef::Static("local_ev")),
        ]),
    );
    let declared = u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let caller = children.handle_at(declared);
    let thm_empty = children.handle_at(declared + 1);
    let thm_plain = children.handle_at(declared + 2);
    let indexed_family = children.handle_at(declared + 3);
    let plain_data = children.handle_at(declared + 4);
    let bad_wrapper = children.handle_at(declared + 5);
    let n_param = children.handle_at(declared + 6);
    let ev_param = children.handle_at(declared + 7);
    let local_ev = children.handle_at(declared + 8);

    let caller_state = builder
        .insert_children(caller, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let bad_wrapper_state = builder
        .insert_children(
            bad_wrapper,
            [(SymbolKind::State, SymbolNameRef::Static("run"))],
        )
        .handle_at(0);

    let symbols = builder.finish();
    let builtin =
        |atom: symbols::BuiltinTypeAtom| children.handle_at(u32::try_from(atom.ordinal()).unwrap());
    let u64_sym = builtin(symbols::BuiltinTypeAtom::U64);

    let mut typed = TypedTrees {
        symbols,
        ..Default::default()
    };
    let named = |typed: &mut TypedTrees, symbol, name: &str| {
        typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol,
            name: name.into(),
        })
    };
    let u64_ref = named(&mut typed, u64_sym, "u64");
    let plain_ref = named(&mut typed, plain_data, "PlainData");
    let lit_u64 = typed
        .expression_table
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let const_one_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::ConstExpression(lit_u64));
    let indexed_args = typed
        .type_reference_table
        .insert_type_reference_handles([const_one_ref]);
    let indexed_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: indexed_family,
            base_name: "IndexedFamily".into(),
            lifetime_arguments: Vec::new(),
            arguments: indexed_args,
        });

    let family_tparams = typed.data_type_parameters.insert_many([TypeParameter {
        name: "N".into(),
        symbol: n_param,
        kind: TypeParameterKind::Value {
            type_reference: u64_ref,
        },
        bounds: Default::default(),
    }]);
    let family_members = typed
        .data_members
        .insert_many([DataMember::Field(DataField {
            name: "child".into(),
            type_reference: indexed_ref,
            ..Default::default()
        })]);
    typed.push_data_definition(DataDefinition {
        symbol: indexed_family,
        name: "IndexedFamily".into(),
        type_parameters: family_tparams,
        members: family_members,
        ..Default::default()
    });
    typed.push_data_definition(DataDefinition {
        symbol: plain_data,
        name: "PlainData".into(),
        ..Default::default()
    });

    let bad_wrapper_stmts = typed
        .statement_table
        .insert_statements([StatementNode::Expression(lit_u64)]);
    let bad_wrapper_states = typed.machine_states.insert_many([State {
        symbol: bad_wrapper_state,
        return_type: u64_ref,
        statement_nodes: bad_wrapper_stmts,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: bad_wrapper,
        states: bad_wrapper_states,
        body_is_present: true,
        body_status: MachineBodyStatus::Complete,
        ..Default::default()
    });

    let empty_state = State::default();
    let plain_params = typed.state_parameters.insert_many([StateParameter {
        symbol: ev_param,
        name: "ev".into(),
        type_reference: plain_ref,
        ..Default::default()
    }]);
    let plain_state = State {
        parameters: plain_params,
        ..Default::default()
    };
    let thm_empty_machine = Machine {
        symbol: thm_empty,
        ..Default::default()
    };
    let thm_plain_machine = Machine {
        symbol: thm_plain,
        ..Default::default()
    };

    let result_expr = typed
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            reserved_result_of: caller_state,
            ..Default::default()
        }));
    let bad_wrapper_call =
        typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                target_symbol: bad_wrapper,
                ..Default::default()
            })));

    let mut program = Program::new(&typed, false);
    let id = program.reserve_row(caller).unwrap();

    let expect_violation = |refusal: crate::Refusal, expected: &str| {
        assert_eq!(refusal.reason, RefusalReason::Violation, "{refusal:?}");
        assert!(
            refusal.detail.contains(expected),
            "expected `{expected}` in `{}`",
            refusal.detail
        );
    };

    // 1. `family_theorem`: missing evidence formal and non-indexed evidence formal reject as `Violation`.
    expect_violation(
        program
            .family_theorem(id, &thm_empty_machine, &empty_state)
            .unwrap_err(),
        "theorem over indexed data without its evidence",
    );
    expect_violation(
        program
            .family_theorem(id, &thm_plain_machine, &plain_state)
            .unwrap_err(),
        "theorem over data that is not indexed",
    );

    // 2. `evidence_statement`: positive plain statement succeeds; non-erased indexed local rejects as `Violation`.
    let plain_local = StatementNode::LocalData(TableLocalData {
        symbol: local_ev,
        type_reference: plain_ref,
        relevance: BindingRelevance::Relevant,
        ..Default::default()
    });
    assert!(
        !program
            .check_evidence_statement(id, caller, &plain_local)
            .unwrap()
    );
    let non_erased_indexed_local = StatementNode::LocalData(TableLocalData {
        symbol: local_ev,
        type_reference: indexed_ref,
        relevance: BindingRelevance::Relevant,
        ..Default::default()
    });
    expect_violation(
        program
            .check_evidence_statement(id, caller, &non_erased_indexed_local)
            .unwrap_err(),
        "indexed data in a local that is not erased",
    );

    // 3. `float_meaning_identity`: `result` outside return clause and non-FloatMeaning wrapper reject as `Violation`.
    let scope = ClauseScope {
        slots: &[],
        values: &[],
        bound: &[],
        owner: caller_state,
        result: ResultTerm::Absent("result in test"),
        formal_fields: false,
        logical: None,
        subject: None,
    };
    expect_violation(
        program
            .float_meaning_identity(id, &scope, result_expr, result_expr)
            .unwrap_err(),
        "float meaning result outside its return clause",
    );
    expect_violation(
        program
            .float_meaning_identity(id, &scope, bad_wrapper_call, bad_wrapper_call)
            .unwrap_err(),
        "float meaning call returns a different declared type",
    );

    // 4. `evidence_field_indices` and `family_record`: valid indexed field succeeds; unapplied
    //    reference and non-case family member reject as `Violation`.
    let family_data = typed
        .unique_data_definition_by_symbol(indexed_family)
        .unwrap();
    let family_params = typed.data_type_parameters(family_data);
    assert!(
        program
            .evidence_field_indices(id, family_params, indexed_ref)
            .is_ok()
    );
    expect_violation(
        program
            .evidence_field_indices(id, family_params, plain_ref)
            .unwrap_err(),
        "indexed data named without its indices",
    );
    expect_violation(
        program.family_record(id, family_data).unwrap_err(),
        "indexed data with a field outside a case",
    );
}

#[test]
fn address_type_parameterizes_atom_type_and_mathematical_context() {
    let (typed, _) = unit_machines();
    let program64 = Program::new(&typed, false);
    assert_eq!(
        program64.atom_type(symbols::BuiltinTypeAtom::Address, machine()),
        Ok(ScalarType::Integer(IntegerType::address(64).unwrap()))
    );
    assert_eq!(
        program64
            .mathematical_address_context()
            .carrier(machine())
            .unwrap(),
        semantic_vocabulary::ClosedIntegerType::address(64).unwrap()
    );

    let mut program32 = Program::new(&typed, false);
    program32.address_type = IntegerType::address(32).unwrap();
    assert_eq!(
        program32.atom_type(symbols::BuiltinTypeAtom::Address, machine()),
        Ok(ScalarType::Integer(IntegerType::address(32).unwrap()))
    );
    assert_eq!(
        program32
            .mathematical_address_context()
            .carrier(machine())
            .unwrap(),
        semantic_vocabulary::ClosedIntegerType::address(32).unwrap()
    );
}
