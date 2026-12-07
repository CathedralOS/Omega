use super::*;
use crate::Unpositioned;
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};

#[test]
fn copied_call_bindings_keep_their_exact_authored_state() {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
    use crate::declaration_selection::AuthoredDeclarationSelectionKind;
    use crate::declaration_selection::ResolvedAuthoredCallBinding;
    use crate::source_state::{MachineSpecialization, machine::Machine, state::State};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::SymbolNameRef;
    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("source")),
            (SymbolKind::Machine, SymbolNameRef::Static("foreign")),
        ],
    );
    let source = declarations.handle_at(0);
    let foreign = declarations.handle_at(1);
    let source_state = builder
        .insert_children(source, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let foreign_state = builder
        .insert_children(foreign, [(SymbolKind::State, SymbolNameRef::Static("run"))])
        .handle_at(0);
    let mut typed = crate::source_state::TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let instance =
        typed
            .symbols
            .insert_generated_root_from(source, SymbolKind::Machine, "instance");
    let state = typed
        .symbols
        .insert_generated_children_from(instance, [(source_state, SymbolKind::State, "run")])
        .handle_at(0);
    for (symbol, state) in [
        (source, source_state),
        (foreign, foreign_state),
        (instance, state),
    ] {
        let states = typed.machine_states.insert_many([State {
            symbol: state,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol,
            states,
            ..Default::default()
        });
    }
    let row = MachineSpecialization {
        template: source,
        instance,
        states: typed.captured_machine_states.insert_many([
            crate::source_state::CapturedMachineState {
                template: source_state,
                instance: state,
            },
        ]),
        ..Default::default()
    };
    typed.machine_specializations.push(row.clone());
    let binding = ResolvedAuthoredCallBinding {
        selected: state,
        original: source_state,
    };
    let id = MachineId::new(1).unwrap();
    let mut selection = |symbol| {
        typed
            .record_resolved_authored_declaration_selection_once(
                source_text::SourceSpan::default(),
                AuthoredDeclarationSelectionExposure::PrivateImplementation,
                AuthoredDeclarationSelectionKind::Call,
                symbol,
            )
            .unwrap()
    };
    let ledger_names_machine = selection(source);
    let ledger_names_unrelated_entry = selection(foreign_state);
    assert!(
        Program::new(&typed, false)
            .direct_selection(id, state, Some(ledger_names_machine), None)
            .is_ok()
    );
    assert!(
        Program::new(&typed, false)
            .direct_selection(id, state, Some(ledger_names_unrelated_entry), None)
            .is_err()
    );
    assert!(
        Program::new(&typed, false)
            .direct_selection(id, state, None, Some(binding))
            .is_ok()
    );
    assert!(
        Program::new(&typed, false)
            .direct_selection(
                id,
                instance,
                None,
                Some(ResolvedAuthoredCallBinding {
                    selected: instance,
                    original: source
                })
            )
            .is_ok()
    );
    assert!(
        Program::new(&typed, false)
            .direct_selection(
                id,
                state,
                None,
                Some(ResolvedAuthoredCallBinding {
                    original: foreign_state,
                    ..binding
                })
            )
            .is_err()
    );
    assert!(
        Program::new(&typed, false)
            .direct_selection(
                id,
                state,
                None,
                Some(ResolvedAuthoredCallBinding {
                    original: SymbolHandle::invalid(),
                    ..binding
                })
            )
            .is_err()
    );
    typed
        .machine_specializations
        .edit(|rows| rows[0].template = foreign);
    assert!(
        Program::new(&typed, false)
            .direct_selection(id, state, None, Some(binding))
            .is_err()
    );
    typed
        .machine_specializations
        .edit(|rows| rows[0] = row.clone());
    typed
        .machine_specializations
        .edit(|rows| rows[0].states = Default::default());
    assert!(
        Program::new(&typed, false)
            .direct_selection(id, state, Some(ledger_names_machine), None)
            .is_err()
    );
    assert!(
        Program::new(&typed, false)
            .direct_selection(id, state, None, Some(binding))
            .is_err(),
        "a machine receipt alone does not establish its entry correspondence"
    );
    typed
        .machine_specializations
        .edit(|rows| rows[0] = row.clone());
    typed.machine_specializations.push(row);
    assert!(
        Program::new(&typed, false)
            .direct_selection(id, state, None, Some(binding))
            .is_err()
    );
    typed.machine_specializations.clear();
    assert!(
        Program::new(&typed, false)
            .direct_selection(id, state, None, Some(binding))
            .is_err(),
        "generated_from is insufficient without the actual application"
    );
}

#[test]
fn saved_subject_reads_keep_loan_provenance_without_replaying_selectors() {
    let id = MachineId::new(1).unwrap();
    let mut typed = crate::source_state::TypedTrees::default();
    let marker = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let capture = typed.expression_table.insert_match_subject(marker);
    let foreign = typed.expression_table.insert_match_subject(marker);
    let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
    let record = ValueType::record(StructuralTypeId::new(1).unwrap());
    let scalar = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
    ));
    let slot = |slot| Expression {
        call_context: None,
        kind: ExpressionKind::Slot(slot),
        result: Some(if slot == 1 {
            scalar
        } else if slot == 0 {
            ValueType::record(StructuralTypeId::new(2).unwrap())
        } else {
            record
        }),
        source,
    };
    let saved = |capture| Expression {
        call_context: None,
        kind: ExpressionKind::SavedSubject(capture),
        result: Some(record),
        source,
    };
    let borrow = |place: Expression| {
        let result = place.result;
        Expression {
            call_context: None,
            kind: ExpressionKind::Borrow {
                access: ReferenceAccess::Mutable,
                place: Box::new(place),
                home: None,
                window: None,
            },
            result,
            source,
        }
    };
    let payload = |capture| Expression {
        call_context: None,
        kind: ExpressionKind::Payload {
            base: Box::new(saved(capture)),
            case: 0,
            field: 0,
        },
        result: Some(scalar),
        source,
    };
    let captures = vec![(
        capture,
        Expression {
            call_context: None,
            kind: ExpressionKind::Index {
                base: Box::new(slot(0)),
                index: Box::new(slot(1)),
                contract: Box::new(crate::body::CollectionContract {
                    primitive: language_core::sealed_intrinsics::CollectionPrimitive::ReadArray,
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    extent: None,
                }),
            },
            result: Some(record),
            source,
        },
    )];
    // The payload aliases the original array, but its selector was read
    // before the call. Lending that selector's slot must not replay it.
    let overlapping = lent_storage_is_untouched(
        id,
        &[borrow(slot(0)), payload(capture)],
        &captures,
        |_| false,
        |_| false,
        |_| false,
        |_, _| None,
    )
    .unwrap_err();
    assert_eq!(
        overlapping.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert!(
        overlapping
            .detail
            .contains("argument that names storage another argument lends")
    );
    assert!(
        lent_storage_is_untouched(
            id,
            &[borrow(slot(1)), payload(capture)],
            &captures,
            |_| false,
            |_| false,
            |_| false,
            |_, _| None
        )
        .is_ok()
    );
    assert!(
        lent_storage_is_untouched(
            id,
            &[borrow(slot(2)), payload(capture)],
            &captures,
            |_| false,
            |_| false,
            |_| false,
            |_, _| None
        )
        .is_ok()
    );
    let refused = lent_storage_is_untouched(
        id,
        &[borrow(slot(0)), payload(foreign)],
        &captures,
        |_| false,
        |_| false,
        |_| false,
        |_, _| None,
    )
    .unwrap_err();
    assert!(refused.detail.contains("outside its match capture"));
    assert!(
        lent_storage_is_untouched(
            id,
            &[borrow(saved(capture)), payload(capture)],
            &captures,
            |_| false,
            |_| false,
            |_| false,
            |_, _| None
        )
        .is_err()
    );
    assert!(
        lent_storage_is_untouched(
            id,
            &[borrow(slot(2)), payload(capture)],
            &[(capture, saved(capture))],
            |_| false,
            |_| false,
            |_| false,
            |_, _| None
        )
        .is_err()
    );
}

/// AGENTS.md rule 3: a loan of one field leaves a sibling field usable,
/// and a shared loan leaves its own storage readable.
#[test]
fn lent_storage_is_judged_by_field_path_and_access() {
    let id = MachineId::new(1).unwrap();
    let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
    let record = ValueType::record(StructuralTypeId::new(1).unwrap());
    let scalar = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
    ));
    let root = || Expression {
        call_context: None,
        kind: ExpressionKind::Slot(0),
        result: Some(record),
        source,
    };
    let field = |field, result| Expression {
        call_context: None,
        kind: ExpressionKind::Field {
            base: Box::new(Expression {
                call_context: None,
                kind: ExpressionKind::Referent(Box::new(root())),
                result: Some(record),
                source,
            }),
            field,
        },
        result: Some(result),
        source,
    };
    let borrow = |access, place: Expression| Expression {
        call_context: None,
        result: place.result,
        kind: ExpressionKind::Borrow {
            access,
            place: Box::new(place),
            home: None,
            window: None,
        },
        source,
    };
    let check_with_copy = |arguments: &[Expression], shared: bool, owned: bool| {
        lent_storage_is_untouched(
            id,
            arguments,
            &[],
            |_| false,
            |argument| owned && argument.result == Some(record),
            |_| shared,
            |_, field| StructuralFieldId::new(u64::try_from(field).ok()? + 1),
        )
    };
    let check = |arguments: &[Expression], shared| check_with_copy(arguments, shared, false);
    let mutable = || borrow(ReferenceAccess::Mutable, field(1, record));
    let shared = || borrow(ReferenceAccess::Shared, field(1, record));
    // The first owned field is already copied when the second argument
    // borrows its backing. Reversing them reads through a live exclusive loan.
    assert!(check_with_copy(&[field(1, record), mutable()], false, true).is_ok());
    assert!(check_with_copy(&[mutable(), field(1, record)], false, true).is_err());
    // `f(fs.fd, @mutable fs.buffer)`: distinct fields.
    assert!(check(&[field(0, scalar), mutable()], false).is_ok());
    // The scalar field read only overlaps a loan formed before it.
    let inner = Expression {
        call_context: None,
        kind: ExpressionKind::Field {
            base: Box::new(field(1, record)),
            field: 0,
        },
        result: Some(scalar),
        source,
    };
    assert!(check(&[inner.clone(), mutable()], false).is_ok());
    let refused = check(&[mutable(), inner.clone()], false).unwrap_err();
    assert_eq!(
        refused.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert!(
        refused
            .detail
            .contains("argument that names storage another argument lends")
    );
    // A loan selector reading storage lent exclusively by another argument is
    // also a borrow-conflict violation.
    let indexed_borrow = borrow(
        ReferenceAccess::Shared,
        Expression {
            call_context: None,
            kind: ExpressionKind::Index {
                base: Box::new(Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(1),
                    result: Some(record),
                    source,
                }),
                index: Box::new(inner.clone()),
                contract: Box::new(crate::body::CollectionContract {
                    primitive: language_core::sealed_intrinsics::CollectionPrimitive::ReadArray,
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    extent: None,
                }),
            },
            result: Some(record),
            source,
        },
    );
    let selector_conflict = check(&[mutable(), indexed_borrow], false).unwrap_err();
    assert_eq!(
        selector_conflict.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert!(
        selector_conflict
            .detail
            .contains("loan selector that names storage another argument lends")
    );
    // `f(fs, @mutable fs.buffer)`: the whole root contains the loan.
    assert!(check(&[root(), mutable()], true).is_err());
    // `f(fs, @mutable fs.buffer)` with `fs` an owned record: the move into
    // its own home finishes first, so the checker judges the later loan of
    // the vacated place. The loan before the move still overlaps it.
    assert!(check_with_copy(&[root(), mutable()], false, true).is_ok());
    assert!(check_with_copy(&[mutable(), root()], false, true).is_err());
    // `f(fs.buffer.length, @fs.buffer)`: reading beside a shared loan.
    assert!(check(&[inner, shared()], false).is_ok());
    // `f(fs, @fs.buffer)`: a shared reference passed whole only reads;
    // an owned record passed whole moves the lent storage.
    assert!(check(&[root(), shared()], true).is_ok());
    assert!(check(&[root(), shared()], false).is_err());
    // A nested call's loan of the owned record: shared reborrows and
    // moves nothing, mutable may change the lent storage.
    let nested = |access| Expression {
        call_context: None,
        kind: ExpressionKind::Call {
            callee: CallTarget::Machine(id),
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: Vec::new(),
            forwarded_binders: Vec::new(),
            proof_arguments: Vec::new(),
            arguments: vec![borrow(access, root())],
            designated: None,
        },
        result: Some(scalar),
        source,
    };
    // A nested call returning a scalar finishes before the outer loan forms.
    assert!(check(&[nested(ReferenceAccess::Shared), shared()], false).is_ok());
    assert!(check(&[nested(ReferenceAccess::Mutable), shared()], false).is_ok());
    let refused = check(&[shared(), nested(ReferenceAccess::Mutable)], false).unwrap_err();
    assert_eq!(
        refused.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert!(
        refused
            .detail
            .contains("argument that names storage another argument lends")
    );
    assert!(check(&[nested(ReferenceAccess::Shared), mutable()], false).is_ok());
    assert!(check(&[mutable(), nested(ReferenceAccess::Shared)], false).is_err());
}

#[test]
fn loan_rule_violations_and_interrupt_handoff_faults_are_classified() {
    use crate::body::{Borrowed, BorrowedReferent, Regions};
    use crate::source_state::expression::{
        ExpressionNode, InstalledInterruptOperationRequest, StaticMachineArgument,
        TableCallExpression,
    };
    use crate::source_state::statement::TableCall;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::SymbolNameRef;
    use terminal_check_tables::RefusalReason;

    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let target = builder
        .insert_children(
            root,
            [(SymbolKind::Machine, SymbolNameRef::Static("other"))],
        )
        .handle_at(0);
    let mut typed = crate::source_state::TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let literal = typed
        .expression_table
        .insert(ExpressionNode::String(source_text::SourceBytes::default()));
    let interrupt_request = InstalledInterruptOperationRequest {
        prepared: None,
        registrar_selection: None,
        registrar_trait: SymbolHandle::invalid(),
        registrar: StaticMachineArgument::default(),
        timer_slot: StaticMachineArgument::default(),
    };
    let call_expr = TableCallExpression {
        target_symbol: target,
        installed_interrupt_operation: Some(Box::new(interrupt_request.clone())),
        ..Default::default()
    };
    let call_expr_handle = typed
        .expression_table
        .insert(ExpressionNode::Call(Box::new(call_expr.clone())));
    let call_stmt = TableCall {
        target_symbol: target,
        installed_interrupt_operation: Some(Box::new(interrupt_request)),
        ..Default::default()
    };

    let id = MachineId::new(1).unwrap();
    let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
    let mut program = Program::new(&typed, false);

    let formal = Borrowed {
        proof_fields: Vec::new(),
        position: 0,
        access: ReferenceAccess::Mutable,
        referent: BorrowedReferent::Value,
        regions: Regions::NONE,
        home: None,
    };
    let expected = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
    ));
    let literal_err = program
        .lent_from(id, &[], literal, None, &formal, expected, false)
        .unwrap_err();
    assert_eq!(literal_err.reason, RefusalReason::Violation);
    assert!(
        literal_err
            .detail
            .contains("byte literal cannot lend mutable storage"),
        "{literal_err:?}"
    );

    let stmt_err = program
        .read_call_statement(id, &[], &call_stmt, source)
        .unwrap_err();
    assert_eq!(stmt_err.reason, RefusalReason::ForeignIdentity);
    assert!(
        stmt_err
            .detail
            .contains("installed interrupt operation targets another callable"),
        "{stmt_err:?}"
    );

    let expr_err = program
        .read_call_expression(id, &[], &call_expr, call_expr_handle, source)
        .unwrap_err();
    assert_eq!(expr_err.reason, RefusalReason::ForeignIdentity);
    assert!(
        expr_err
            .detail
            .contains("installed interrupt operation targets another callable"),
        "{expr_err:?}"
    );
}

#[test]
fn call_statements_and_expressions_classify_retired_fields_and_runtime_receivers() {
    use crate::source_state::expression::{ExpressionNode, TableCallExpression};
    use crate::source_state::machine::Machine;
    use crate::source_state::state::State;
    use crate::source_state::statement::{ReflectedFieldCallOrigin, TableCall};
    use crate::source_state::types::TypeReferenceHandle;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::SymbolNameRef;
    use terminal_check_tables::RefusalReason;

    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let decls = builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("callee")),
            (SymbolKind::Local, SymbolNameRef::Static("receiver")),
        ],
    );
    let callee = decls.handle_at(0);
    let receiver_sym = decls.handle_at(1);
    let callee_state = builder
        .insert_children(
            callee,
            [(SymbolKind::State, SymbolNameRef::Static("entry"))],
        )
        .handle_at(0);
    let mut typed = crate::source_state::TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let callee_states = typed.machine_states.insert_many([State {
        symbol: callee_state,
        ..Default::default()
    }]);
    typed.push_machine(Machine {
        symbol: callee,
        states: callee_states,
        ..Default::default()
    });
    let receiver_expr = typed.expression_table.insert(ExpressionNode::Name(
        crate::source_state::expression::TableNamePath {
            symbol: receiver_sym,
            ..Default::default()
        },
    ));

    let id = MachineId::new(1).unwrap();
    let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);

    // Retired reflected_field_origin on a call statement -> ForeignIdentity.
    let reflected_stmt = TableCall {
        target_symbol: callee,
        reflected_field_origin: Some(Box::new(ReflectedFieldCallOrigin {
            query: Default::default(),
            callback: StaticMachineArgument::default(),
        })),
        ..Default::default()
    };
    let mut program = Program::new(&typed, false);
    program.symbols = arena::IdTable::from_rows([(id, callee)]).expect("dense symbols");
    let reflected_err = program
        .read_call_statement(id, &[], &reflected_stmt, source)
        .unwrap_err();
    assert_eq!(reflected_err.reason, RefusalReason::ForeignIdentity);
    assert!(
        reflected_err
            .detail
            .contains("retired reflected field origin"),
        "{reflected_err:?}"
    );

    // Unqualified runtime receiver on a call statement -> Violation.
    let receiver_stmt = TableCall {
        target_symbol: callee,
        receiver_root_symbol: receiver_sym,
        receiver_symbol: receiver_sym,
        ..Default::default()
    };
    let stmt_receiver_err = program
        .read_call_statement(id, &[], &receiver_stmt, source)
        .unwrap_err();
    assert_eq!(stmt_receiver_err.reason, RefusalReason::Violation);
    assert!(
        stmt_receiver_err
            .detail
            .contains("receiver expressions are not supported"),
        "{stmt_receiver_err:?}"
    );

    // Retired exact_coercion_target on a call expression -> ForeignIdentity.
    let coercion_expr = TableCallExpression {
        target_symbol: callee,
        exact_coercion_target: TypeReferenceHandle::from_parts(1, 1),
        ..Default::default()
    };
    let coercion_handle = typed
        .expression_table
        .insert(ExpressionNode::Call(Box::new(coercion_expr.clone())));
    let receiver_call_expr = TableCallExpression {
        target_symbol: callee,
        receiver: receiver_expr,
        ..Default::default()
    };
    let receiver_call_handle = typed
        .expression_table
        .insert(ExpressionNode::Call(Box::new(receiver_call_expr.clone())));
    let mut program = Program::new(&typed, false);
    program.symbols = arena::IdTable::from_rows([(id, callee)]).expect("dense symbols");
    let coercion_err = program
        .read_call_expression(id, &[], &coercion_expr, coercion_handle, source)
        .unwrap_err();
    assert_eq!(coercion_err.reason, RefusalReason::ForeignIdentity);
    assert!(
        coercion_err
            .detail
            .contains("retired exact coercion target"),
        "{coercion_err:?}"
    );

    // Unqualified runtime receiver on a call expression -> Violation.
    let expr_receiver_err = program
        .read_call_expression(id, &[], &receiver_call_expr, receiver_call_handle, source)
        .unwrap_err();
    assert_eq!(expr_receiver_err.reason, RefusalReason::Violation);
    assert!(
        expr_receiver_err
            .detail
            .contains("receiver expressions are not supported"),
        "{expr_receiver_err:?}"
    );
}
