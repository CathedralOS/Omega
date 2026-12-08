use super::*;
use crate::source_state::expression::{
    TableBinaryExpression, TableCallExpression, TableCastExpression,
};
use numeric_literals::{IntegerLanding, IntegerLiteral, IntegerRadix, LandedIntegerType};
use numerics::arithmetic::ArithmeticDomain;
use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

#[test]
fn clause_term_classifies_handoffs_violations_and_unsupported_capabilities() {
    let mut builder = crate::source_symbols::SymbolTableBuilder::new();
    let owner = builder.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("check"));
    builder.insert_children(owner, crate::source_symbols::builtin_function_symbols());
    let mut typed = crate::source_state::TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let embed_symbol = typed
        .symbols
        .builtin_function_symbol(symbols::BuiltinFunction::IntegerEmbed)
        .expect("embed builtin");
    let old_symbol = typed
        .symbols
        .builtin_function_symbol(symbols::BuiltinFunction::ContentOld)
        .expect("old builtin");

    let id = MachineId::new(1).expect("valid machine id");
    let empty_scope = ClauseScope {
        slots: &[],
        values: &[],
        bound: &[],
        owner,
        result: ResultTerm::Absent("result in an entry clause"),
        subject: None,
        formal_fields: false,
        logical: None,
    };

    // ForeignIdentity: invalid expression handle, internal ClauseTerm mismatch,
    // compiler-attached conflicting flag on `embed`, and value cast without `result_type`.
    let corrupted_embed =
        typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                target_symbol: embed_symbol,
                static_machine_parameter: owner,
                ..Default::default()
            })));

    let bad_cast = typed
        .expression_table
        .insert(ExpressionNode::Cast(TableCastExpression {
            value: ExpressionHandle::invalid(),
            target_type: Default::default(),
            operand_type: Default::default(),
            recast_storage_type: Default::default(),
            result_type: Default::default(),
            target_label: Default::default(),
            domain: ArithmeticDomain::Exact,
            semantic_domain: Default::default(),
            semantic_domain_arguments: Default::default(),
            semantic_domain_symbol: SymbolHandle::invalid(),
            semantic_domain_id: Default::default(),
            form: language_core::cast_form::CastForm::Value,
        }));

    // Violation: wrong-arity `embed`, `embed` used where a carrier scalar is expected,
    // typed literal and division in mathematical integer terms, and non-Boolean predicate.
    let bad_arity_embed =
        typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                target_symbol: embed_symbol,
                ..Default::default()
            })));

    let typed_literal = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_value(7).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U64,
            domain: ArithmeticDomain::Exact,
        }),
    ));

    let zero = typed
        .expression_table
        .insert(ExpressionNode::Integer(IntegerLiteral::zero()));
    let math_div =
        typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Divide,
                policy: ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left: typed_literal,
                right: zero,
            }));

    let old_call =
        typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                target_symbol: old_symbol,
                ..Default::default()
            })));

    // Retained Unsupported: mathematical literal exceeding 128 bits.
    let huge_literal = typed.expression_table.insert(ExpressionNode::Integer(
        IntegerLiteral::from_parts(
            false,
            IntegerRadix::Decimal,
            "340282366920938463463374607431768211456",
        )
        .expect("valid huge literal"),
    ));

    let mut program = Program::new(&typed, false);

    assert_eq!(
        program
            .clause_term(
                id,
                &empty_scope,
                ExpressionHandle::invalid(),
                ClauseUse::Integer
            )
            .err()
            .expect("invalid handle")
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        ClauseTerm::Operand(0)
            .integer(id)
            .expect_err("non-integer")
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        ClauseTerm::Operand(0)
            .type_body(id)
            .expect_err("non-type")
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        program
            .clause_term(id, &empty_scope, corrupted_embed, ClauseUse::Integer)
            .err()
            .expect("corrupted embed")
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        program
            .clause_term(id, &empty_scope, bad_cast, ClauseUse::Scalar(None))
            .err()
            .expect("missing cast result_type")
            .reason,
        ForeignIdentity
    );

    assert_eq!(
        ClauseTerm::Operand(0)
            .scalar(id)
            .expect_err("non-scalar")
            .reason,
        Violation
    );
    assert_eq!(
        ClauseTerm::TypeParameter(0)
            .operand(id)
            .expect_err("non-operand")
            .reason,
        Violation
    );
    assert_eq!(
        program
            .clause_term(id, &empty_scope, bad_arity_embed, ClauseUse::Integer)
            .err()
            .expect("wrong-arity embed")
            .reason,
        Violation
    );
    assert_eq!(
        program
            .clause_term(id, &empty_scope, bad_arity_embed, ClauseUse::Scalar(None))
            .err()
            .expect("embed as carrier")
            .reason,
        Violation
    );
    assert_eq!(
        program
            .clause_term(id, &empty_scope, typed_literal, ClauseUse::Integer)
            .err()
            .expect("typed literal in math")
            .reason,
        Violation
    );
    assert_eq!(
        program
            .clause_term(id, &empty_scope, math_div, ClauseUse::Integer)
            .err()
            .expect("division in math")
            .reason,
        Violation
    );
    assert_eq!(
        program
            .clause_term(id, &empty_scope, old_call, ClauseUse::Scalar(None))
            .err()
            .expect("old without argument")
            .reason,
        Violation
    );
    assert_eq!(
        program
            .predicate_body(
                id,
                &empty_scope,
                None,
                ValueType::plain(ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Signed,
                        32,
                    )
                    .expect("i32"),
                )),
            )
            .expect_err("non-boolean predicate")
            .reason,
        Violation
    );

    assert_eq!(
        program
            .clause_term(id, &empty_scope, huge_literal, ClauseUse::Integer)
            .err()
            .expect("huge literal")
            .reason,
        Unsupported
    );
}

#[test]
fn clause_term_classifies_scalar_recast_trapping_and_result_violations() {
    use crate::source_state::expression::{
        TableAtomicExpression, TableBorrowExpression, TableNamePath, TableRangeExpression,
        TableSavedSubject,
    };
    use crate::source_state::name::Identifier;
    use language_core::atomic::{
        AtomicExpressionResultCustody, AtomicOrderingPlan, MemoryOrdering,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType};

    let mut builder = crate::source_symbols::SymbolTableBuilder::new();
    let owner = builder.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("check"));
    let children: Vec<_> = builder
        .insert_children(
            owner,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([
                    (SymbolKind::Parameter, symbols::SymbolNameRef::Static("x")),
                    (
                        SymbolKind::Domain,
                        symbols::SymbolNameRef::Static("Positive"),
                    ),
                ]),
        )
        .handles()
        .collect();
    let param = children[symbols::BUILTIN_TYPE_COUNT];
    let domain_symbol = children[symbols::BUILTIN_TYPE_COUNT + 1];
    let mut typed = crate::source_state::TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let i32_symbol = typed
        .symbols
        .builtin_atom_symbol(symbols::BuiltinTypeAtom::Integer(
            numerics::integer_carrier::FixedInteger::signed(32),
        ))
        .expect("i32 symbol");
    let i32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let trapping_i32 = ValueType::Scalar(
        i32_type,
        Qualification::of_policy(crate::body::Policy::Trapping),
    );
    let id = MachineId::new(1).expect("valid machine id");
    let val_id = ValueId::new(1).expect("valid value id");

    let mut x_members = arena::HandleSpan::empty();
    typed
        .expression_table
        .push_name_path_member(&mut x_members, Identifier::generated("x"));
    let x_name = typed
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members: x_members,
            symbol: param,
            ..Default::default()
        }));
    let one = typed
        .expression_table
        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let trapping_add =
        typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Add,
                policy: ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left: x_name,
                right: one,
            }));
    let recast = typed
        .expression_table
        .insert(ExpressionNode::Cast(TableCastExpression {
            value: x_name,
            target_type: Default::default(),
            operand_type: Default::default(),
            recast_storage_type: Default::default(),
            result_type: Default::default(),
            target_label: Default::default(),
            domain: ArithmeticDomain::Exact,
            semantic_domain: Default::default(),
            semantic_domain_arguments: Default::default(),
            semantic_domain_symbol: SymbolHandle::invalid(),
            semantic_domain_id: Default::default(),
            form: language_core::cast_form::CastForm::Recast(
                language_core::ReferenceAccess::Shared,
            ),
        }));
    let atomic = typed
        .expression_table
        .insert(ExpressionNode::Atomic(TableAtomicExpression {
            value: x_name,
            exchange_operands: None,
            result: ExpressionHandle::invalid(),
            ordering: AtomicOrderingPlan::Store(MemoryOrdering::Publish),
            result_custody: AtomicExpressionResultCustody::Scalar,
        }));
    let range = typed
        .expression_table
        .insert(ExpressionNode::Range(TableRangeExpression {
            start: one,
            end: one,
            end_inclusive: false,
        }));
    let borrow = typed
        .expression_table
        .insert(ExpressionNode::Borrow(TableBorrowExpression {
            target: x_name,
            access: language_core::ReferenceAccess::Shared,
        }));
    let saved = typed
        .expression_table
        .insert(ExpressionNode::SavedSubject(TableSavedSubject::default()));
    let mut result_members = arena::HandleSpan::empty();
    typed
        .expression_table
        .push_name_path_member(&mut result_members, Identifier::generated("result"));
    let reserved_result = typed
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath {
            members: result_members,
            reserved_result_of: owner,
            ..Default::default()
        }));

    // Constrained i32 type adding a declared domain for `scalar_domain_cast_type`.
    let i32_ref = typed.type_reference_table.insert(
        crate::source_state::types::TypeReferenceNode::Named {
            name: Identifier::generated("i32"),
            symbol: i32_symbol,
        },
    );
    let domain_id = typed.semantic_domains.intern("Positive");
    let constraint = typed.type_reference_table.insert_constraints([
        crate::source_state::types::TypeConstraintNode::Domain(
            crate::source_state::types::DomainConstraint {
                symbol: domain_symbol,
                semantic_id: domain_id,
                name: Identifier::generated("Positive"),
                ..Default::default()
            },
        ),
    ]);
    let positive_i32_ref = typed.type_reference_table.insert(
        crate::source_state::types::TypeReferenceNode::Constrained {
            base_type: i32_ref,
            constraints: constraint,
        },
    );
    typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
        symbol: domain_symbol,
        semantic_id: domain_id,
        name: Identifier::generated("Positive"),
        target_type: i32_ref,
        ..Default::default()
    });

    let slots = [crate::read::Slot {
        symbol: param,
        value_type: trapping_i32,
        assignable: false,
        homed: false,
        erased: false,
        borrowed: None,
        borrowed_regions: crate::body::Regions::default(),
    }];
    let values = [Some(val_id)];
    let absent_scope = ClauseScope {
        slots: &slots,
        values: &values,
        bound: &[],
        owner,
        result: ResultTerm::Absent("result in an entry clause"),
        subject: None,
        formal_fields: false,
        logical: None,
    };
    let rigid_scope = ClauseScope {
        result: ResultTerm::Unsupported("result of a rigid type"),
        ..absent_scope
    };

    let mut program = Program::new(&typed, false);

    // Violation: trapping-qualified arithmetic, reference recast, atomic, range, borrow,
    // non-constructed scalar in ClauseUse::Value(None), and forbidden `result`.
    for (label, expr, usage) in [
        ("trapping add", trapping_add, ClauseUse::Scalar(None)),
        ("reference recast", recast, ClauseUse::Scalar(None)),
        ("atomic", atomic, ClauseUse::Scalar(None)),
        ("range", range, ClauseUse::Scalar(None)),
        ("borrow", borrow, ClauseUse::Scalar(None)),
        ("scalar in Value(None)", one, ClauseUse::Value(None)),
        ("absent result", reserved_result, ClauseUse::Scalar(None)),
    ] {
        assert_eq!(
            program
                .clause_term(id, &absent_scope, expr, usage)
                .err()
                .unwrap_or_else(|| panic!("{label} should be rejected"))
                .reason,
            Violation,
            "{label}"
        );
    }

    // ForeignIdentity: unbound SavedSubject and non-Call under ClauseUse::Proposition.
    assert_eq!(
        program
            .clause_term(id, &absent_scope, saved, ClauseUse::Scalar(None))
            .err()
            .expect("unbound saved subject")
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        program
            .clause_term(id, &absent_scope, one, ClauseUse::Proposition)
            .err()
            .expect("non-call proposition")
            .reason,
        ForeignIdentity
    );

    // Unsupported: genuinely unserved rigid result stays Unsupported.
    assert_eq!(
        program
            .clause_term(id, &rigid_scope, reserved_result, ClauseUse::Scalar(None))
            .err()
            .expect("rigid result")
            .reason,
        Unsupported
    );

    // Violation: `scalar_domain_cast_type` adding a declared domain in a clause.
    assert_eq!(
        program
            .scalar_domain_cast_type(
                id,
                positive_i32_ref,
                ValueType::plain(i32_type),
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            )
            .expect_err("domain establishment in clause")
            .reason,
        Violation
    );

    // Violation: non-record expressions under `ClauseUse::Value(Some(record))`.
    let record_ty = ValueType::record(semantic_vocabulary::StructuralTypeId::new(1).unwrap());
    for (label, expr) in [
        ("integer for record", one),
        ("binary for record", trapping_add),
        ("borrow for record", borrow),
        ("range for record", range),
        ("atomic for record", atomic),
    ] {
        assert_eq!(
            program
                .clause_term(id, &absent_scope, expr, ClauseUse::Value(Some(record_ty)))
                .err()
                .unwrap_or_else(|| panic!("{label} should reject"))
                .reason,
            Violation,
            "{label}"
        );
    }
}
