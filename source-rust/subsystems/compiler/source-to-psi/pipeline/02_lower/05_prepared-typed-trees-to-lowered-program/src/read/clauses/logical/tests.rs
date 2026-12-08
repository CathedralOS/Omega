use super::*;
use crate::source_state::name::Identifier;
use crate::source_state::types::DomainConstraintSubject;
use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
use numerics::arithmetic::ArithmeticDomain;
use numerics::integer_carrier::FixedInteger;
use semantic_vocabulary::{IntegerSign, IntegerType, SemanticDomainId};
use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};
use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

#[test]
fn logical_scalar_type_and_inputs_classify_handoff_errors_and_violations() {
    let machine = MachineId::new(1).unwrap();
    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Parameter, SymbolNameRef::Static("x")),
            (SymbolKind::Domain, SymbolNameRef::Static("MissingDomain")),
        ]),
    );
    let handles: Vec<_> = children.handles().collect();
    let param_x = handles[symbols::BUILTIN_TYPE_COUNT];
    let missing_domain = handles[symbols::BUILTIN_TYPE_COUNT + 1];
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let u32_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
        .unwrap();
    let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: Identifier::generated("u32"),
    });
    let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);

    let mut named_constraint_span = HandleSpan::empty();
    typed.type_reference_table.push_constraint(
        &mut named_constraint_span,
        TypeConstraintNode::Named(Identifier::generated("Unknown")),
    );
    let unknown_named_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Constrained {
            base_type: u32_ref,
            constraints: named_constraint_span,
        });

    let mut wrapping_span = HandleSpan::empty();
    typed.type_reference_table.push_constraint(
        &mut wrapping_span,
        TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Wrapping),
    );
    let wrapping_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Constrained {
            base_type: u32_ref,
            constraints: wrapping_span,
        });

    let mut missing_domain_span = HandleSpan::empty();
    let missing_domain_id = typed.semantic_domains.intern("MissingDomain");
    typed.type_reference_table.push_constraint(
        &mut missing_domain_span,
        TypeConstraintNode::Domain(DomainConstraint {
            subject: DomainConstraintSubject::Declared,
            symbol: missing_domain,
            name: Identifier::generated("MissingDomain"),
            semantic_id: missing_domain_id,
            ..Default::default()
        }),
    );
    let missing_domain_ref =
        typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: u32_ref,
                constraints: missing_domain_span,
            });

    // scalar_type: positive twin, invalid handle (ForeignIdentity), non-scalar (Unsupported).
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    assert_eq!(
        scalar_type(
            &typed,
            machine,
            u32_ref,
            MathematicalAddressContext::Ordinary
        ),
        Ok(u32_scalar)
    );
    assert_eq!(
        scalar_type(
            &typed,
            machine,
            TypeReferenceHandle::invalid(),
            MathematicalAddressContext::Ordinary,
        )
        .unwrap_err()
        .reason,
        ForeignIdentity
    );
    assert_eq!(
        scalar_type(
            &typed,
            machine,
            unit_ref,
            MathematicalAddressContext::Ordinary
        )
        .unwrap_err()
        .reason,
        Unsupported
    );

    let make_param = |symbol, type_reference| StateParameter {
        symbol,
        name: Identifier::generated("x"),
        type_reference,
        is_const: false,
        is_mutable: false,
        relevance: language_core::BindingRelevance::Relevant,
    };

    // Inputs::prepare: positive twin, arity mismatch (ForeignIdentity), duplicate formal (ForeignIdentity).
    let valid_params = [make_param(param_x, u32_ref)];
    let dup_params = [make_param(param_x, u32_ref), make_param(param_x, u32_ref)];
    let mut member_arena = Arena::new();
    let prepared = Inputs::prepare(
        &typed,
        machine,
        arena::RootRows::from_slice(&valid_params),
        &[0],
        None,
        &mut member_arena,
    )
    .ok()
    .unwrap();
    let scope = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &prepared,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Ordinary,
        expanding: &[],
        machine,
        observation: ContentPlaceVersion::Entry,
        atoms: &[],
    };
    assert_eq!(
        scope.symbol_input(param_x),
        Ok(Some((ValueId::new(1).unwrap(), u32_scalar)))
    );

    assert_eq!(
        Inputs::prepare(
            &typed,
            machine,
            arena::RootRows::from_slice(&valid_params),
            &[],
            None,
            &mut member_arena,
        )
        .err()
        .unwrap()
        .reason,
        ForeignIdentity
    );
    assert_eq!(
        Inputs::prepare(
            &typed,
            machine,
            arena::RootRows::from_slice(&dup_params),
            &[0, 1],
            None,
            &mut member_arena,
        )
        .err()
        .unwrap()
        .reason,
        ForeignIdentity
    );

    // Inputs::input_type: valid wrapping policy on fixed-width u32 succeeds, while
    // invalid handle (ForeignIdentity), unknown named constraint (Violation), and
    // missing prepared domain declaration (ForeignIdentity) fail with their exact reasons.
    let subject = SymbolPath {
        root: param_x,
        members: HandleSpan::empty(),
    };
    let mut wrap_inputs = Inputs::default();
    assert_eq!(
        wrap_inputs.input_type(
            &typed,
            machine,
            wrapping_ref,
            subject,
            0,
            None,
            None,
            &mut member_arena,
            &mut Vec::new(),
        ),
        Ok(None)
    );
    assert_eq!(wrap_inputs.leaves.len(), 1);
    assert_eq!(wrap_inputs.leaves[0].scalar, u32_scalar);
    for (reference, expected) in [
        (TypeReferenceHandle::invalid(), ForeignIdentity),
        (unknown_named_ref, Violation),
        (missing_domain_ref, ForeignIdentity),
    ] {
        let mut inputs = Inputs::default();
        let refusal = inputs
            .input_type(
                &typed,
                machine,
                reference,
                subject,
                0,
                None,
                None,
                &mut member_arena,
                &mut Vec::new(),
            )
            .unwrap_err();
        assert_eq!(refusal.reason, expected);
    }

    // LogicalScope::signature: missing nominal atom correspondence reports ForeignIdentity.
    let mut with_nominal = Inputs::default();
    with_nominal.memberships.push(Membership {
        nominal: true,
        key: NominalKey {
            formal: 0,
            fields: Vec::new(),
            domain: missing_domain,
            application: SemanticDomainId::NULL,
        },
        domain: DomainConstraint {
            subject: DomainConstraintSubject::Declared,
            symbol: missing_domain,
            name: Identifier::generated("MissingDomain"),
            semantic_id: SemanticDomainId::NULL,
            ..Default::default()
        },
        subject,
        mutable_reference: false,
    });
    let mut program = Program::new(&typed, false);
    let missing_atom = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &with_nominal,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Ordinary,
        expanding: &[],
        machine,
        observation: ContentPlaceVersion::Entry,
        atoms: &[],
    }
    .signature(&mut program, root, &[])
    .err()
    .unwrap();
    assert_eq!(missing_atom.reason, ForeignIdentity);
}

#[test]
fn logical_address_model_and_carrier_handoffs_classify_foreign_identity_vs_unsupported() {
    let machine = MachineId::new(1).unwrap();
    let valid_model = CallableAddressModel {
        target: "test".to_owned(),
        carrier: semantic_vocabulary::ClosedIntegerType::address(64).unwrap(),
        semantics_version: 1,
        commitment: [1; 32],
    };
    let malformed_model = CallableAddressModel {
        semantics_version: 0,
        ..valid_model.clone()
    };
    assert_eq!(
        MathematicalAddressContext::Binding(Some(&valid_model)).carrier(machine),
        Ok(valid_model.carrier)
    );
    assert_eq!(
        MathematicalAddressContext::Binding(Some(&malformed_model))
            .carrier(machine)
            .unwrap_err()
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        MathematicalAddressContext::Binding(None)
            .carrier(machine)
            .unwrap_err()
            .reason,
        Unsupported
    );

    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let mut children = builder
        .insert_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("MissingData")),
                (SymbolKind::TypeAlias, SymbolNameRef::Static("Alias")),
                (SymbolKind::Machine, SymbolNameRef::Static("NotAType")),
                (SymbolKind::Parameter, SymbolNameRef::Static("p")),
            ],
        )
        .handles();
    let missing_data = children.next().unwrap();
    let alias_sym = children.next().unwrap();
    let machine_sym = children.next().unwrap();
    let param_p = children.next().unwrap();

    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let data_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: missing_data,
        name: Identifier::generated("MissingData"),
    });
    let alias_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: alias_sym,
        name: Identifier::generated("Alias"),
    });
    let machine_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: machine_sym,
        name: Identifier::generated("NotAType"),
    });

    // `scalar_type`: non-builtin Data stays Unsupported; non-type Machine reports ForeignIdentity.
    assert_eq!(
        scalar_type(
            &typed,
            machine,
            data_ref,
            MathematicalAddressContext::Ordinary
        )
        .unwrap_err()
        .reason,
        Unsupported
    );
    assert_eq!(
        scalar_type(
            &typed,
            machine,
            machine_ref,
            MathematicalAddressContext::Ordinary
        )
        .unwrap_err()
        .reason,
        ForeignIdentity
    );

    // `Inputs::input_type`: TypeAlias stays Unsupported; Data missing its DataDefinition reports ForeignIdentity.
    let subject = SymbolPath {
        root: param_p,
        members: HandleSpan::empty(),
    };
    let mut member_arena = Arena::new();
    for (reference, expected) in [(alias_ref, Unsupported), (data_ref, ForeignIdentity)] {
        let mut inputs = Inputs::default();
        let refusal = inputs
            .input_type(
                &typed,
                machine,
                reference,
                subject,
                0,
                None,
                None,
                &mut member_arena,
                &mut Vec::new(),
            )
            .unwrap_err();
        assert_eq!(refusal.reason, expected);
    }

    // `Inputs::membership_clause`: invalid expression handle reports ForeignIdentity.
    let inputs = Inputs::default();
    let logical = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &inputs,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Ordinary,
        expanding: &[],
        machine,
        observation: ContentPlaceVersion::Entry,
        atoms: &[],
    };
    let scope = ClauseScope {
        slots: &[],
        values: &[],
        bound: &[],
        owner: root,
        result: ResultTerm::Absent("unused"),
        subject: None,
        formal_fields: false,
        logical: Some(logical),
    };
    let mut program = Program::new(&typed, false);
    let bad_fact = ProofMembershipFact {
        value: ExpressionHandle::invalid(),
        ..ProofMembershipFact::default()
    };
    assert_eq!(
        logical
            .membership_clause(&mut program, &scope, &bad_fact)
            .unwrap_err()
            .reason,
        ForeignIdentity
    );

    // Write-only logical inputs have no readable entry snapshot and report Violation.
    let write_only_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: data_ref,
            access: language_core::ReferenceAccess::WriteOnly,
            lifetime: None,
        });
    let mut write_inputs = Inputs::default();
    assert_eq!(
        write_inputs
            .input_type(
                &typed,
                machine,
                write_only_ref,
                subject,
                0,
                None,
                None,
                &mut member_arena,
                &mut Vec::new(),
            )
            .unwrap_err()
            .reason,
        terminal_check_tables::RefusalReason::Violation
    );
}

#[test]
fn logical_arithmetic_policies_and_type_aliases_accept_valid_and_reject_invalid() {
    let machine = MachineId::new(1).unwrap();
    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Parameter, SymbolNameRef::Static("x")),
            (SymbolKind::TypeAlias, SymbolNameRef::Static("Count")),
            (SymbolKind::TypeAlias, SymbolNameRef::Static("Loop")),
        ]),
    );
    let handles: Vec<_> = children.handles().collect();
    let param_x = handles[symbols::BUILTIN_TYPE_COUNT];
    let count_alias = handles[symbols::BUILTIN_TYPE_COUNT + 1];
    let loop_alias = handles[symbols::BUILTIN_TYPE_COUNT + 2];
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let u32_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
        .unwrap();
    let bool_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Bool)
        .unwrap();
    let uint_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::UInt)
        .unwrap();
    let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: Identifier::generated("u32"),
    });
    let bool_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: bool_symbol,
        name: Identifier::generated("bool"),
    });
    let uint_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: uint_symbol,
        name: Identifier::generated("u"),
    });
    let count_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: count_alias,
        name: Identifier::generated("Count"),
    });
    let loop_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: loop_alias,
        name: Identifier::generated("Loop"),
    });
    typed.push_type_alias_definition(crate::source_state::type_aliases::TypeAliasDefinition {
        symbol: count_alias,
        name: Identifier::generated("Count"),
        expansion: u32_ref,
        ..Default::default()
    });
    typed.push_type_alias_definition(crate::source_state::type_aliases::TypeAliasDefinition {
        symbol: loop_alias,
        name: Identifier::generated("Loop"),
        expansion: loop_ref,
        ..Default::default()
    });

    let constrain =
        |typed: &mut TypedTrees, base: TypeReferenceHandle, policies: &[ArithmeticDomain]| {
            let mut span = HandleSpan::empty();
            for &policy in policies {
                typed
                    .type_reference_table
                    .push_constraint(&mut span, TypeConstraintNode::ArithmeticDomain(policy));
            }
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: base,
                    constraints: span,
                })
        };
    let wrap_u32 = constrain(&mut typed, u32_ref, &[ArithmeticDomain::Wrapping]);
    let wrap_count = constrain(&mut typed, count_ref, &[ArithmeticDomain::Saturating]);
    let exact_u32 = constrain(&mut typed, u32_ref, &[ArithmeticDomain::Exact]);
    let dup_policy = constrain(
        &mut typed,
        u32_ref,
        &[ArithmeticDomain::Wrapping, ArithmeticDomain::Saturating],
    );
    let wrap_bool = constrain(&mut typed, bool_ref, &[ArithmeticDomain::Wrapping]);
    let wrap_uint = constrain(&mut typed, uint_ref, &[ArithmeticDomain::Trapping]);

    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    // Positive twins: valid policies and non-parameterized alias expand cleanly in scalar_type,
    // input_type, and add_domain_carrier.
    for valid in [wrap_u32, wrap_count, exact_u32, count_ref] {
        assert_eq!(
            scalar_type(&typed, machine, valid, MathematicalAddressContext::Ordinary),
            Ok(u32_scalar)
        );
        let mut inputs = Inputs::default();
        let mut members = Arena::new();
        let subject = SymbolPath {
            root: param_x,
            members: HandleSpan::empty(),
        };
        assert_eq!(
            inputs.input_type(
                &typed,
                machine,
                valid,
                subject,
                0,
                None,
                None,
                &mut members,
                &mut Vec::new(),
            ),
            Ok(None)
        );
        assert_eq!(inputs.leaves.len(), 1);
        assert_eq!(inputs.leaves[0].scalar, u32_scalar);
        assert_eq!(
            inputs.add_domain_carrier(
                &typed,
                machine,
                valid,
                subject,
                0,
                None,
                &mut members,
                &mut Vec::new(),
                &mut Vec::new(),
            ),
            Ok(())
        );
    }

    // Negative twins: duplicate policy, non-integer policy, unbounded-integer policy, and
    // cyclic type alias all reject with Violation (not Unsupported).
    for invalid in [dup_policy, wrap_bool, wrap_uint, loop_ref] {
        assert_eq!(
            scalar_type(
                &typed,
                machine,
                invalid,
                MathematicalAddressContext::Ordinary
            )
            .unwrap_err()
            .reason,
            Violation
        );
        let mut inputs = Inputs::default();
        let mut members = Arena::new();
        let subject = SymbolPath {
            root: param_x,
            members: HandleSpan::empty(),
        };
        assert_eq!(
            inputs
                .input_type(
                    &typed,
                    machine,
                    invalid,
                    subject,
                    0,
                    None,
                    None,
                    &mut members,
                    &mut Vec::new(),
                )
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            inputs
                .add_domain_carrier(
                    &typed,
                    machine,
                    invalid,
                    subject,
                    0,
                    None,
                    &mut members,
                    &mut Vec::new(),
                    &mut Vec::new(),
                )
                .unwrap_err()
                .reason,
            Violation
        );
    }
}

#[test]
fn logical_reference_observations_unit_and_lifetime_records_follow_mutability() {
    let machine = MachineId::new(1).unwrap();
    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Parameter, SymbolNameRef::Static("shared")),
            (SymbolKind::Parameter, SymbolNameRef::Static("mutable")),
            (SymbolKind::Parameter, SymbolNameRef::Static("unit_arg")),
            (SymbolKind::Parameter, SymbolNameRef::Static("view_arg")),
            (SymbolKind::Data, SymbolNameRef::Static("BorrowedSlice")),
            (SymbolKind::Field, SymbolNameRef::Static("len")),
            (SymbolKind::Field, SymbolNameRef::Static("bytes")),
        ]),
    );
    let handles: Vec<_> = children.handles().collect();
    let p_shared = handles[symbols::BUILTIN_TYPE_COUNT];
    let p_mutable = handles[symbols::BUILTIN_TYPE_COUNT + 1];
    let p_unit = handles[symbols::BUILTIN_TYPE_COUNT + 2];
    let p_view = handles[symbols::BUILTIN_TYPE_COUNT + 3];
    let data_sym = handles[symbols::BUILTIN_TYPE_COUNT + 4];
    let field_len = handles[symbols::BUILTIN_TYPE_COUNT + 5];
    let field_bytes = handles[symbols::BUILTIN_TYPE_COUNT + 6];
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let u32_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
        .unwrap();
    let u8_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(8)))
        .unwrap();
    let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: Identifier::generated("u32"),
    });
    let u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u8_symbol,
        name: Identifier::generated("u8"),
    });
    let shared_u32 = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: u32_ref,
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });
    let mut_u32 = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: u32_ref,
            access: language_core::ReferenceAccess::Mutable,
            lifetime: None,
        });
    let write_u32 = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: u32_ref,
            access: language_core::ReferenceAccess::WriteOnly,
            lifetime: None,
        });
    let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
    let byte_slice = typed.type_reference_table.insert(TypeReferenceNode::Slice {
        element_type: u8_ref,
    });
    let shared_slice = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: byte_slice,
            access: language_core::ReferenceAccess::Shared,
            lifetime: Some(Identifier::generated("a")),
        });
    let data_members = typed.data_members.insert_many([
        DataMember::Field(crate::source_state::data::DataField {
            symbol: field_len,
            name: Identifier::generated("len"),
            type_reference: u32_ref,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        }),
        DataMember::Field(crate::source_state::data::DataField {
            symbol: field_bytes,
            name: Identifier::generated("bytes"),
            type_reference: shared_slice,
            relevance: language_core::BindingRelevance::Relevant,
            ..Default::default()
        }),
    ]);
    typed.push_data_definition(crate::source_state::data::DataDefinition {
        symbol: data_sym,
        name: Identifier::generated("BorrowedSlice"),
        lifetime_parameters: vec![Identifier::generated("a")],
        members: data_members,
        supply_mode: language_core::DataSupplyMode::CheckedShape,
        ..Default::default()
    });
    let view_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: data_sym,
        name: Identifier::generated("BorrowedSlice"),
    });

    let make_param = |symbol, name, type_reference| StateParameter {
        symbol,
        name: Identifier::generated(name),
        type_reference,
        is_const: false,
        is_mutable: false,
        relevance: language_core::BindingRelevance::Relevant,
    };
    let params = [
        make_param(p_shared, "shared", shared_u32),
        make_param(p_mutable, "mutable", mut_u32),
        make_param(p_unit, "unit_arg", unit_ref),
        make_param(p_view, "view_arg", view_ref),
    ];
    let mut member_arena = Arena::new();
    let prepared = match Inputs::prepare(
        &typed,
        machine,
        arena::RootRows::from_slice(&params),
        &[0, 1, 2, 3],
        None,
        &mut member_arena,
    ) {
        Ok(prepared) => prepared,
        Err(err) => panic!(
            "shared, mutable, unit, and lifetime-parameterized record inputs prepare cleanly: {err:?}"
        ),
    };
    assert_eq!(prepared.leaves.len(), 3);

    let name_expr = |typed: &mut TypedTrees, symbol| {
        typed.expression_table.insert(ExpressionNode::Name(
            crate::source_state::expression::TableNamePath {
                symbol,
                ..Default::default()
            },
        ))
    };
    let shared_expr = name_expr(&mut typed, p_shared);
    let mutable_expr = name_expr(&mut typed, p_mutable);

    let entry_scope = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &prepared,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Ordinary,
        expanding: &[],
        machine,
        observation: ContentPlaceVersion::Entry,
        atoms: &[],
    };
    let exit_scope = entry_scope.normal_return();
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());

    // Shared borrow: readable at entry, under `old(...)`, and at normal return.
    assert_eq!(
        entry_scope.input(&typed, shared_expr, false),
        Ok(Some((ValueId::new(1).unwrap(), u32_scalar)))
    );
    assert_eq!(
        exit_scope.input(&typed, shared_expr, true),
        Ok(Some((ValueId::new(1).unwrap(), u32_scalar)))
    );
    assert_eq!(
        exit_scope.input(&typed, shared_expr, false),
        Ok(Some((ValueId::new(1).unwrap(), u32_scalar)))
    );

    // Exclusive borrow: readable at entry and under `old(...)`, but normal-return post-state
    // still refuses as Unsupported rather than equating post-state with entry.
    assert_eq!(
        entry_scope.input(&typed, mutable_expr, false),
        Ok(Some((ValueId::new(2).unwrap(), u32_scalar)))
    );
    assert_eq!(
        exit_scope.input(&typed, mutable_expr, true),
        Ok(Some((ValueId::new(2).unwrap(), u32_scalar)))
    );
    assert_eq!(
        exit_scope
            .input(&typed, mutable_expr, false)
            .unwrap_err()
            .reason,
        Unsupported
    );

    // Domain carriers accept Unit and Exclusive references, and reject WriteOnly with Violation.
    let mut carrier_inputs = Inputs::default();
    let subject = SymbolPath {
        root: p_unit,
        members: HandleSpan::empty(),
    };
    assert_eq!(
        carrier_inputs.add_domain_carrier(
            &typed,
            machine,
            unit_ref,
            subject,
            0,
            None,
            &mut member_arena,
            &mut Vec::new(),
            &mut Vec::new(),
        ),
        Ok(())
    );
    assert_eq!(
        carrier_inputs.add_domain_carrier(
            &typed,
            machine,
            mut_u32,
            subject,
            0,
            None,
            &mut member_arena,
            &mut Vec::new(),
            &mut Vec::new(),
        ),
        Ok(())
    );
    assert_eq!(
        carrier_inputs
            .add_domain_carrier(
                &typed,
                machine,
                write_u32,
                subject,
                0,
                None,
                &mut member_arena,
                &mut Vec::new(),
                &mut Vec::new(),
            )
            .unwrap_err()
            .reason,
        Violation
    );
}

#[test]
fn logical_contract_binding_and_clause_level_memberships_judge_unrestricted_and_nominal() {
    let machine = MachineId::new(1).unwrap();
    let mut builder = SymbolTableBuilder::default();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Parameter, SymbolNameRef::Static("x")),
            (SymbolKind::Parameter, SymbolNameRef::Static("m")),
            (SymbolKind::Domain, SymbolNameRef::Static("NonEmpty")),
            (SymbolKind::Parameter, SymbolNameRef::Static("self")),
            (SymbolKind::Domain, SymbolNameRef::Static("Secret")),
            (SymbolKind::Parameter, SymbolNameRef::Static("self")),
        ]),
    );
    let handles: Vec<_> = children.handles().collect();
    let param_x = handles[symbols::BUILTIN_TYPE_COUNT];
    let param_m = handles[symbols::BUILTIN_TYPE_COUNT + 1];
    let non_empty_domain = handles[symbols::BUILTIN_TYPE_COUNT + 2];
    let non_empty_self = handles[symbols::BUILTIN_TYPE_COUNT + 3];
    let secret_domain = handles[symbols::BUILTIN_TYPE_COUNT + 4];
    let secret_self = handles[symbols::BUILTIN_TYPE_COUNT + 5];
    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let u32_symbol = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
        .unwrap();
    let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: Identifier::generated("u32"),
    });
    let shared_u32 = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: u32_ref,
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });
    let mut_u32 = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: u32_ref,
            access: language_core::ReferenceAccess::Mutable,
            lifetime: None,
        });

    // Unrestricted domain `NonEmpty` (no predicate facts -> expands cleanly to Truth)
    // and nominal domain `Secret` (`Issuance::Only` -> requires a matching nominal atom).
    let non_empty_id = typed.semantic_domains.intern("NonEmpty");
    typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
        symbol: non_empty_domain,
        name: Identifier::generated("NonEmpty"),
        subject_name: Identifier::generated("self"),
        subject_symbol: non_empty_self,
        target_type: u32_ref,
        semantic_id: non_empty_id,
        ..Default::default()
    });
    let secret_id = typed.semantic_domains.intern("Secret");
    let secret_schema =
        crate::source_state::reflection::construction::construct_semantic_schema_graph_for_type(
            &typed,
            u32_ref,
            crate::source_state::reflection::construction::SchemaQuery::Closed(
                schema_reflection::SchemaQueryAuthority::OwningScope {
                    requester_identity: "test".to_owned(),
                },
            ),
        )
        .unwrap();
    typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
        symbol: secret_domain,
        name: Identifier::generated("Secret"),
        subject_name: Identifier::generated("self"),
        subject_symbol: secret_self,
        target_type: u32_ref,
        semantic_id: secret_id,
        access_policy: Some(crate::source_state::domain::DomainAccessPolicy {
            selection: Default::default(),
            source_span: Default::default(),
            plan: crate::source_state::domain::AccessPlanJudgment::Checked(
                crate::source_state::domain::CheckedDomainAccessPlan {
                    plan_machine: root,
                    normalized: access_admission::AccessPlan {
                        schema: secret_schema,
                        issuance: Some(Vec::new()),
                        readers: Vec::new(),
                        writers: Vec::new(),
                        observations: Vec::new(),
                        reach: Default::default(),
                    },
                    issuance: crate::source_state::domain::CheckedIssuance::Only(Vec::new()),
                },
            ),
        }),
        ..Default::default()
    });

    let make_param = |symbol, name, type_reference| StateParameter {
        symbol,
        name: Identifier::generated(name),
        type_reference,
        is_const: false,
        is_mutable: false,
        relevance: language_core::BindingRelevance::Relevant,
    };
    let params = [
        make_param(param_x, "x", shared_u32),
        make_param(param_m, "m", mut_u32),
    ];
    let mut member_arena = Arena::new();
    let prepared = Inputs::prepare(
        &typed,
        machine,
        arena::RootRows::from_slice(&params),
        &[0, 1],
        None,
        &mut member_arena,
    )
    .ok()
    .unwrap();

    let name_expr = |typed: &mut TypedTrees, symbol| {
        typed.expression_table.insert(ExpressionNode::Name(
            crate::source_state::expression::TableNamePath {
                symbol,
                ..Default::default()
            },
        ))
    };
    let x_expr = name_expr(&mut typed, param_x);
    let m_expr = name_expr(&mut typed, param_m);
    let x_non_empty = ProofMembershipFact {
        value: x_expr,
        domain_symbol: non_empty_domain,
        semantic_domain: non_empty_id,
        ..Default::default()
    };
    let m_non_empty = ProofMembershipFact {
        value: m_expr,
        domain_symbol: non_empty_domain,
        semantic_domain: non_empty_id,
        ..Default::default()
    };
    let x_secret = ProofMembershipFact {
        value: x_expr,
        domain_symbol: secret_domain,
        semantic_domain: secret_id,
        ..Default::default()
    };
    let mut secret_facts = HandleSpan::empty();
    typed
        .proof_facts
        .append_to_span(&mut secret_facts, ProofFact::Membership(x_secret));
    let secret_contract = crate::source_state::signature::SignatureContract {
        kind: SignatureContractKind::Requires,
        keyword_source_span: Default::default(),
        binding: None,
        facts: secret_facts,
    };
    let unexpected_binding_contract = crate::source_state::signature::SignatureContract {
        kind: SignatureContractKind::Requires,
        keyword_source_span: Default::default(),
        binding: Some(Identifier::generated("r")),
        facts: HandleSpan::empty(),
    };

    // Unexpected contract result binding reports ForeignIdentity, not Unsupported.
    let mut program = Program::new(&typed, false);
    let logical_no_atoms = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &prepared,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Ordinary,
        expanding: &[],
        machine,
        observation: ContentPlaceVersion::Entry,
        atoms: &[],
    };
    assert_eq!(
        logical_no_atoms
            .signature(&mut program, root, &[&unexpected_binding_contract])
            .err()
            .unwrap()
            .reason,
        ForeignIdentity
    );

    // Clause-level unrestricted membership expands cleanly on entry and on shared-borrow exit,
    // while refusing on exclusive-borrow exit.
    let scope = ClauseScope {
        slots: &[],
        values: &[],
        bound: &[],
        owner: root,
        result: ResultTerm::Absent("unused"),
        subject: None,
        formal_fields: false,
        logical: Some(logical_no_atoms),
    };
    assert_eq!(
        logical_no_atoms
            .membership_clause(&mut program, &scope, &x_non_empty)
            .unwrap()
            .0,
        Proposition::Truth
    );
    let exit_logical = logical_no_atoms.normal_return();
    let exit_scope = ClauseScope {
        logical: Some(exit_logical),
        ..scope
    };
    assert_eq!(
        exit_logical
            .membership_clause(&mut program, &exit_scope, &x_non_empty)
            .unwrap()
            .0,
        Proposition::Truth
    );
    assert_eq!(
        exit_logical
            .membership_clause(&mut program, &exit_scope, &m_non_empty)
            .unwrap_err()
            .reason,
        Unsupported
    );

    // Clause-level nominal membership collects its shared atom and resolves to Atom(1);
    // omitting it from `atoms` reports ForeignIdentity.
    let mut atoms = Vec::new();
    collect_nominal_contract_keys(
        &typed,
        &prepared,
        &member_arena,
        &[&secret_contract],
        &mut atoms,
    );
    assert_eq!(atoms.len(), 1);
    let logical_with_atoms = LogicalScope {
        atoms: &atoms,
        ..logical_no_atoms
    };
    let scope_with_atoms = ClauseScope {
        logical: Some(logical_with_atoms),
        ..scope
    };
    assert_eq!(
        logical_with_atoms
            .membership_clause(&mut program, &scope_with_atoms, &x_secret)
            .unwrap()
            .0,
        Proposition::Atom(PropositionId::new(1).unwrap())
    );
    assert_eq!(
        logical_no_atoms
            .membership_clause(&mut program, &scope, &x_secret)
            .unwrap_err()
            .reason,
        ForeignIdentity
    );
}

#[test]
fn logical_inputs_support_mutable_slices_and_fixed_arrays_and_reject_invalid_shapes() {
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::domain::DomainDefinition;
    use crate::source_state::name::Identifier;
    use crate::source_state::types::DomainConstraintSubject;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let builtins = builtin_type_symbols();
    let base = builtins.len();
    let children = builder.insert_children(
        root,
        builtins.into_iter().chain([
            (SymbolKind::Parameter, SymbolNameRef::Static("mut_slice")),
            (SymbolKind::Parameter, SymbolNameRef::Static("fixed_arr")),
            (SymbolKind::Parameter, SymbolNameRef::Static("mut_arr")),
            (SymbolKind::Parameter, SymbolNameRef::Static("bare_slice")),
            (SymbolKind::Parameter, SymbolNameRef::Static("bad_trait")),
            (SymbolKind::Parameter, SymbolNameRef::Static("bad_const")),
            (SymbolKind::Parameter, SymbolNameRef::Static("bad_applied")),
            (SymbolKind::Trait, SymbolNameRef::Static("ServiceBoundary")),
            (SymbolKind::Domain, SymbolNameRef::Static("ArrDomain")),
            (SymbolKind::Parameter, SymbolNameRef::Static("arr_self")),
            (SymbolKind::Domain, SymbolNameRef::Static("BareSliceDomain")),
            (SymbolKind::Parameter, SymbolNameRef::Static("slice_self")),
            (SymbolKind::Domain, SymbolNameRef::Static("UnappliedDomain")),
            (
                SymbolKind::Parameter,
                SymbolNameRef::Static("unapplied_self"),
            ),
            (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
        ]),
    );
    let p_mut_slice = children.handle_at(base as u32);
    let p_fixed_arr = children.handle_at(base as u32 + 1);
    let p_mut_arr = children.handle_at(base as u32 + 2);
    let p_bare_slice = children.handle_at(base as u32 + 3);
    let p_bad_trait = children.handle_at(base as u32 + 4);
    let p_bad_const = children.handle_at(base as u32 + 5);
    let p_bad_applied = children.handle_at(base as u32 + 6);
    let trait_sym = children.handle_at(base as u32 + 7);
    let arr_domain_sym = children.handle_at(base as u32 + 8);
    let arr_self_sym = children.handle_at(base as u32 + 9);
    let bare_slice_domain_sym = children.handle_at(base as u32 + 10);
    let slice_self_sym = children.handle_at(base as u32 + 11);
    let unapplied_domain_sym = children.handle_at(base as u32 + 12);
    let unapplied_self_sym = children.handle_at(base as u32 + 13);
    let type_t_sym = children.handle_at(base as u32 + 14);

    let mut typed = TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let u8_sym = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(
            numerics::integer_carrier::FixedInteger::unsigned(8),
        ))
        .unwrap();
    let u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u8_sym,
        name: Identifier::generated("u8"),
    });
    let slice_u8 = typed.type_reference_table.insert(TypeReferenceNode::Slice {
        element_type: u8_ref,
    });
    let mut_slice_u8 = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: slice_u8,
            access: language_core::ReferenceAccess::Mutable,
            lifetime: None,
        });
    let len_expr = typed.expression_table.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(4),
    ));
    let fixed_arr_u8 = typed
        .type_reference_table
        .insert(TypeReferenceNode::FixedArray {
            element_type: u8_ref,
            length: crate::source_state::types::FixedArrayLength::Literal(4),
        });
    let mut_arr_u8 = typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: fixed_arr_u8,
            access: language_core::ReferenceAccess::Mutable,
            lifetime: None,
        });
    let trait_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: trait_sym,
        name: Identifier::generated("ServiceBoundary"),
    });
    let const_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::ConstExpression(len_expr));

    // Domain over a fixed array carrier (`[u8; 4]`) succeeds.
    let arr_domain_id = typed.semantic_domains.intern("ArrDomain");
    typed.push_domain_definition(DomainDefinition {
        symbol: arr_domain_sym,
        name: Identifier::generated("ArrDomain"),
        subject_name: Identifier::generated("self"),
        subject_symbol: arr_self_sym,
        target_type: fixed_arr_u8,
        semantic_id: arr_domain_id,
        ..Default::default()
    });
    let arr_constraint =
        typed
            .type_reference_table
            .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                subject: DomainConstraintSubject::Declared,
                symbol: arr_domain_sym,
                name: Identifier::generated("ArrDomain"),
                semantic_id: arr_domain_id,
                ..Default::default()
            })]);
    let constrained_fixed_arr =
        typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: fixed_arr_u8,
                constraints: arr_constraint,
            });

    // Domain over a bare unborrowed slice rejects as Violation.
    let bare_slice_domain_id = typed.semantic_domains.intern("BareSliceDomain");
    typed.push_domain_definition(DomainDefinition {
        symbol: bare_slice_domain_sym,
        name: Identifier::generated("BareSliceDomain"),
        subject_name: Identifier::generated("self"),
        subject_symbol: slice_self_sym,
        target_type: slice_u8,
        semantic_id: bare_slice_domain_id,
        ..Default::default()
    });
    let bare_slice_constraint =
        typed
            .type_reference_table
            .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                subject: DomainConstraintSubject::Declared,
                symbol: bare_slice_domain_sym,
                name: Identifier::generated("BareSliceDomain"),
                semantic_id: bare_slice_domain_id,
                ..Default::default()
            })]);
    let constrained_mut_slice_bad_carrier =
        typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: u8_ref,
                constraints: bare_slice_constraint,
            });

    // Prepared applied domain whose theory still holds unapplied type_parameters -> ForeignIdentity.
    let unapplied_domain_id = typed.semantic_domains.intern("UnappliedDomain");
    let type_t_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: type_t_sym,
        name: Identifier::generated("T"),
    });
    let type_params = typed.data_type_parameters.insert_many([TypeParameter {
        symbol: type_t_sym,
        name: Identifier::generated("T"),
        kind: TypeParameterKind::Type,
        bounds: Default::default(),
    }]);
    let unapplied_def = DomainDefinition {
        symbol: unapplied_domain_sym,
        name: Identifier::generated("UnappliedDomain"),
        subject_name: Identifier::generated("self"),
        subject_symbol: unapplied_self_sym,
        type_parameters: type_params,
        target_type: type_t_ref,
        semantic_id: unapplied_domain_id,
        ..Default::default()
    };
    typed.push_domain_definition(unapplied_def.clone());
    let applied_id = typed
        .retain_domain_application(unapplied_domain_sym, u8_ref, &[])
        .expect("closed domain application");
    typed.applied_domain_applications.set_theory(
        0,
        Ok(DomainDefinition {
            semantic_id: applied_id,
            ..unapplied_def
        }),
    );
    let unapplied_constraint =
        typed
            .type_reference_table
            .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                subject: DomainConstraintSubject::Declared,
                symbol: unapplied_domain_sym,
                name: Identifier::generated("UnappliedDomain"),
                semantic_id: applied_id,
                ..Default::default()
            })]);
    let constrained_unapplied =
        typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: u8_ref,
                constraints: unapplied_constraint,
            });

    let machine = MachineId::new(1).unwrap();
    let make_param = |symbol, name, type_reference| StateParameter {
        symbol,
        name: Identifier::generated(name),
        type_reference,
        is_const: false,
        is_mutable: false,
        relevance: language_core::BindingRelevance::Relevant,
    };

    // Positive: `@mutable [u8]`, `[u8; 4] in ArrDomain`, and `@mutable [u8; 4]` prepare cleanly.
    let valid_params = [
        make_param(p_mut_slice, "mut_slice", mut_slice_u8),
        make_param(p_fixed_arr, "fixed_arr", constrained_fixed_arr),
        make_param(p_mut_arr, "mut_arr", mut_arr_u8),
    ];
    let mut member_arena = Arena::new();
    let Ok(prepared) = Inputs::prepare(
        &typed,
        machine,
        arena::RootRows::from_slice(&valid_params),
        &[0, 1, 2],
        None,
        &mut member_arena,
    ) else {
        panic!("@mutable slice and fixed-array inputs must prepare cleanly");
    };
    assert_eq!(prepared.parameter_mutable, vec![true, false, true]);

    // Negative: bare unborrowed slice input, trait symbol, const expression, and bare slice
    // domain carrier all reject with Violation.
    for (sym, name, ty_ref) in [
        (p_bare_slice, "bare_slice", slice_u8),
        (p_bad_trait, "bad_trait", trait_ref),
        (p_bad_const, "bad_const", const_ref),
        (
            p_mut_slice,
            "bad_carrier",
            constrained_mut_slice_bad_carrier,
        ),
    ] {
        let param = [make_param(sym, name, ty_ref)];
        let mut arena = Arena::new();
        let err = Inputs::prepare(
            &typed,
            machine,
            arena::RootRows::from_slice(&param),
            &[0],
            None,
            &mut arena,
        )
        .err()
        .expect("invalid logical input shape must reject");
        assert_eq!(err.reason, Violation, "case {name} expected Violation");
    }

    // Negative: trait symbol and const expression in `scalar_type` reject with Violation.
    for ty_ref in [trait_ref, const_ref] {
        assert_eq!(
            scalar_type(
                &typed,
                machine,
                ty_ref,
                MathematicalAddressContext::Ordinary
            )
            .unwrap_err()
            .reason,
            Violation
        );
    }

    // Negative: prepared applied domain retaining unapplied type parameters reports ForeignIdentity.
    let bad_applied_param = [make_param(
        p_bad_applied,
        "bad_applied",
        constrained_unapplied,
    )];
    let mut arena = Arena::new();
    assert_eq!(
        Inputs::prepare(
            &typed,
            machine,
            arena::RootRows::from_slice(&bad_applied_param),
            &[0],
            None,
            &mut arena,
        )
        .err()
        .unwrap()
        .reason,
        ForeignIdentity
    );
}
