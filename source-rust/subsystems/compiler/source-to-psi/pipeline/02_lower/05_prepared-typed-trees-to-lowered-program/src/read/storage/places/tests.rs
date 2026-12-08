use super::*;
use crate::source_state::data::{DataField, DataProperties, DataVariant};
use arena::{Handle, HandleSpan};

fn machine() -> MachineId {
    MachineId::new(1).unwrap()
}

#[test]
fn copy_permission_does_not_hide_an_owned_nested_record() {
    let mut records = arena::IdTable::default();
    let owned = records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        cleanup: None,
        identity: "Owned".into(),
        shape: crate::StorageShape::Record(Vec::new()),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    assert!(!copy_field_is_unrestricted(
        ValueType::record(owned),
        &records
    ));
    records.get_mut(owned).unwrap().multiplicity =
        terminal_psi::StructuralMultiplicity::Unrestricted;
    assert!(copy_field_is_unrestricted(
        ValueType::record(owned),
        &records
    ));
    assert!(!copy_field_is_unrestricted(
        ValueType::record(StructuralTypeId::new(2).unwrap()),
        &records,
    ));
}

/// `data P [copy] { x: ...; }` as the typed trees hold a plain record.
fn plain() -> (DataDefinition, Vec<DataMember>) {
    let data = DataDefinition {
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
        },
        ..DataDefinition::default()
    };
    (data, vec![DataMember::Field(DataField::default())])
}

fn detail(data: &DataDefinition, members: &[DataMember]) -> String {
    let refusal = record_shape(machine(), data, None, members).unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
    refusal.detail
}

/// A plain `[copy]` record is served; each declaration feature outside
/// this slice is refused under its own name.
#[test]
fn each_data_declaration_outside_the_slice_is_refused_by_name() {
    let (data, members) = plain();
    assert_eq!(record_shape(machine(), &data, None, &members), Ok(()));
    let mut affine = data.clone();
    affine.properties.multiplicity = language_core::Multiplicity::Affine;
    assert_eq!(record_shape(machine(), &affine, None, &members), Ok(()));
    // Lifetime parameters select nothing a value is made of, so the
    // shape is served with them; a type parameter beside them is not.
    let mut borrowing = data.clone();
    borrowing.lifetime_parameters = vec![Identifier::generated("buffer")];
    assert_eq!(record_shape(machine(), &borrowing, None, &members), Ok(()));
    borrowing.type_parameters = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
    assert_eq!(detail(&borrowing, &members), "type generic data");
    // A declaration-level `requires` is no longer refused here: its
    // clauses are read by the clause reader. Unspecialized generic data stays
    // unsupported, while spec-forbidden shapes reject as violations.
    let (mut generic, generic_members) = plain();
    generic.type_parameters = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
    assert_eq!(detail(&generic, &generic_members), "type generic data");

    let violations: [(&str, fn(&mut DataDefinition, &mut Vec<DataMember>)); 3] = [
        ("data body cannot mix fields and cases", |_, members| {
            members.push(DataMember::Variant(DataVariant::default()));
        }),
        (
            "individual cases cannot declare a requires clause",
            |_, members| {
                *members = vec![DataMember::Variant(DataVariant {
                    requires_facts: HandleSpan::from_parts(Handle::from_parts(1, 1), 1),
                    ..DataVariant::default()
                })];
            },
        ),
        (
            "opaque boundary data cannot declare default-domain requires predicates",
            |data, members| {
                data.supply_mode = language_core::DataSupplyMode::BoundaryOpaque;
                data.requires_facts = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
                members.clear();
            },
        ),
    ];
    for (expected, change) in violations {
        let (mut data, mut members) = plain();
        change(&mut data, &mut members);
        let refusal = record_shape(machine(), &data, None, &members).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert_eq!(refusal.detail, expected);
    }
    let (mut opaque_with_members, members) = plain();
    opaque_with_members.supply_mode = language_core::DataSupplyMode::BoundaryOpaque;
    let opaque_refusal = record_shape(machine(), &opaque_with_members, None, &members).unwrap_err();
    assert_eq!(
        opaque_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(opaque_refusal.detail, "opaque data with declared members");
    // Retired identities reserve schema numbers without runtime storage.
    let (mut retired_record, members) = plain();
    retired_record.retired_identities = vec![2];
    assert_eq!(
        record_shape(machine(), &retired_record, None, &members),
        Ok(())
    );
    let retired_sum = vec![DataMember::Variant(DataVariant {
        retired_payload_identities: vec![2],
        ..DataVariant::default()
    })];
    assert_eq!(record_shape(machine(), &data, None, &retired_sum), Ok(()));
    // Data with no member at all is a record with an empty roster.
    let (data, _) = plain();
    assert_eq!(record_shape(machine(), &data, None, &[]), Ok(()));
    let mut opaque = data.clone();
    opaque.supply_mode = language_core::DataSupplyMode::BoundaryOpaque;
    assert_eq!(record_shape(machine(), &opaque, None, &[]), Ok(()));
    // A sum alone, with or without payload, is served.
    let sum = vec![
        DataMember::Variant(DataVariant::default()),
        DataMember::Variant(DataVariant::default()),
    ];
    assert_eq!(record_shape(machine(), &data, None, &sum), Ok(()));
    // An erased field is a member with no storage, so its shape is
    // served; `declared_erased` reads what it holds.
    let (data, mut members) = plain();
    members.push(DataMember::Field(DataField {
        relevance: language_core::BindingRelevance::Erased,
        ..DataField::default()
    }));
    assert_eq!(record_shape(machine(), &data, None, &members), Ok(()));
}

fn tags(tags: &[&str]) -> Vec<Identifier> {
    tags.iter().copied().map(Identifier::generated).collect()
}

/// `data Pair<'a, 'b>` is served; a binder repeated is rejected
/// (lifetimes.md: "Duplicate binders and undeclared tags reject"), and
/// one the typed trees hold without a tag is refused.
#[test]
fn a_data_declaration_states_each_lifetime_binder_once() {
    let nowhere = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    assert_eq!(lifetime_binders(machine(), &[], nowhere), Ok(()));
    assert_eq!(
        lifetime_binders(machine(), &tags(&["a", "b"]), nowhere),
        Ok(())
    );
    let repeated = lifetime_binders(machine(), &tags(&["a", "b", "a"]), nowhere).unwrap_err();
    assert_eq!(
        repeated.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(repeated.source_span, None);
    assert_eq!(
        repeated.detail,
        "this declaration states the lifetime `'a` twice: duplicate lifetime binders reject"
    );
    let untagged = lifetime_binders(machine(), &[Identifier::default()], nowhere).unwrap_err();
    assert_eq!(
        untagged.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(untagged.detail, "lifetime parameter without a tag");
}

/// `Inner<'a>` is served where the owner of its occurrence declares
/// `'a` and `Inner` declares one lifetime. Too few or too many
/// arguments are refused, and an argument the owner does not declare is
/// rejected; a machine is read under no owner, so there a lifetime the
/// typed trees did not resolve is undeclared. A lifetime they did resolve must be
/// the parameter the argument names, whatever the owner declares.
#[test]
fn a_lifetime_application_matches_its_declaration_and_its_owner() {
    use RetainedLifetime::{Open, Resolved};
    let refusal =
        |declared: usize, arguments: &[&str], retained: &[RetainedLifetime<'_>], owner: &[&str]| {
            lifetime_application(machine(), declared, &tags(arguments), retained, |tag| {
                owner.contains(&tag)
            })
            .map_err(|refusal| (refusal.reason, refusal.detail))
        };
    assert_eq!(refusal(1, &["a"], &[], &["a"]), Ok(()));
    assert_eq!(refusal(1, &["b"], &[], &["a", "b"]), Ok(()));
    assert_eq!(refusal(2, &["a", "a"], &[Open, Open], &["a"]), Ok(()));
    assert_eq!(refusal(0, &[], &[], &[]), Ok(()));
    let arity = Err((
        terminal_check_tables::RefusalReason::Violation,
        "lifetime argument count differs from the data declaration's".into(),
    ));
    assert_eq!(refusal(1, &[], &[], &["a"]), arity);
    assert_eq!(refusal(1, &["a", "a"], &[], &["a"]), arity);
    assert_eq!(refusal(0, &["a"], &[], &["a"]), arity);
    let foreign_lifetime = Err((
        terminal_check_tables::RefusalReason::ForeignIdentity,
        "lifetime argument its owner does not declare".into(),
    ));
    // An authored tag the owner does not declare is the program's error.
    assert_eq!(
        refusal(1, &["b"], &[], &["a"]),
        Err((
            terminal_check_tables::RefusalReason::Violation,
            undeclared_lifetime_rule("b"),
        ))
    );
    assert_eq!(
        refusal(1, &["a"], &[], &[]),
        Err((
            terminal_check_tables::RefusalReason::Violation,
            undeclared_lifetime_rule("a"),
        ))
    );
    assert_eq!(refusal(1, &[""], &[], &[""]), foreign_lifetime);
    // What the typed trees resolved decides, not the owner's tags.
    assert_eq!(refusal(1, &["a"], &[Resolved(Some("a"))], &[]), Ok(()));
    assert_eq!(
        refusal(1, &["a"], &[Resolved(Some("b"))], &["a"]),
        foreign_lifetime
    );
    assert_eq!(
        refusal(1, &["a"], &[Resolved(None)], &["a"]),
        foreign_lifetime
    );
    assert_eq!(refusal(2, &["a", "a"], &[Open], &["a"]), foreign_lifetime);
}

#[test]
fn non_case_patterns_reject_outcome_proof_selectors_as_violations() {
    use crate::source_state::TypedTrees;
    use crate::source_state::statement::OutcomeProofSelector;
    use terminal_check_tables::RefusalReason;

    let mut typed = TypedTrees::default();
    let selectors = typed
        .expression_table
        .insert_match_proof_selectors([OutcomeProofSelector {
            output_field: Identifier::generated("selected"),
            binding: Identifier::generated("local"),
        }]);
    let pattern = TableDestructurePattern {
        proof_selectors: selectors,
        ..TableDestructurePattern::default()
    };
    let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let mut program = Program::new(&typed, false);
    let row = program.push_record_row(
        RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "Plain".into(),
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        RecordSource::default(),
    );
    let opened = program
        .opened(machine(), Some(ValueType::record(row)), Access::Read)
        .unwrap()
        .unwrap();
    let record_refusal = program
        .check_record_pattern(machine(), opened, &pattern, origin)
        .unwrap_err();
    assert_eq!(record_refusal.reason, RefusalReason::Violation);
    assert!(record_refusal.detail.contains("outcome proof selectors"));

    let scalar_refusal = program
        .scalar_domain_arm(
            machine(),
            &[],
            Some(ValueType::plain(ScalarType::Boolean)),
            &pattern,
            origin,
        )
        .unwrap_err();
    assert_eq!(scalar_refusal.reason, RefusalReason::Violation);
    assert!(scalar_refusal.detail.contains("outcome proof selectors"));
}

#[test]
fn places_and_storage_refusals_cover_quotient_recursive_erased_and_dynamic_zero() {
    use crate::body::{DomainInstance, DomainSet, ErasedField, Qualification};
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{DataDefinition, DataMember, DataVariant, QuotientDefinition};
    use crate::source_state::domain::{DomainDefinition, ProofFact};
    use crate::source_state::expression::{
        ExpressionNode, TableStructLiteral, TableStructLiteralField,
    };
    use crate::source_state::statement::OutcomeProofSelector;
    use crate::source_state::types::TypeReferenceHandle;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, ScalarApplicationId, StructuralCaseId, StructuralFieldId,
    };
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::Unsupported;
    use terminal_psi::{ArrayExtent, StructuralMultiplicity};

    // 1. Quotient data declaration refuses as Unsupported (`shapes.rs:97`).
    let (mut quotient_data, quotient_members) = plain();
    quotient_data.quotient = Some(Box::new(QuotientDefinition {
        carrier: TypeReferenceHandle::invalid(),
        relation: Vec::new(),
        relation_symbol: SymbolHandle::invalid(),
        relation_arguments: HandleSpan::empty(),
        equivalence: None,
    }));
    assert_eq!(
        detail(&quotient_data, &quotient_members),
        "type quotient data"
    );

    // Build shared TypedTrees for remaining place refusals.
    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = symbols.insert_children(
        root,
        crate::source_symbols::builtin_type_symbols()
            .into_iter()
            .chain([
                (SymbolKind::Data, SymbolNameRef::Static("Sum")),
                (SymbolKind::Data, SymbolNameRef::Static("Payload")),
                (SymbolKind::Data, SymbolNameRef::Static("RecReq")),
                (SymbolKind::Data, SymbolNameRef::Static("RecErased")),
                (SymbolKind::Domain, SymbolNameRef::Static("Marked")),
            ]),
    );
    let handles: Vec<_> = children.handles().collect();
    let sum_sym = handles[handles.len() - 5];
    let payload_sym = handles[handles.len() - 4];
    let rec_req_sym = handles[handles.len() - 3];
    let rec_erased_sym = handles[handles.len() - 2];
    let marked_sym = handles[handles.len() - 1];
    let u8_sym = handles[symbols::BuiltinTypeAtom::Integer(
        numerics::integer_carrier::FixedInteger::unsigned(8),
    )
    .ordinal()];
    let payload_case_sym = SymbolTableBuilder::child_handles(symbols.insert_children(
        payload_sym,
        [(SymbolKind::Variant, SymbolNameRef::Static("Wrap"))],
    ))
    .next()
    .unwrap();
    let payload_field_sym = SymbolTableBuilder::child_handles(symbols.insert_children(
        payload_case_sym,
        [(SymbolKind::Field, SymbolNameRef::Static("v"))],
    ))
    .next()
    .unwrap();
    let rec_req_case = SymbolTableBuilder::child_handles(symbols.insert_children(
        rec_req_sym,
        [(SymbolKind::Variant, SymbolNameRef::Static("Node"))],
    ))
    .next()
    .unwrap();
    let rec_erased_case = SymbolTableBuilder::child_handles(symbols.insert_children(
        rec_erased_sym,
        [(SymbolKind::Variant, SymbolNameRef::Static("Node"))],
    ))
    .next()
    .unwrap();
    let rec_erased_field = SymbolTableBuilder::child_handles(symbols.insert_children(
        rec_erased_case,
        [(SymbolKind::Field, SymbolNameRef::Static("tag"))],
    ))
    .next()
    .unwrap();

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u8_sym,
        name: Identifier::generated("u8"),
    });
    let sum_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: sum_sym,
        name: Identifier::generated("Sum"),
    });
    let _payload_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: payload_sym,
        name: Identifier::generated("Payload"),
    });
    let rec_req_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: rec_req_sym,
        name: Identifier::generated("RecReq"),
    });
    let rec_erased_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: rec_erased_sym,
        name: Identifier::generated("RecErased"),
    });

    // Self-containing recursive sums for `records.rs:643` and `records.rs:841`.
    let req_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let req_facts = typed
        .proof_facts
        .insert_many([ProofFact::Expression(req_expr)]);
    let rec_req_payload = typed.data_payload_fields.insert_many([DataField {
        symbol: payload_field_sym,
        name: Identifier::generated("next"),
        type_reference: rec_req_ref,
        ..Default::default()
    }]);
    let rec_req_members = typed
        .data_members
        .insert_many([DataMember::Variant(DataVariant {
            symbol: rec_req_case,
            name: Identifier::generated("Node"),
            payload: rec_req_payload,
            ..Default::default()
        })]);
    typed.push_data_definition(DataDefinition {
        symbol: rec_req_sym,
        name: Identifier::generated("RecReq"),
        members: rec_req_members,
        requires_facts: req_facts,
        ..Default::default()
    });

    let rec_erased_payload = typed.data_payload_fields.insert_many([
        DataField {
            symbol: payload_field_sym,
            name: Identifier::generated("next"),
            type_reference: rec_erased_ref,
            ..Default::default()
        },
        DataField {
            symbol: rec_erased_field,
            name: Identifier::generated("tag"),
            type_reference: u8_ref,
            relevance: language_core::BindingRelevance::Erased,
            ..Default::default()
        },
    ]);
    let rec_erased_members = typed
        .data_members
        .insert_many([DataMember::Variant(DataVariant {
            symbol: rec_erased_case,
            name: Identifier::generated("Node"),
            payload: rec_erased_payload,
            ..Default::default()
        })]);
    typed.push_data_definition(DataDefinition {
        symbol: rec_erased_sym,
        name: Identifier::generated("RecErased"),
        members: rec_erased_members,
        ..Default::default()
    });

    // Expressions for `cases.rs:189` and `value_indices.rs:541, 558`.
    let selectors = typed
        .expression_table
        .insert_match_proof_selectors([OutcomeProofSelector {
            output_field: Identifier::generated("selected"),
            binding: Identifier::generated("local"),
        }]);
    let case_pattern = TableDestructurePattern {
        proof_selectors: selectors,
        ..TableDestructurePattern::default()
    };
    let bool_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
    let int_expr = typed.expression_table.insert(ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_value(1),
    ));
    let payload_fields = typed
        .expression_table
        .insert_struct_fields([TableStructLiteralField {
            name: Identifier::generated("v"),
            field_symbol: payload_field_sym,
            value: int_expr,
        }]);
    let payload_lit =
        typed
            .expression_table
            .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                package: None,
                zero_omitted_fields: false,
                application_type: TypeReferenceHandle::invalid(),
                type_name: Identifier::generated("Payload"),
                type_symbol: payload_sym,
                case_name: Some(Identifier::generated("Wrap")),
                case_symbol: Some(payload_case_sym),
                fields: payload_fields,
            }));

    let marked_id = typed.semantic_domains.intern("Marked");
    typed.push_domain_definition(DomainDefinition {
        symbol: marked_sym,
        name: Identifier::generated("Marked"),
        semantic_id: marked_id,
        target_type: u8_ref,
        ..Default::default()
    });

    let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let mut program = Program::new(&typed, false);
    let sum_row = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "Sum".into(),
            shape: StorageShape::Sum(vec![crate::body::CaseType {
                id: StructuralCaseId::new(1).unwrap(),
                identity: "Only".into(),
                fields: Vec::new(),
            }]),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        RecordSource {
            declaration: sum_sym,
            ..RecordSource::default()
        },
    );
    let opened_sum = program
        .opened(machine(), Some(ValueType::record(sum_row)), Access::Read)
        .unwrap()
        .unwrap();

    // 2. Case pattern with proof selectors refuses as Unsupported (`cases.rs:189`).
    let case_sel_err = program
        .case_pattern(machine(), opened_sum, &case_pattern, origin)
        .unwrap_err();
    assert_eq!(case_sel_err.reason, Unsupported);
    assert_eq!(
        case_sel_err.detail,
        "transition pattern with proof selectors"
    );

    // 3. Mathematical self-containing data with `requires_facts` refuses as Unsupported (`records.rs:643`).
    program.mathematical = true;
    let rec_req_err = program.record_at(machine(), rec_req_ref).unwrap_err();
    assert_eq!(rec_req_err.reason, Unsupported);
    assert_eq!(
        rec_req_err.detail,
        "type applied, constrained or boundary data that contains itself"
    );

    // 4. Mathematical self-containing data with an erased field refuses as Unsupported (`records.rs:841`).
    let rec_erased_err = program.record_at(machine(), rec_erased_ref).unwrap_err();
    assert_eq!(rec_erased_err.reason, Unsupported);
    assert_eq!(
        rec_erased_err.detail,
        "type data that contains itself with an erased field"
    );
    program.mathematical = false;

    // 5. Erased data term non-constructor (`value_indices.rs:541`) and non-nullary case (`value_indices.rs:558`).
    let _ = sum_ref;
    let erased_non_ctor = program
        .erased_data_term(machine(), sum_row, bool_expr)
        .unwrap_err();
    assert_eq!(erased_non_ctor.reason, Unsupported);
    assert_eq!(
        erased_non_ctor.detail,
        "expression erased field of data supplied by a term other than a constructor without fields"
    );
    let payload_row = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "Payload".into(),
            shape: StorageShape::Sum(vec![crate::body::CaseType {
                id: StructuralCaseId::new(1).unwrap(),
                identity: "Wrap".into(),
                fields: Vec::new(),
            }]),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: vec![ErasedField {
                id: StructuralFieldId::new(1).unwrap(),
                identity: "e".into(),
                type_identity: "u8".into(),
                value_type: ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                )),
                evidence: false,
                mathematical_type: None,
                value_index: false,
                case: Some(0),
                position: 0,
            }],
        },
        RecordSource {
            declaration: payload_sym,
            cases: vec![(payload_case_sym, Vec::new())],
            ..RecordSource::default()
        },
    );
    let erased_non_nullary = program
        .erased_data_term(machine(), payload_row, payload_lit)
        .unwrap_err();
    assert_eq!(erased_non_nullary.reason, Unsupported);
    assert_eq!(
        erased_non_nullary.detail,
        "expression erased field of data supplied by a term other than a constructor without fields"
    );

    // 6. Zero value of dynamic-extent array with domain establishment (`value_indices.rs:825`).
    let u8_scalar =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"));
    let u8_row = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "u8".into(),
            shape: StorageShape::PrimitiveScalar {
                scalar_type: u8_scalar,
                qualification: Qualification::NONE,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        RecordSource::default(),
    );
    let marked_qual = Qualification {
        policy: None,
        domains: DomainSet::EMPTY
            .with(DomainInstance {
                declaration: marked_sym,
                identity: marked_id,
            })
            .unwrap(),
    };
    let dynamic_arr = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "[u8 in Marked; N]".into(),
            shape: StorageShape::FixedArray {
                element: u8_row,
                qualification: marked_qual,
                length: ArrayExtent::Application(ScalarApplicationId::new(1).unwrap()),
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        RecordSource::default(),
    );
    let zero_err = program
        .zero_value(
            machine(),
            ValueType::Record(dynamic_arr, marked_qual, Default::default()),
            Some("element"),
            origin,
        )
        .unwrap_err();
    assert_eq!(zero_err.reason, Unsupported);
    assert_eq!(
        zero_err.detail,
        "statement zero-established dynamic-extent array with domain establishment"
    );
}
