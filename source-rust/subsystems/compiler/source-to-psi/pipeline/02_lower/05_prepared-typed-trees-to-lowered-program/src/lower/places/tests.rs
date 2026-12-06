use super::*;
use crate::body::{ArmGuard, CallTarget};
use crate::{Borrowed, CrashCeiling, Policy, Signature, Termination};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

#[test]
fn zero_eligibility_checks_only_the_constructed_storage_shape() {
    let mut types = IdTable::default();
    let mut add = |name: &str, shape| {
        types.push(RecordType {
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: name.into(),
            shape,
            requires: Vec::new(),
        })
    };
    let empty = add("Empty", StorageShape::Record(Vec::new()));
    let reference = add(
        "Ref",
        StorageShape::Reference {
            referent: empty,
            access: StructuralAccess::SharedBorrow,
        },
    );
    let absent = add(
        "Absent",
        StorageShape::FixedArray {
            element: reference,
            qualification: Qualification::NONE,
            length: terminal_psi::ArrayExtent::Literal(0),
        },
    );
    let present = add(
        "Present",
        StorageShape::FixedArray {
            element: reference,
            qualification: Qualification::NONE,
            length: terminal_psi::ArrayExtent::Literal(1),
        },
    );
    let sum = add(
        "Sum",
        StorageShape::Sum(vec![
            crate::CaseType {
                id: StructuralCaseId::new(1).unwrap(),
                identity: "First".into(),
                fields: Vec::new(),
            },
            crate::CaseType {
                id: StructuralCaseId::new(2).unwrap(),
                identity: "Other".into(),
                fields: vec![crate::RecordField {
                    id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    identity: "ref".into(),
                    value_type: ValueType::record(reference),
                    byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                }],
            },
        ]),
    );
    let decisions = zero_eligibility(&types);
    for carrier in [empty, absent, sum] {
        assert!(decisions.get(carrier).unwrap().is_ok());
    }
    for carrier in [reference, present] {
        assert!(decisions.get(carrier).unwrap().is_err());
    }
}

#[test]
fn declared_multiplicity_keeps_intrinsic_and_active_component_claims_independent() {
    fn record(
        identity: &str,
        multiplicity: terminal_psi::StructuralMultiplicity,
        shape: crate::StorageShape,
    ) -> RecordType {
        RecordType {
            multiplicity,
            cleanup: None,
            identity: identity.into(),
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        }
    }
    let field = |raw, identity: &str, child| RecordField {
        id: semantic_vocabulary::StructuralFieldId::new(raw).unwrap(),
        identity: identity.into(),
        value_type: ValueType::record(child),
        byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
    };
    let mut types = IdTable::default();
    let marker = types.push(record(
        "Marker",
        StructuralMultiplicity::Linear,
        StorageShape::Record(Vec::new()),
    ));
    let token = types.push(record(
        "OpaqueToken",
        StructuralMultiplicity::Linear,
        StorageShape::Opaque,
    ));
    let wrapper = types.push(record(
        "LinearWrapper",
        StructuralMultiplicity::Linear,
        StorageShape::Record(vec![field(1, "storage", token)]),
    ));
    let parts = types.push(record(
        "LinearParts",
        StructuralMultiplicity::Linear,
        StorageShape::Record(vec![
            field(2, "first", wrapper),
            field(3, "second", wrapper),
        ]),
    ));
    let pair = types.push(record(
        "AffinePair",
        StructuralMultiplicity::Affine,
        StorageShape::Record(vec![field(4, "left", token), field(5, "right", token)]),
    ));
    let empty = StructuralCaseId::new(1).unwrap();
    let live = StructuralCaseId::new(2).unwrap();
    let conditional = types.push(record(
        "Conditional",
        StructuralMultiplicity::Affine,
        StorageShape::Sum(vec![
            crate::body::CaseType {
                id: empty,
                identity: "Empty".into(),
                fields: Vec::new(),
            },
            crate::body::CaseType {
                id: live,
                identity: "Live".into(),
                fields: vec![field(6, "token", token)],
            },
        ]),
    ));
    let reference = types.push(record(
        "SharedTokenReference",
        StructuralMultiplicity::Unrestricted,
        StorageShape::Reference {
            referent: token,
            access: StructuralAccess::SharedBorrow,
        },
    ));
    let declared = declare(
        MachineId::new(1).unwrap(),
        &types,
        &IdTable::default(),
        std::iter::empty::<&Signature>(),
        &[],
        None,
        TerminalIdentityTableBuilder::default(),
    )
    .unwrap();
    let lookup = |id: StructuralTypeId| declared.structural_types.get((id.get() - 1) as usize);
    for id in [marker, token] {
        let row = lookup(id).unwrap();
        assert_eq!(row.multiplicity, StructuralMultiplicity::Linear);
        assert!(row.owns_linear_claim);
        assert!(!row.no_code_affine_cleanup);
    }
    for id in [wrapper, parts] {
        let row = lookup(id).unwrap();
        assert_eq!(row.multiplicity, StructuralMultiplicity::Linear);
        assert!(!row.owns_linear_claim);
        assert!(!row.no_code_affine_cleanup);
    }
    for id in [pair, conditional] {
        let row = lookup(id).unwrap();
        assert_eq!(row.multiplicity, StructuralMultiplicity::Affine);
        assert!(!row.owns_linear_claim);
        assert!(!row.no_code_affine_cleanup);
    }
    assert!(lookup(reference).unwrap().is_copyable());
    assert!(!lookup(reference).unwrap().owns_linear_claim);
    assert!(lookup(reference).unwrap().no_code_affine_cleanup);
    let pair_fields = lookup(pair).unwrap().shape.direct_fields().unwrap();
    let claims = pair_fields
        .iter()
        .map(|field| vec![StructuralPathSegment::Field(field.identity)])
        .collect::<Vec<_>>();
    let claim_types =
        terminal_semantics::owned_structure::ClaimTypes::new(&declared.structural_types).unwrap();
    terminal_semantics::owned_structure::validate_complete_claim_frontier(
        &claim_types,
        pair,
        &[],
        claims.iter().map(Vec::as_slice),
        &|_, _| false,
    )
    .unwrap();
    assert!(
        terminal_semantics::owned_structure::validate_complete_claim_frontier(
            &claim_types,
            pair,
            &[],
            claims[..1].iter().map(Vec::as_slice),
            &|_, _| false
        )
        .is_err()
    );
    terminal_semantics::owned_structure::validate_complete_claim_frontier(
        &claim_types,
        conditional,
        &[],
        std::iter::empty::<&[StructuralPathSegment]>(),
        &|prefix, case| prefix.is_empty() && case == empty,
    )
    .unwrap();
    let cases = lookup(conditional).unwrap().shape.sum_cases().unwrap();
    let active = vec![
        StructuralPathSegment::Case(live),
        StructuralPathSegment::Field(cases[1].fields[0].identity),
    ];
    terminal_semantics::owned_structure::validate_complete_claim_frontier(
        &claim_types,
        conditional,
        &[],
        [active.as_slice()],
        &|prefix, case| prefix.is_empty() && case == live,
    )
    .unwrap();
    assert!(
        terminal_semantics::owned_structure::validate_complete_claim_frontier(
            &claim_types,
            conditional,
            &[],
            [active.as_slice()],
            &|prefix, case| prefix.is_empty() && case == empty
        )
        .is_err()
    );
}

#[test]
fn scalar_homes_keep_their_identity_beside_qualified_array_elements() {
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let plain = ValueType::Scalar(scalar, Qualification::NONE);
    let wrapping = ValueType::Scalar(scalar, Qualification::of_policy(Policy::Wrapping));
    let machine = MachineId::new(1).unwrap();
    let mut types = IdTable::default();
    let wrapping_id = types.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        cleanup: None,
        identity: "wrapping-u32".into(),
        shape: StorageShape::PrimitiveScalar {
            scalar_type: scalar,
            qualification: Qualification::of_policy(Policy::Wrapping),
        },
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    types.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        cleanup: None,
        identity: "wrapping-elements".into(),
        shape: StorageShape::FixedArray {
            element: wrapping_id,
            qualification: Qualification::NONE,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
    let mut signatures = IdTable::default();
    signatures.push(Signature {
        operational: Default::default(),
        parameters: vec![plain],
        erased: Vec::new(),
        borrowed: vec![Borrowed {
            proof_fields: Vec::new(),
            position: 0,
            access: language_core::ReferenceAccess::Shared,
            referent: crate::body::BorrowedReferent::Value,
            regions: crate::body::Regions::NONE,
            home: Some("plain-u32".into()),
        }],
        result: Some(plain),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reaches: crate::Ceiling::Inferred,
        invokes: crate::Ceiling::Inferred,
        crashes: CrashCeiling::Authored(Vec::new()),
        termination: Termination::Silent,
        ranking: None,
    });
    let mut bodies = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![plain, wrapping, plain, plain],
        statements: vec![
            Statement::Declare {
                slot: 1,
                home: Some("wrapping-u32".into()),
                source,
            },
            Statement::Declare {
                slot: 2,
                home: Some("plain-alias".into()),
                source,
            },
            Statement::Bind {
                slot: 3,
                value: Expression {
                    call_context: None,
                    kind: ExpressionKind::Integer(IntegerValue::Unsigned(0)),
                    result: Some(plain),
                    source,
                },
            },
            Statement::discard(Expression {
                call_context: None,
                kind: ExpressionKind::Call {
                    callee: CallTarget::Machine(MachineId::new(2).unwrap()),
                    arguments: vec![Expression {
                        call_context: None,
                        kind: ExpressionKind::Borrow {
                            access: language_core::ReferenceAccess::Shared,
                            place: Box::new(Expression {
                                call_context: None,
                                kind: ExpressionKind::Slot(3),
                                result: Some(plain),
                                source,
                            }),
                            home: Some("plain-u32".into()),
                            window: None,
                        },
                        result: Some(plain),
                        source,
                    }],
                    designated: None,
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: Vec::new(),
                    forwarded_binders: Vec::new(),
                    proof_arguments: Vec::new(),
                },
                result: Some(plain),
                source,
            }),
            Statement::Arm {
                guard: ArmGuard::Always,
                target: Target::Value(Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(0),
                    result: Some(plain),
                    source,
                }),
                source,
            },
        ],
    });
    signatures.push(signatures.get(machine).unwrap().clone());
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![plain],
        statements: vec![Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Value(Expression {
                call_context: None,
                kind: ExpressionKind::Slot(0),
                result: Some(plain),
                source,
            }),
            source,
        }],
    });
    let declared = declare(
        machine,
        &types,
        &bodies,
        signatures.values(),
        &[],
        None,
        TerminalIdentityTableBuilder::default(),
    )
    .unwrap();
    let records = &declared.records;
    let plain_id = records
        .primitive(plain, Some("plain-u32"), machine)
        .unwrap();
    let alias_id = records
        .primitive(plain, Some("plain-alias"), machine)
        .unwrap();
    assert_eq!(
        records.slot_homes(machine, machine).unwrap(),
        &[None, None, None, Some(plain_id)]
    );
    assert_ne!(plain_id, wrapping_id);
    assert_ne!(plain_id, alias_id);
    assert_eq!(
        records
            .primitive(wrapping, Some("wrapping-u32"), machine)
            .unwrap(),
        wrapping_id
    );
    assert!(
        records
            .primitive(plain, Some("wrapping-u32"), machine)
            .is_err()
    );
    assert!(records.primitive(plain, None, machine).is_err());
    for (id, identity) in [
        (plain_id, "plain-u32"),
        (alias_id, "plain-alias"),
        (wrapping_id, "wrapping-u32"),
    ] {
        let row = declared
            .structural_types
            .iter()
            .find(|row| row.id == id)
            .unwrap();
        assert_eq!(declared.identities.text(row.identity), Some(identity));
        assert_eq!(row.shape, StructuralTypeShape::PrimitiveScalar(scalar));
    }
    let elaboration = crate::lower_bodies(machine, &bodies, &signatures, &types).unwrap();
    let lowered = &elaboration.module.machines[0];
    assert_eq!(lowered.structural_parameters[0].structural_type, plain_id);
    let homes: Vec<_> = lowered
        .operations()
        .filter(|operation| {
            matches!(
                operation.kind,
                OperationKind::EstablishPrimitiveLocal { .. }
            )
        })
        .map(|operation| operation.result.as_structural().unwrap().structural_type)
        .collect();
    assert_eq!(homes, [wrapping_id, alias_id, plain_id]);
}

mod byte_domain_identity_tests {
    use super::*;

    #[test]
    fn qualified_domains_keep_constituent_boundaries_and_invocation_custody() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let first_source = identities.intern("a@b");
        let first_carrier = identities.intern("c");
        let second_source = identities.intern("a");
        let second_carrier = identities.intern("b@c");
        let first = byte_domain_identity(&mut identities, first_source, first_carrier).unwrap();
        let second = byte_domain_identity(&mut identities, second_source, second_carrier).unwrap();
        assert_ne!(first, second, "a source name cannot absorb a carrier name");

        let mut invocation = TerminalIdentityTableBuilder::for_invocation();
        let local = invocation.intern_invocation_local("local domain").unwrap();
        let carrier = invocation.intern("view carrier");
        let qualified = byte_domain_identity(&mut invocation, local, carrier).unwrap();
        assert!(invocation.as_table().is_invocation_local(qualified));
        assert_eq!(
            byte_domain_identity(&mut invocation, local, carrier).unwrap(),
            qualified
        );
    }
}

#[test]
fn malformed_declaration_handoffs_report_foreign_identity() {
    let entry = MachineId::new(1).unwrap();
    let base_record = |identity: &str, shape| RecordType {
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        cleanup: None,
        identity: identity.into(),
        shape,
        requires: Vec::new(),
    };
    let field_id = semantic_vocabulary::StructuralFieldId::new(1).unwrap();

    // Rigid field bypassing reader check.
    let mut rigid_types = IdTable::default();
    rigid_types.push(base_record(
        "RigidCarrier",
        StorageShape::Record(vec![RecordField {
            id: field_id,
            identity: "value".into(),
            value_type: ValueType::Rigid(terminal_check_tables::values::RigidType(0)),
            byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
        }]),
    ));
    let rigid_refusal = declare(
        entry,
        &rigid_types,
        &IdTable::default(),
        std::iter::empty::<&Signature>(),
        &[],
        None,
        TerminalIdentityTableBuilder::default(),
    )
    .err()
    .expect("rigid field must refuse");
    assert_eq!(rigid_refusal.reason, RefusalReason::ForeignIdentity);

    // Non-topological (self-referencing) record field.
    let mut cyclic_types = IdTable::default();
    cyclic_types.push(base_record(
        "SelfField",
        StorageShape::Record(vec![RecordField {
            id: field_id,
            identity: "self_ref".into(),
            value_type: ValueType::record(StructuralTypeId::new(1).unwrap()),
            byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
        }]),
    ));
    let cyclic_refusal = declare(
        entry,
        &cyclic_types,
        &IdTable::default(),
        std::iter::empty::<&Signature>(),
        &[],
        None,
        TerminalIdentityTableBuilder::default(),
    )
    .err()
    .expect("forward record field must refuse");
    assert_eq!(cyclic_refusal.reason, RefusalReason::ForeignIdentity);

    // Dangling reference referent.
    let mut dangling_types = IdTable::default();
    dangling_types.push(base_record(
        "DanglingRef",
        StorageShape::Reference {
            referent: StructuralTypeId::new(99).unwrap(),
            access: StructuralAccess::SharedBorrow,
        },
    ));
    let dangling_refusal = declare(
        entry,
        &dangling_types,
        &IdTable::default(),
        std::iter::empty::<&Signature>(),
        &[],
        None,
        TerminalIdentityTableBuilder::default(),
    )
    .err()
    .expect("dangling referent must refuse");
    assert_eq!(dangling_refusal.reason, RefusalReason::ForeignIdentity);

    // Non-topological fixed array element.
    let mut bad_array_types = IdTable::default();
    bad_array_types.push(base_record(
        "ForwardArray",
        StorageShape::FixedArray {
            element: StructuralTypeId::new(1).unwrap(),
            qualification: Qualification::NONE,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
    ));
    let array_refusal = declare(
        entry,
        &bad_array_types,
        &IdTable::default(),
        std::iter::empty::<&Signature>(),
        &[],
        None,
        TerminalIdentityTableBuilder::default(),
    )
    .err()
    .expect("forward array element must refuse");
    assert_eq!(array_refusal.reason, RefusalReason::ForeignIdentity);
}

#[test]
fn lending_refusal_classifications_distinguish_violation_from_foreign_identity() {
    let entry = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
    let slot_expr = |slot, value_type| Expression {
        call_context: None,
        kind: ExpressionKind::Slot(slot),
        result: Some(value_type),
        source,
    };

    // Moving a non-copyable record out of a shared formal violates ownership.md.
    let mut linear_types = IdTable::default();
    let token = linear_types.push(RecordType {
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
        multiplicity: StructuralMultiplicity::Linear,
        cleanup: None,
        identity: "Token".into(),
        shape: StorageShape::Record(Vec::new()),
        requires: Vec::new(),
    });
    let mut signatures = IdTable::default();
    signatures.push(Signature {
        operational: Default::default(),
        parameters: vec![ValueType::record(token)],
        erased: Vec::new(),
        borrowed: vec![Borrowed {
            proof_fields: Vec::new(),
            position: 0,
            access: language_core::ReferenceAccess::Shared,
            referent: crate::body::BorrowedReferent::Value,
            regions: crate::body::Regions::NONE,
            home: None,
        }],
        result: Some(ValueType::record(token)),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reaches: crate::Ceiling::Inferred,
        invokes: crate::Ceiling::Inferred,
        crashes: CrashCeiling::Authored(Vec::new()),
        termination: Termination::Silent,
        ranking: None,
    });
    let mut bodies = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![ValueType::record(token)],
        statements: vec![Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Value(slot_expr(0, ValueType::record(token))),
            source,
        }],
    });
    let violation = crate::lower_bodies(entry, &bodies, &signatures, &linear_types)
        .expect_err("moving non-copyable value from @shared formal must reject");
    assert_eq!(violation.reason, RefusalReason::Violation);

    // Lending a shared byte view whose RecordType was marked Linear is a broken producer handoff.
    let mut view_types = IdTable::default();
    let bad_view = view_types.push(RecordType {
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
        multiplicity: StructuralMultiplicity::Linear,
        cleanup: None,
        identity: "CorruptSharedBytes".into(),
        shape: StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
        requires: Vec::new(),
    });
    let mut view_sigs = IdTable::default();
    view_sigs.push(Signature {
        operational: Default::default(),
        parameters: vec![ValueType::record(bad_view)],
        erased: Vec::new(),
        borrowed: Vec::new(),
        result: None,
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reaches: crate::Ceiling::Inferred,
        invokes: crate::Ceiling::Inferred,
        crashes: CrashCeiling::Authored(Vec::new()),
        termination: Termination::Silent,
        ranking: None,
    });
    view_sigs.push(Signature {
        operational: Default::default(),
        parameters: vec![ValueType::record(bad_view)],
        erased: Vec::new(),
        borrowed: vec![Borrowed {
            proof_fields: Vec::new(),
            position: 0,
            access: language_core::ReferenceAccess::Shared,
            referent: crate::body::BorrowedReferent::Value,
            regions: crate::body::Regions::NONE,
            home: None,
        }],
        result: None,
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reaches: crate::Ceiling::Inferred,
        invokes: crate::Ceiling::Inferred,
        crashes: CrashCeiling::Authored(Vec::new()),
        termination: Termination::Silent,
        ranking: None,
    });
    let mut view_bodies = IdTable::default();
    view_bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![ValueType::record(bad_view)],
        statements: vec![Statement::discard(Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee: CallTarget::Machine(callee),
                arguments: vec![Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access: language_core::ReferenceAccess::Shared,
                        place: Box::new(slot_expr(0, ValueType::record(bad_view))),
                        home: None,
                        window: None,
                    },
                    result: Some(ValueType::record(bad_view)),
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
        })],
    });
    view_bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![ValueType::record(bad_view)],
        statements: Vec::new(),
    });
    let foreign = crate::lower_bodies(entry, &view_bodies, &view_sigs, &view_types)
        .expect_err("non-copyable shared-view descriptor must refuse as ForeignIdentity");
    assert_eq!(foreign.reason, RefusalReason::ForeignIdentity);
}
