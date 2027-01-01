use super::*;

fn read_word(
    value: u64,
    kind: LegalizedScalarInstructionKind,
) -> legalized_operations::LegalizedScalarInstruction {
    use legalized_operations::{LegalizedScalarInstruction, LegalizedValueDefinition};
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
    LegalizedScalarInstruction {
        operation: OperationId::new(value).unwrap(),
        result: Some(LegalizedValueDefinition {
            value: ValueId::new(value).unwrap(),
            scalar_type: ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            ),
            definition_site: ValueDefinitionSite::Node {
                block: BlockId::new(1).unwrap(),
                node: (value - 1) as u32,
            },
        }),
        kind,
        work: vec![].into(),
        effect: EffectLink {
            input: value,
            output: value + 1,
        },
        ownership: vec![].into(),
    }
}

#[test]
fn repeated_field_reads_stop_at_writes_and_do_not_cross_fields() {
    use semantic_vocabulary::PlaceId;
    let machine = MachineId::new(1).unwrap();
    let field = |value, identity| {
        read_word(
            value,
            LegalizedScalarInstructionKind::PrimitiveScalarRead {
                source: PlaceId::new(1).unwrap(),
                path: vec![StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(identity),
                )]
                .into(),
                storage_scalar: u64_scalar(),
                indices: vec![].into(),
            },
        )
    };
    let collect = |rows: &[_]| {
        let mut forwarded = Vec::new();
        let mut slab = legalized_operations::LegalizedSlab::default();
        for row in rows {
            slab.push(row);
        }
        slab.finish_block();
        collect_field_reads(machine, slab.rows(0), &mut forwarded);
        forwarded
    };
    assert_eq!(
        collect(&[field(1, 0), field(2, 1), field(3, 0)]),
        vec![(machine, ValueId::new(3).unwrap(), ValueId::new(1).unwrap())]
    );
    assert!(collect(&[field(1, 0), field(2, 1)]).is_empty());
    let mut barrier = field(2, 1);
    barrier.ownership =
        std::sync::Arc::from([operation_evidence::provenance::OwnershipEvent::Cleanup(
            vec![],
        )]);
    assert!(collect(&[field(1, 0), barrier, field(3, 0)]).is_empty());
    let write = read_word(
        2,
        LegalizedScalarInstructionKind::ByteSequenceWrite {
            destination: terminal_psi::StructuralArgument::whole(
                PlaceId::new(2).unwrap(),
                terminal_psi::StructuralAccess::MutableBorrow,
            ),
            indices: vec![].into(),
            index: ValueId::new(4).unwrap(),
            value: ValueId::new(5).unwrap(),
            length: ValueId::new(6).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
        },
    );
    assert!(collect(&[field(1, 0), write, field(3, 0)]).is_empty());
    let mut different = field(2, 0);
    if let LegalizedScalarInstructionKind::PrimitiveScalarRead { source, .. } = &mut different.kind
    {
        *source = PlaceId::new(2).unwrap();
    }
    assert!(collect(&[field(1, 0), different]).is_empty());
}

#[test]
fn byte_length_reuse_requires_the_whole_descriptor_and_exact_width() {
    use operation_evidence::provenance::OwnershipEvent;
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType, PlaceId};
    let length = |place, value| {
        read_word(
            value,
            LegalizedScalarInstructionKind::ByteSequenceLength {
                source: terminal_psi::StructuralArgument::whole(
                    PlaceId::new(place).unwrap(),
                    terminal_psi::StructuralAccess::SharedBorrow,
                ),
                indices: vec![].into(),
                length_byte_offset: 8,
            },
        )
    };
    let machine = MachineId::new(1).unwrap();
    let original = whole_byte_length(
        crate::fact_transport::fixture_instruction(&length(1, 1))
            .rows(0)
            .at(0),
    )
    .unwrap();
    let position = ValueId::new(5).unwrap();
    let token = ExactOperationTokenRecord {
        machine,
        operator: ExactArithmeticKind::Subtract,
        obligation: ObligationId::new(2).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([7; 32]),
        left_value: ValueId::new(2),
        right_value: Some(position),
    };
    let check = |read, cursor| {
        let mut inputs = OperandDefinitions::default();
        record_parameter_lengths(
            machine,
            &[original],
            whole_byte_length(
                crate::fact_transport::fixture_instruction(&read)
                    .rows(0)
                    .at(0),
            )
            .into_iter(),
            &mut inputs.forwarded,
        );
        let selected = ExactOperationTokenRecord {
            left_value: Some(original.1),
            right_value: Some(cursor),
            ..token
        };
        audit_tokens_with_provenance(&[token], &[selected], &[], &inputs, &[], true)
    };
    let valid = check(length(1, 2), position);
    assert!(valid.is_clean(true));
    assert_eq!(valid.exact_tokens_equivalent_inputs, 1);
    for invalid in [
        check(length(2, 2), position),
        check(length(1, 2), ValueId::new(6).unwrap()),
    ] {
        assert!(!invalid.is_clean(true));
        assert_eq!(invalid.silent_substitution_count(), 1);
    }
    let mut projected = length(1, 2);
    if let LegalizedScalarInstructionKind::ByteSequenceLength { source, .. } = &mut projected.kind {
        source.path.push(StructuralPathSegment::FixedIndex(0));
    }
    assert_eq!(
        whole_byte_length(
            crate::fact_transport::fixture_instruction(&projected)
                .rows(0)
                .at(0)
        ),
        None
    );
    let mut changed = length(1, 3);
    changed.ownership = std::sync::Arc::from([OwnershipEvent::Cleanup(vec![])]);
    assert_eq!(
        whole_byte_length(
            crate::fact_transport::fixture_instruction(&changed)
                .rows(0)
                .at(0)
        ),
        None
    );
    let mut narrow = length(1, 4);
    narrow.result.as_mut().unwrap().scalar_type =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    assert_eq!(
        whole_byte_length(
            crate::fact_transport::fixture_instruction(&narrow)
                .rows(0)
                .at(0)
        ),
        None
    );
}

#[test]
fn a_forwarded_cursor_must_use_the_same_argument_and_increment() {
    let machine = MachineId::new(1).unwrap();
    let value = |index| ValueId::new(index).unwrap();
    let incoming = value(1);
    let cursor = value(2);
    let increment = value(3);
    let original = ExactOperationTokenRecord {
        machine,
        operator: ExactArithmeticKind::Add,
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([11; 32]),
        left_value: Some(cursor),
        right_value: Some(increment),
    };
    let check = |argument, literal, forwarded| {
        let selected = SelectedExactTokenRecord {
            record: ExactOperationTokenRecord {
                left_value: Some(argument),
                right_value: None,
                ..original
            },
            literals: [None, Some(literal)],
        };
        reconcile_selected_tokens_with_provenance(
            &[original],
            &[proof_key(&original)],
            &OperandDefinitions {
                forwarded,
                ..Default::default()
            },
            &[],
            &[(machine, increment, 1)],
            vec![selected],
            true,
        )
    };
    let edge = (machine, cursor, incoming);
    let accepted = check(incoming, 1, vec![edge]);
    assert!(accepted.is_clean(true));
    assert_eq!(accepted.translated_count(), 1);
    for invalid in [
        check(incoming, 2, vec![edge]),
        check(cursor, 2, Vec::new()),
        check(value(4), 1, vec![edge]),
        check(incoming, 1, Vec::new()),
        check(incoming, 1, vec![(machine, incoming, cursor)]),
    ] {
        assert!(!invalid.is_clean(true));
        assert_eq!(invalid.silent_substitution_count(), 1);
        assert!(invalid.denominators_conserved());
    }
}

#[test]
fn initial_field_snapshot_cannot_justify_a_later_load_or_a_different_field() {
    let machine = MachineId::new(1).unwrap();
    let value = |index| ValueId::new(index).unwrap();
    let initializer = value(1);
    let snapshot = value(2);
    let after_write = value(3);
    let sibling = value(4);
    let inputs = OperandDefinitions {
        forwarded: vec![(machine, snapshot, initializer)],
        ..Default::default()
    };
    let token = |left| ExactOperationTokenRecord {
        machine,
        operator: ExactArithmeticKind::Add,
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([7; 32]),
        left_value: Some(left),
        right_value: Some(value(5)),
    };
    let compare = |expected, selected| {
        audit_tokens_with_provenance(
            &[token(expected)],
            &[token(selected)],
            &[],
            &inputs,
            &[],
            true,
        )
    };
    let captured = compare(snapshot, initializer);
    assert!(captured.is_clean(true));
    assert_eq!(captured.translated_count(), 1);
    for (read, replacement) in [
        (after_write, initializer),
        (after_write, snapshot),
        (snapshot, sibling),
        (initializer, snapshot),
    ] {
        assert_eq!(compare(read, replacement).silent_substitution_count(), 1);
    }
}

#[test]
fn a_shifted_sum_requires_the_original_factor_and_multiplicand() {
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
    let value = |n| ValueId::new(n).unwrap();
    let machine = MachineId::new(1).unwrap();
    let operation_id = OperationId::new(2).unwrap();
    let product = ExactDefinition {
        operation: operation_id,
        value: value(5),
        scalar_type: ClosedScalarType::Integer(
            ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        ),
        token: ExactOperationTokenRecord {
            machine,
            operator: ExactArithmeticKind::Multiply,
            obligation: ObligationId::new(2).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
            left_value: Some(value(1)),
            right_value: Some(value(4)),
        },
    };
    let check = |factor, input, shift, operation| {
        let provenance = selected_instructions::SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation],
                values: vec![product.value],
                ..Default::default()
            },
        );
        shifted_product(
            &[product],
            &[(machine, value(4), factor)],
            machine,
            &provenance,
            u64_scalar(),
            input,
            shift,
        )
    };
    assert_eq!(check(3, value(1), 1, operation_id), Some(value(5)));
    assert_eq!(check(5, value(1), 2, operation_id), Some(value(5)));
    assert_eq!(check(3, value(1), 2, operation_id), None);
    assert_eq!(check(3, value(1), 64, operation_id), None);
    assert_eq!(check(3, value(2), 1, operation_id), None);
    assert_eq!(check(3, value(1), 1, OperationId::new(3).unwrap()), None);
}

#[test]
fn an_exact_temporary_needs_one_matching_typed_producer_and_two_known_inputs() {
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
    let machine = MachineId::new(1).unwrap();
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = AcceptedObligationFactIdentity::from_bytes([3; 32]);
    let token = ExactOperationTokenRecord {
        machine,
        operator: ExactArithmeticKind::Add,
        obligation,
        accepted_fact,
        left_value: ValueId::new(1),
        right_value: ValueId::new(2),
    };
    let definition = ExactDefinition {
        operation: OperationId::new(1).unwrap(),
        value: ValueId::new(3).unwrap(),
        scalar_type: ClosedScalarType::Integer(
            ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        ),
        token,
    };
    let mut payloads = selected_instructions::SelectedPayloads::default();
    let handle = payloads.exact_facts.push(accepted_fact);
    let wrong_handle = payloads
        .exact_facts
        .push(AcceptedObligationFactIdentity::from_bytes([4; 32]));
    let add = SelectedInstructionKind::ExactAddI64 {
        obligation,
        accepted_fact: handle,
    };
    let recover = |rows: &[&ExactDefinition], kind, ty| {
        temporary_exact_result(&payloads, rows, machine, kind, ty)
    };
    assert_eq!(
        recover(&[&definition], add, u64_scalar()),
        Some(definition.value)
    );
    assert_eq!(recover(&[], add, u64_scalar()), None);
    assert_eq!(
        recover(&[&definition, &definition], add, u64_scalar()),
        None
    );
    assert_eq!(
        recover(
            &[&definition],
            add,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        ),
        None
    );
    for kind in [
        SelectedInstructionKind::ExactSubtractI64 {
            obligation,
            accepted_fact: handle,
        },
        SelectedInstructionKind::ExactAddI64 {
            obligation: ObligationId::new(2).unwrap(),
            accepted_fact: handle,
        },
        SelectedInstructionKind::ExactAddI64 {
            obligation,
            accepted_fact: wrong_handle,
        },
    ] {
        assert_eq!(recover(&[&definition], kind, u64_scalar()), None);
    }
    // A matching opcode and proof with no producer for a scratch
    // register cannot establish what value was read.
    for (left_value, right_value) in [
        (token.left_value, None),
        (None, token.right_value),
        (None, None),
    ] {
        let selected = SelectedExactTokenRecord {
            record: ExactOperationTokenRecord {
                left_value,
                right_value,
                ..token
            },
            literals: [None, None],
        };
        let report = reconcile_selected_exact_tokens(&[token], &[], &[], vec![selected], true);
        assert_eq!(report.silent_substitution_count(), 1, "{report:?}");
        assert!(report.denominators_conserved());
    }
}

#[test]
fn sharing_a_result_requires_the_same_typed_expression_and_two_proof_identities() {
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
    let ty = |bits| {
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, bits).unwrap())
    };
    let value = |raw| ValueId::new(raw).unwrap();
    let token = |raw, marker| ExactOperationTokenRecord {
        machine: MachineId::new(1).unwrap(),
        operator: ExactArithmeticKind::Add,
        obligation: ObligationId::new(raw).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([marker; 32]),
        left_value: Some(value(1)),
        right_value: Some(value(2)),
    };
    let first = ExactDefinition {
        operation: OperationId::new(1).unwrap(),
        value: value(3),
        scalar_type: ty(64),
        token: token(1, 1),
    };
    let second = ExactDefinition {
        operation: OperationId::new(2).unwrap(),
        value: value(4),
        scalar_type: ty(64),
        token: token(2, 2),
    };
    let original = ExactOperationTokenRecord {
        right_value: Some(second.value),
        ..token(3, 3)
    };
    let selected = ExactOperationTokenRecord {
        right_value: Some(first.value),
        ..original
    };
    let verify = |other| {
        audit_tokens_with_provenance(
            &[original],
            &[selected],
            &[],
            &OperandDefinitions {
                arithmetic: vec![first, other],
                ..Default::default()
            },
            &[],
            true,
        )
    };
    let translated = verify(second);
    assert!(translated.is_clean(true));
    assert_eq!(translated.translated_count(), 1);
    assert_eq!(translated.preserved_count(), 0);
    for forged in [
        ExactDefinition {
            scalar_type: ty(32),
            ..second
        },
        ExactDefinition {
            token: first.token,
            ..second
        },
        ExactDefinition {
            token: ExactOperationTokenRecord {
                operator: ExactArithmeticKind::Subtract,
                ..second.token
            },
            ..second
        },
        ExactDefinition {
            token: ExactOperationTokenRecord {
                right_value: Some(value(6)),
                ..second.token
            },
            ..second
        },
    ] {
        assert_eq!(verify(forged).silent_substitution_count(), 1);
    }
}

#[test]
fn sibling_forwarded_values_share_canonical_root_without_reversing_edges() {
    let machine = MachineId::new(1).unwrap();
    let value = |index| ValueId::new(index).unwrap();
    let root = value(3);
    let header_read = value(5);
    let body_read = value(12);
    let other_root = value(9);
    let token = |right| ExactOperationTokenRecord {
        machine,
        operator: ExactArithmeticKind::Add,
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([11; 32]),
        left_value: Some(value(2)),
        right_value: Some(right),
    };
    let compare = |forwarded, expected, selected| {
        let inputs = OperandDefinitions {
            forwarded,
            ..Default::default()
        };
        audit_tokens_with_provenance(
            &[token(expected)],
            &[token(selected)],
            &[],
            &inputs,
            &[],
            true,
        )
    };
    let siblings = vec![(machine, header_read, root), (machine, body_read, root)];
    for (expected, selected) in [(body_read, header_read), (header_read, body_read)] {
        let accepted = compare(siblings.clone(), expected, selected);
        assert!(accepted.is_clean(true));
        assert_eq!(accepted.translated_count(), 1);
    }
    for (expected, selected) in [(root, header_read), (root, body_read)] {
        assert_eq!(
            compare(siblings.clone(), expected, selected).silent_substitution_count(),
            1
        );
    }
    let ambiguous = vec![
        (machine, header_read, root),
        (machine, header_read, other_root),
        (machine, body_read, root),
    ];
    assert_eq!(
        compare(ambiguous, body_read, header_read).silent_substitution_count(),
        1
    );
}

#[test]
fn repeated_field_reads_cross_pure_scalar_ops_and_stop_at_memory_or_ownership_effects() {
    use legalized_operations::LegalizedExactIntegerOperator;
    use semantic_vocabulary::{IntegerValue, PlaceId};
    let machine = MachineId::new(1).unwrap();
    let field = |value, identity| {
        read_word(
            value,
            LegalizedScalarInstructionKind::PrimitiveScalarRead {
                source: PlaceId::new(1).unwrap(),
                path: vec![StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(identity),
                )]
                .into(),
                storage_scalar: u64_scalar(),
                indices: vec![].into(),
            },
        )
    };
    let collect = |rows: &[_]| {
        let mut forwarded = Vec::new();
        let mut slab = legalized_operations::LegalizedSlab::default();
        for row in rows {
            slab.push(row);
        }
        slab.finish_block();
        collect_field_reads(machine, slab.rows(0), &mut forwarded);
        forwarded
    };
    let constant = read_word(
        2,
        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(3993025615)),
    );
    let exact_mul = read_word(
        3,
        LegalizedScalarInstructionKind::ExactBinary {
            operator: LegalizedExactIntegerOperator::Multiply,
            left: ValueId::new(1).unwrap(),
            right: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
        },
    );
    let wrapping_add = read_word(
        4,
        LegalizedScalarInstructionKind::WrappingAdd {
            left: ValueId::new(3).unwrap(),
            right: ValueId::new(2).unwrap(),
        },
    );
    // Positive twin: pure scalar operations with empty ownership cannot mutate
    // any structural field, so the later read forwards to the original read.
    assert_eq!(
        collect(&[field(1, 0), constant, exact_mul, wrapping_add, field(5, 0)]),
        vec![(machine, ValueId::new(5).unwrap(), ValueId::new(1).unwrap())]
    );
    // Negative twins: any memory write, fence, or ownership event must break the run.
    let write = read_word(
        2,
        LegalizedScalarInstructionKind::ByteSequenceWrite {
            destination: terminal_psi::StructuralArgument::whole(
                PlaceId::new(2).unwrap(),
                terminal_psi::StructuralAccess::MutableBorrow,
            ),
            indices: vec![].into(),
            index: ValueId::new(4).unwrap(),
            value: ValueId::new(5).unwrap(),
            length: ValueId::new(6).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
        },
    );
    assert!(collect(&[field(1, 0), write, field(5, 0)]).is_empty());

    let mut owned_scalar = read_word(
        2,
        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
    );
    owned_scalar.ownership =
        std::sync::Arc::from([operation_evidence::provenance::OwnershipEvent::Cleanup(
            vec![],
        )]);
    assert!(collect(&[field(1, 0), owned_scalar, field(5, 0)]).is_empty());
}

#[test]
fn multiply_can_reuse_only_the_same_unchanged_copy_field() {
    use semantic_vocabulary::PlaceId;
    let machine = MachineId::new(1).unwrap();
    let value = |index| ValueId::new(index).unwrap();
    let field = |result, identity| {
        read_word(
            result,
            LegalizedScalarInstructionKind::PrimitiveScalarRead {
                source: PlaceId::new(1).unwrap(),
                path: vec![StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(identity),
                )]
                .into(),
                storage_scalar: u64_scalar(),
                indices: vec![].into(),
            },
        )
    };
    let multiply = |count| ExactOperationTokenRecord {
        machine,
        operator: ExactArithmeticKind::Multiply,
        obligation: ObligationId::new(16).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([16; 32]),
        left_value: Some(value(count)),
        right_value: Some(value(70)),
    };
    let direct = |result, identity| {
        read_word(
            result,
            LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                source: terminal_psi::StructuralArgument::whole(
                    PlaceId::new(1).unwrap(),
                    terminal_psi::StructuralAccess::SharedBorrow,
                ),
                case: None,
                field: semantic_vocabulary::StructuralFieldId::new(identity).unwrap(),
            },
        )
    };
    let audit = |first, second| {
        let mut slab = legalized_operations::LegalizedSlab::default();
        slab.push(&first);
        slab.push(&second);
        slab.finish_block();
        let mut definitions = OperandDefinitions::default();
        collect_field_reads(machine, slab.rows(0), &mut definitions.repeated_fields);
        audit_tokens_with_provenance(
            &[multiply(67)],
            &[multiply(68)],
            &[],
            &definitions,
            &[],
            true,
        )
    };
    for invalid in [
        audit(field(67, 0), field(68, 1)),
        audit(direct(67, 1), direct(68, 2)),
    ] {
        assert_eq!(invalid.silent_substitution_count(), 1);
    }
    for reused in [
        audit(field(67, 0), field(68, 0)),
        audit(direct(67, 1), direct(68, 1)),
    ] {
        assert!(reused.is_clean(true), "{:?}", reused.violations);
    }
}
