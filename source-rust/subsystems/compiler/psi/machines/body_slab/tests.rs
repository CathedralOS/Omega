use super::{
    BlockFields, CallPayload, MachineBodySpan, OperationHeader, ResultFields, TermPayload,
    WaveBodyBuilder, WaveBodySlab, cold_fixtures, fixtures,
};
use crate::{Block, OperationKind, Terminator};
use semantic_vocabulary::{
    CallableContractId, IeeeFloatFormat, IntegerSign, IntegerType, ScalarType,
};

fn single_machine(blocks: &[Block]) -> (WaveBodySlab, MachineBodySpan) {
    let mut builder = WaveBodyBuilder::new(0);
    let span = builder.push_blocks(blocks);
    (builder.finish(), span)
}

#[test]
fn every_body_row_round_trips() {
    let blocks = fixtures::blocks();
    let (slab, span) = single_machine(&blocks);
    assert_eq!(slab.wide_scalar_types.len(), 1);
    assert_eq!(slab.blocks(span).len(), 11);
    assert_eq!(slab.ops(span).len(), 121);
    let mut tags = [false; u8::MAX as usize + 1];
    for (slot, block) in blocks.iter().enumerate() {
        let row = &slab.blocks(span)[slot];
        let term = slab.terminator(row);
        assert_eq!(term.term_tag().unwrap() as u8, term.tag);
        assert_eq!(
            term.direct_callee(&slab),
            if let crate::Terminator::InvokeNoNormal { callee, .. } = block.terminator {
                Some(callee)
            } else {
                None
            }
        );
        let mut targets = Vec::new();
        term.visit_successor_targets(&slab, |target| targets.push(target));
        assert_eq!(
            targets,
            block.terminator.successor_target_iter().collect::<Vec<_>>()
        );
        let mut roots = Vec::new();
        term.visit_execution_storage_roots(&slab, |root| roots.push(root));
        assert_eq!(
            roots,
            block
                .terminator
                .execution_storage_uses()
                .iter()
                .map(|projection| projection.root)
                .collect::<Vec<_>>()
        );
        let rows = slab.block_ops(row);
        assert_eq!(rows.len(), block.operations.len());
        for (row, original) in rows.iter().zip(&block.operations) {
            assert!(!std::mem::replace(&mut tags[row.tag as usize], true));
            assert_eq!(row.op_tag().unwrap() as u8, row.tag);
            assert_eq!(row.direct_callee(&slab), original.kind.direct_callee());
            assert_eq!(
                row.boundary_callee(&slab),
                if let crate::OperationKind::BoundaryCall { boundary, .. } = original.kind {
                    Some(boundary)
                } else {
                    None
                }
            );
            assert_eq!(row.structural_result(&slab), original.result.structural());
            assert_eq!(
                row.has_static_reach_binding(&slab),
                original.static_reach_binding.is_some()
            );
            let mut roots = Vec::new();
            row.visit_storage_root_uses(&slab, |root| roots.push(root));
            let expected: Vec<_> = original
                .kind
                .storage_uses()
                .into_iter()
                .filter_map(|(usage, _)| {
                    use crate::StructuralStorageUse::*;
                    match usage {
                        Place(root) | Canonical { root, .. } | ObservedField { root, .. } => {
                            Some(root)
                        }
                        Projection(value)
                        | Element {
                            descriptor: value, ..
                        } => Some(value.root),
                        Type(_) => None,
                    }
                })
                .collect();
            assert_eq!(roots, expected, "{:?}", row.op_tag());
            assert_eq!(row.decode_operation(&slab), *original);
        }
    }
    // The fixtures must cover every defined local tag exactly once, including
    // after adding or retiring operations in the row table.
    for tag in 0..=u8::MAX {
        let row = super::OpRow {
            tag,
            ..slab.ops(span)[0]
        };
        assert_eq!(tags[usize::from(tag)], row.op_tag().is_some(), "tag {tag}");
    }
    assert_eq!(slab.materialize_blocks(span), blocks);
}
#[test]
fn parameter_count_escape_preserves_next_block() {
    let mut blocks = fixtures::blocks();
    let scalar = blocks[2].parameters[0];
    blocks[1].parameters = vec![scalar; usize::from(u16::MAX) + 1].into();
    // The escape is keyed by position in the wave, so test it behind another machine.
    let mut builder = WaveBodyBuilder::new(0);
    let first = builder.push_blocks(&blocks[3..]);
    let second = builder.push_blocks(&blocks);
    let slab = builder.finish();
    assert_eq!(slab.materialize_blocks(first), blocks[3..]);
    assert_eq!(slab.materialize_blocks(second), blocks);
}
#[test]
fn concrete_types_are_inline() {
    let mut slab = WaveBodySlab::default();
    for scalar in [
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ScalarType::boolean_storage_type(4096).unwrap(),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ScalarType::Callable(CallableContractId::new(7).unwrap()),
        ScalarType::Integer(IntegerType::address(64).unwrap()),
        ScalarType::Integer(IntegerType::unbounded(IntegerSign::Signed)),
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 4096).unwrap()),
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 1).unwrap()),
    ] {
        let compact = slab.pack_scalar(scalar, 0);
        assert_eq!(compact.0 >> 31, 0);
        assert_eq!(compact.decode(&slab), scalar);
    }
    let wide = ScalarType::Callable(CallableContractId::new(u64::MAX).unwrap());
    assert_eq!(slab.pack_scalar(wide, 0).decode(&slab), wide);
}

#[test]
fn integer_storage_preserves_sign_and_high_bits() {
    use crate::{Block, Operation, OperationKind, OperationResult, Terminator};
    use semantic_vocabulary::{BlockId, EdgeId, IntegerValue, OperationId};
    let mut block = Block::plain(
        BlockId::new(1).unwrap(),
        vec![],
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Default::default(),
        },
    );
    block.operations = [
        IntegerValue::Signed(i64::MIN.into()),
        IntegerValue::Unsigned(u64::MAX.into()),
        IntegerValue::Signed(i128::from(i64::MAX) + 1),
        IntegerValue::Unsigned(u128::MAX),
    ]
    .into_iter()
    .enumerate()
    .map(|(slot, value)| {
        Operation::unsuspended(
            OperationId::new(slot as u64 + 1).unwrap(),
            OperationResult::Unit,
            OperationKind::IntegerConstant { value },
        )
    })
    .collect();
    let (slab, span) = single_machine(std::slice::from_ref(&block));
    assert_eq!(slab.i128_consts.len(), 2);
    assert_eq!(slab.materialize_blocks(span), [block]);
}

#[test]
fn corrupt_tags_and_recycled_columns() {
    let blocks = fixtures::blocks();
    let (mut slab, _) = single_machine(&blocks);
    let capacity = slab.ops.capacity();
    slab.ops[0].tag = u8::MAX;
    slab.blocks[0].term.tag = u8::MAX;
    assert!(slab.ops[0].op_tag().is_none());
    assert!(slab.blocks[0].term.term_tag().is_none());
    let mut builder = WaveBodyBuilder::recycle(7, slab);
    let span = builder.push_blocks(&blocks);
    assert_eq!((span.slab, span.blocks_start, span.ops_start), (7, 0, 0));
    let slab = builder.finish();
    assert_eq!(slab.materialize_blocks(span), blocks);
    assert_eq!(slab.ops.capacity(), capacity);
}

#[test]
fn machines_in_one_wave_keep_separate_rows() {
    let bodies = [
        fixtures::blocks(),
        Vec::new(),
        cold_fixtures::cold_blocks(),
        fixtures::blocks_with_type(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
        fixtures::blocks(),
    ];
    let mut builder = WaveBodyBuilder::new(3);
    let spans: Vec<_> = bodies
        .iter()
        .map(|blocks| builder.push_blocks(blocks))
        .collect();
    let slab = std::sync::Arc::new(builder.finish());
    let (mut blocks_end, mut ops_end) = (0, 0);
    for (span, blocks) in spans.iter().zip(&bodies) {
        assert_eq!(
            (span.slab, span.blocks_start, span.ops_start),
            (3, blocks_end, ops_end)
        );
        blocks_end += span.blocks_len;
        ops_end += span.ops_len;
        assert_eq!(slab.materialize_blocks(*span), *blocks);
        // Block and operation order are the source order.
        let operation_ids: Vec<_> = slab
            .ops(*span)
            .iter()
            .map(|row| row.header(&slab).id)
            .collect();
        let expected: Vec<_> = blocks
            .iter()
            .flat_map(|block| block.operations.iter().map(|operation| operation.id))
            .collect();
        assert_eq!(operation_ids, expected);
    }
    assert_eq!(slab.blocks.len(), blocks_end as usize);
    assert_eq!(slab.ops.len(), ops_end as usize);
}

#[test]
fn cold_fixtures_fill_the_rare_columns() {
    let (slab, span) = single_machine(&cold_fixtures::cold_blocks());
    for filled in [
        slab.receipts.len(),
        slab.evidence.len(),
        slab.derivations.len(),
        slab.domains.len(),
        slab.bytes.len(),
        slab.scalar_fields.len(),
        slab.record_fields.len(),
        slab.canonical_paths.len(),
        slab.cleanup.len(),
        slab.claims.len(),
        slab.cases.len(),
        slab.returned_claims.len(),
        slab.guards.len(),
    ] {
        assert_ne!(filled, 0);
    }
    assert_eq!(slab.ops(span).len(), 7);
}

/// Rows built from spans must equal rows packed from the block they describe.
#[test]
fn streamed_rows_match_packed_blocks() {
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, ValueId};
    let value = |raw| ValueId::new(raw).unwrap();
    let header = |raw| OperationHeader {
        id: OperationId::new(raw).unwrap(),
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        result: ResultFields::Unit,
    };
    let add = OperationKind::WrappingIntegerAdd {
        left: value(1),
        right: value(u64::MAX),
    };
    let edge = EdgeId::new(u64::MAX).unwrap();
    let target = BlockId::new(1).unwrap();
    let callee = MachineId::new(9).unwrap();
    let mut block = Block::plain(
        target,
        vec![],
        Terminator::Jump {
            edge,
            target,
            arguments: vec![value(5)].into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: Default::default(),
            cleanup_actions: Default::default(),
        },
    );
    block.operations = vec![
        header(1).into_operation(add.clone()),
        header(2).into_operation(OperationKind::Call {
            callee,
            arguments: vec![value(3), value(4)].into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        }),
    ]
    .into();
    let (packed, packed_span) = single_machine(std::slice::from_ref(&block));

    let mut builder = WaveBodyBuilder::new(0);
    builder.begin_machine();
    let row = builder.operation_row(header(1), &add);
    builder.push_op_row(row);
    let payload = CallPayload::Call {
        callee,
        arguments: builder.append(&[value(3), value(4)]),
        erased_arguments: Default::default(),
        erased_proof_arguments: Default::default(),
        requirement_obligations: Default::default(),
        crash_continuations: Default::default(),
    };
    let row = builder.payload_operation_row(header(2), payload);
    builder.push_op_row(row);
    let payload = TermPayload::Jump {
        target,
        arguments: builder.append(&[value(5)]),
        erased_arguments: Default::default(),
        erased_proof_arguments: Default::default(),
        structural_arguments: Default::default(),
        cleanup_actions: Default::default(),
    };
    let term = builder.payload_terminator_row(edge.get(), payload);
    builder.finish_block(
        BlockFields {
            id: target,
            parameters: &[],
            structural_parameters: &[],
            erased_scalar_formals: &[],
            erased_proof_formals: &[],
            assembly_exit: None,
        },
        term,
    );
    let span = builder.finish_machine();
    let streamed = builder.finish();
    assert_eq!(span, packed_span);
    assert_eq!(streamed.ops(span), packed.ops(packed_span));
    assert_eq!(streamed.blocks(span), packed.blocks(packed_span));
    assert_eq!(streamed.materialize_blocks(span), [block]);
}

#[test]
#[should_panic(expected = "body span belongs to another wave")]
fn a_span_from_another_wave_is_refused() {
    let (_, span) = single_machine(&fixtures::blocks());
    WaveBodyBuilder::new(1).finish().blocks(span);
}

#[test]
#[should_panic(expected = "unfinished block")]
fn a_machine_cannot_end_inside_a_block() {
    let blocks = fixtures::blocks();
    let operation = &blocks[0].operations[0];
    let mut builder = WaveBodyBuilder::new(0);
    builder.push_operation(operation.into(), &operation.kind);
    builder.finish_machine();
}

#[test]
#[should_panic(expected = "unfinished machine body")]
fn an_unfinished_machine_cannot_be_published() {
    let blocks = fixtures::blocks();
    let operation = &blocks[0].operations[0];
    let mut builder = WaveBodyBuilder::new(0);
    builder.push_operation(operation.into(), &operation.kind);
    builder.finish();
}

#[test]
fn wave_body_table_packs_queries_and_clears_blocks_on_psi() {
    use super::WaveBodyTable;
    use crate::{MachineContract, Psi, RegisterTargetApplicability, TerminalMachine};
    use semantic_vocabulary::{BlockId, ContractId, MachineId};
    use std::sync::Arc;

    let empty = Psi::declarations();
    assert!(empty.wave_bodies.is_empty());
    assert!(empty.machine_body_slab(MachineBodySpan::EMPTY).is_none());
    assert!(empty.machine_body_span(0).is_none());
    assert!(empty.machine_body(0).is_none());
    assert!(!empty.machine_has_body(0));
    assert_eq!(empty.operation_count(), 0);

    let make_machine = |id: u64, blocks: Vec<Block>| TerminalMachine {
        call_formations: Default::default(),
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: MachineId::new(id).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: blocks.into(),
        contract: MachineContract::empty(ContractId::new(id).unwrap()),
    };

    let rich_blocks = fixtures::blocks();
    let expected_ops: u64 = rich_blocks
        .iter()
        .map(|block| block.operations.len() as u64)
        .sum();
    assert_eq!(expected_ops, 121);

    let mut module = Psi::for_entry(MachineId::new(1).unwrap());
    module.machines.push(make_machine(1, rich_blocks.clone()));
    module.machines.push(make_machine(2, Vec::new()));

    assert_eq!(module.operation_count(), expected_ops);
    assert!(module.machine_has_body(0));
    assert!(!module.machine_has_body(1));

    let mut packed = module.clone();
    packed.pack_wave_bodies();
    assert!(!packed.wave_bodies.is_empty());
    assert_eq!(packed.wave_bodies.slabs().len(), 1);
    assert_eq!(packed.wave_bodies.spans().len(), 2);
    assert_eq!(packed.operation_count(), expected_ops);
    assert!(packed.machine_has_body(0));
    assert!(!packed.machine_has_body(1));
    assert!(!packed.machines[0].blocks.is_empty());

    let (slab0, span0) = packed.machine_body(0).expect("slot 0 body");
    assert_eq!(slab0.index(), 0);
    assert!(!span0.is_empty());
    assert!(packed.machine_body_slab(span0).is_some());
    assert_eq!(slab0.materialize_blocks(span0), rich_blocks);
    assert!(packed.machine_body_span(1).unwrap().is_empty());

    // Clone shares Arc (fast PartialEq) and independent pack matches structurally.
    let cloned = packed.clone();
    assert_eq!(packed, cloned);
    let mut repacked = module.clone();
    repacked.pack_wave_bodies();
    assert_eq!(packed.wave_bodies, repacked.wave_bodies);

    // Clearing blocks preserves body presence, op count, and materialized blocks.
    let mut cleared = module.clone();
    cleared.pack_wave_bodies_and_clear_blocks();
    assert!(cleared.machines[0].blocks.is_empty());
    assert!(cleared.machines[1].blocks.is_empty());
    assert!(cleared.machine_has_body(0));
    assert!(!cleared.machine_has_body(1));
    assert_eq!(cleared.operation_count(), expected_ops);
    assert_eq!(
        cleared.wave_bodies.materialize_blocks(0).unwrap(),
        rich_blocks
    );

    // Multi-wave table routes each machine slot to its owning slab.
    let mut wave0 = WaveBodyBuilder::new(0);
    let s0 = wave0.push_blocks(&rich_blocks);
    let mut wave1 = WaveBodyBuilder::new(1);
    let s1 = wave1.push_blocks(&rich_blocks);
    let multi = WaveBodyTable::from_parts(
        vec![Arc::new(wave0.finish()), Arc::new(wave1.finish())],
        vec![s0, s1],
    );
    assert_eq!(multi.machine_body(0).unwrap().0.index(), 0);
    assert_eq!(multi.machine_body(1).unwrap().0.index(), 1);
    assert_eq!(multi.materialize_blocks(1).unwrap(), rich_blocks);
}
