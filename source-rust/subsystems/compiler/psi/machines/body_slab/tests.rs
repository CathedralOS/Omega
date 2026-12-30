use super::{MachineBodySlab, fixtures};
use semantic_vocabulary::{
    CallableContractId, IeeeFloatFormat, IntegerSign, IntegerType, ScalarType,
};

#[test]
fn every_body_row_round_trips() {
    let blocks = fixtures::blocks();
    let slab = MachineBodySlab::from_blocks(&blocks);
    assert_eq!(slab.wide_scalar_types.len(), 1);
    assert_eq!(slab.blocks().len(), 11);
    let mut tags = [false; u8::MAX as usize + 1];
    for (slot, block) in blocks.iter().enumerate() {
        let term = &slab.blocks()[slot].term;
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
        let rows = slab.block_ops(slot);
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
            ..slab.ops()[0]
        };
        assert_eq!(tags[usize::from(tag)], row.op_tag().is_some(), "tag {tag}");
    }
    assert_eq!(slab.materialize_blocks(), blocks);
}
#[test]
fn parameter_count_escape_preserves_next_block() {
    let mut blocks = fixtures::blocks();
    let scalar = blocks[2].parameters[0];
    blocks[1].parameters = vec![scalar; usize::from(u16::MAX) + 1].into();
    assert_eq!(
        MachineBodySlab::from_blocks(&blocks).materialize_blocks(),
        blocks
    );
}
#[test]
fn concrete_types_are_inline() {
    let mut slab = MachineBodySlab::default();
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
        let compact = slab.pack_scalar(scalar);
        assert_eq!(compact.0 >> 31, 0);
        assert_eq!(compact.decode(&slab), scalar);
    }
    let wide = ScalarType::Callable(CallableContractId::new(u64::MAX).unwrap());
    assert_eq!(slab.pack_scalar(wide).decode(&slab), wide);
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
    let slab = MachineBodySlab::from_blocks(std::slice::from_ref(&block));
    assert_eq!(slab.i128_consts.len(), 2);
    assert_eq!(slab.materialize_blocks(), [block]);
}

#[test]
fn corrupt_tags_and_reused_columns() {
    let blocks = fixtures::blocks();
    let mut slab = MachineBodySlab::from_blocks(&blocks);
    let capacity = slab.ops.capacity();
    slab.ops[0].tag = u8::MAX;
    slab.blocks[0].term.tag = u8::MAX;
    assert!(slab.ops[0].op_tag().is_none());
    assert!(slab.blocks[0].term.term_tag().is_none());
    slab.clear();
    assert!(slab.ops().is_empty() && slab.blocks().is_empty());
    assert_eq!(slab.ops.capacity(), capacity);
    slab.pack_from_blocks(&blocks[..1]);
    slab.pack_from_blocks(&blocks);
    assert_eq!(slab.materialize_blocks(), blocks);
    assert_eq!(slab.ops.capacity(), capacity);
}
