use super::{MachineBodySlab, fixtures};
use semantic_vocabulary::{
    CallableContractId, IeeeFloatFormat, IntegerSign, IntegerType, ScalarType,
};

#[test]
fn every_body_row_round_trips() {
    let blocks = fixtures::blocks();
    let slab = MachineBodySlab::from_blocks(&blocks);
    assert_eq!(slab.wide_scalar_types.len(), 1);
    assert_eq!(slab.ops().len(), 122);
    assert_eq!(slab.blocks().len(), 11);
    let mut tags = [false; 122];
    for (slot, block) in blocks.iter().enumerate() {
        let rows = slab.block_ops(slot);
        assert_eq!(rows.len(), block.operations.len());
        for (row, original) in rows.iter().zip(&block.operations) {
            assert!(!std::mem::replace(&mut tags[row.tag as usize], true));
            assert_eq!(row.decode_operation(&slab), *original);
        }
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
        ScalarType::Boolean,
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
