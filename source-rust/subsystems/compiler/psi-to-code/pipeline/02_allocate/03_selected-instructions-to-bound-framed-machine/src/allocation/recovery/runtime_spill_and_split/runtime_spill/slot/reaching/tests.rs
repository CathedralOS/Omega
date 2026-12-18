// Unit tests for multi-word reaching-definition propagation across cyclic CFG joins.

use super::*;
#[test]
fn cyclic_joins_preserve_definition_bits_across_word_boundaries() {
    let entries = DefinitionEntries::compute(
        130,
        &[Some(0), Some(65), Some(129), None],
        &[vec![3], vec![3], vec![3], vec![0, 1, 2]],
    );
    let mut state = entries.scratch();
    for block in 0..4 {
        entries.copy_into(block, &mut state);
        assert_eq!(members(&state).collect::<Vec<_>>(), vec![0, 65, 129]);
    }
    let entries = DefinitionEntries::compute(
        65,
        &[Some(63), None, Some(64), None],
        &[vec![1], vec![2], vec![3], vec![]],
    );
    for (block, expected) in [vec![], vec![63], vec![63], vec![64]]
        .into_iter()
        .enumerate()
    {
        entries.copy_into(block, &mut state[..2]);
        assert_eq!(members(&state[..2]).collect::<Vec<_>>(), expected);
    }
}
