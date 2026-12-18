// Unit tests for `ForeignCallOperands` dispatch-slot indexing and private-callback skipping.

use super::ForeignCallOperands;
use calling_conventions::{ValuePlacement, ValueShape};

#[test]
fn the_table_keeps_its_position_among_semantic_and_private_arguments() {
    let placement = |width| ValuePlacement {
        shape: ValueShape::integer(width, 1),
        locations: Vec::new(),
    };
    let parameters = [placement(1), placement(2), placement(4), placement(8)];
    let dispatch = placement(8);
    let placements = ForeignCallOperands {
        dispatch: Some((2, dispatch.clone())),
        parameters: &parameters,
    };
    assert_eq!(
        placements.iter().collect::<Vec<_>>(),
        [
            &parameters[0],
            &parameters[1],
            &dispatch,
            &parameters[2],
            &parameters[3]
        ]
    );
    assert_eq!(placements.native_ordinal(2), None);
    assert_eq!(placements.native_ordinal(3), Some(2));
    assert_eq!(placements.semantic_positions(&[0, 1, 4]), Some(vec![2, 3]));
    assert!(placements.semantic_positions(&[2]).is_none());
    assert!(placements.semantic_positions(&[0, 0]).is_none());
    assert!(placements.semantic_positions(&[5]).is_none());

    let passed = ForeignCallOperands {
        dispatch: None,
        parameters: &parameters,
    };
    assert_eq!(passed.semantic_positions(&[]), Some(vec![0, 1, 2, 3]));
    assert_eq!(passed.semantic_positions(&[0, 1]), Some(vec![2, 3]));
    assert_eq!(passed.semantic_positions(&[0, 3]), Some(vec![1, 2]));
    assert_eq!(passed.semantic_positions(&[0, 1, 2, 3]), Some(Vec::new()));
    assert!(passed.semantic_positions(&[2, 1]).is_none());
    assert_eq!(passed.native_ordinal(2), Some(2));
}
