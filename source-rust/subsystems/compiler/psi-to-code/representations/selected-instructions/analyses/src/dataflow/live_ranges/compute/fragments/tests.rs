// Exhaustive bitmask tests verifying incremental `append_point` matches `fragments_from_points` and catches `PointOverflow`.

use super::{LiveRangePoint, SelectedBlockId};

#[test]
fn ordered_membership_matches_point_set_fragments() {
    for membership in 0u32..1024 {
        let points = (0..10)
            .filter(|point| membership & (1 << point) != 0)
            .map(LiveRangePoint)
            .collect::<Vec<_>>();
        let mut actual = Vec::new();
        let mut expected = Vec::new();
        for block in [SelectedBlockId(9), SelectedBlockId(2)] {
            for point in &points {
                super::append_point(0, &mut actual, block, *point).unwrap();
                super::append_point(0, &mut actual, block, *point).unwrap();
            }
            expected.extend(super::fragments_from_points(block, &points));
        }
        assert_eq!(actual, expected);
    }
    assert!(matches!(
        super::append_point(
            3,
            &mut Vec::new(),
            SelectedBlockId(0),
            LiveRangePoint(u32::MAX)
        ),
        Err(super::LiveRangeError::PointOverflow { function: 3 })
    ));
}
