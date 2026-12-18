// Randomized cross-check verifying `intersect_candidates` agrees with naive
// sorted-set retention across varying candidate list counts and sizes.

use super::intersect_candidates;
use register_model::RegisterViewId;

#[test]
fn candidate_intersection_matches_set_retain() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |bound: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % bound
    };
    for _ in 0..300 {
        let lists = (0..next(6) + 1)
            .map(|_| {
                let mut list = (0..next(12))
                    .map(|_| RegisterViewId(next(16) as u16))
                    .collect::<Vec<_>>();
                list.sort();
                list.dedup();
                list
            })
            .collect::<Vec<_>>();
        let mut expected = lists[0].clone();
        for list in &lists[1..] {
            expected.retain(|candidate| list.binary_search(candidate).is_ok());
        }
        let mut actual = intersect_candidates(&lists[0], lists[1..].iter().map(Vec::as_slice));
        actual.sort();
        actual.dedup();
        assert_eq!(actual, expected);
    }
}
