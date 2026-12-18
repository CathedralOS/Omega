// Unit tests verifying `overlap_range` against exhaustive direct membership across empty and
// non-empty spans.

use super::overlap_range;

#[test]
fn ordered_interval_ranges_match_direct_membership() {
    let spans = [
        (0usize, 0usize),
        (0, 2),
        (2, 2),
        (2, 2),
        (4, 7),
        (7, 7),
        (9, 10),
    ];
    for start in 0..=11 {
        for end in start + 1..=12 {
            let expected: Vec<_> = spans
                .iter()
                .enumerate()
                .filter(|(_, (span_start, span_end))| *span_end > start && *span_start < end)
                .map(|(position, _)| position)
                .collect();
            let actual: Vec<_> = overlap_range(&spans, start, end, |span| *span).collect();
            assert_eq!(actual, expected, "range {start}..{end}");
        }
    }
    assert_eq!(
        overlap_range(&[] as &[(usize, usize)], 1, 2, |span| *span),
        0..0
    );
}
