// Physical half-open bit-interval overlap detection enforcing that only distinct fields within one overlay group may share bits.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FieldBits<F> {
    pub start: u128, // Inclusive physical bit offset.
    pub end: u128, // Exclusive physical bit offset; spans with `start >= end` are empty and ignored.
    pub field: F,
    pub group: Option<u64>, // `None` forbids sharing bits with any other field.
}

/// Return the owners of the first unintended overlap. An allowed intersection
/// can sit inside a wider field, so adjacent entries alone cannot decide this.
pub fn conflicting_fields<F: Copy + Eq>(bits: &mut [FieldBits<F>]) -> Option<(F, F)> {
    if bits.len() <= 1 {
        return None;
    }
    if !bits.is_sorted_by_key(|span| (span.start, span.end)) {
        bits.sort_unstable_by_key(|span| (span.start, span.end));
    }
    for (first_index, first_span) in bits.iter().enumerate() {
        if first_span.start >= first_span.end {
            continue;
        }
        for second_span in bits[first_index + 1..]
            .iter()
            .take_while(|second_span| second_span.start < first_span.end)
        {
            if second_span.start < second_span.end
                && (first_span.field == second_span.field
                    || first_span.group.is_none()
                    || first_span.group != second_span.group)
            {
                return Some((first_span.field, second_span.field));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_intersections_check_both_owners_and_allow_empty_fields() {
        let span = |start, end, field, group| FieldBits {
            start,
            end,
            field,
            group,
        };
        let wide = span(0, 32, 1, Some(0));
        let low = span(0, 8, 2, Some(0));
        let high = span(16, 24, 3, Some(0));
        assert_eq!(
            conflicting_fields(&mut [high, wide, low, span(2, 2, 4, None)]),
            None
        );
        // Already-sorted inputs take the no-sort fast path and still skip empty spans.
        assert_eq!(
            conflicting_fields(&mut [low, wide, span(2, 2, 4, None), high]),
            None
        );
        assert_eq!(
            conflicting_fields(&mut [
                high,
                low,
                FieldBits {
                    group: None,
                    ..wide
                }
            ]),
            Some((2, 1))
        );
        assert_eq!(
            conflicting_fields(&mut [
                wide,
                low,
                FieldBits {
                    group: Some(1),
                    ..high
                }
            ]),
            Some((1, 3))
        );
        assert_eq!(
            conflicting_fields(&mut [wide, FieldBits { field: 1, ..high }]),
            Some((1, 1))
        );
    }
}
