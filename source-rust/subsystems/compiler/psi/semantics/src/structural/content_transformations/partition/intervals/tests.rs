// Unit tests for half-open interval conservation, overlap rejection, and empty-interval handling.

use super::{Bounds, Interval, Term};
use semantic_vocabulary::IntegerValue;

fn interval(start: u128, end: u128) -> Interval {
    (
        Term::literal(IntegerValue::Unsigned(start)),
        Term::literal(IntegerValue::Unsigned(end)),
    )
}

#[test]
fn disjoint_ranges_can_change_cuts_and_order_without_filling_the_gap() {
    let original = [interval(0, 4), interval(4, 8), interval(10, 12)];
    let returned = [
        interval(10, 11),
        interval(2, 8),
        interval(11, 12),
        interval(0, 2),
    ];
    Bounds::default().conserve(&original, &returned).unwrap();
    Bounds::default().conserve(&returned, &original).unwrap();
    let shifted = [interval(0, 8), interval(9, 11)];
    assert!(Bounds::default().conserve(&original, &shifted).is_err());
}

#[test]
fn an_overlapping_cover_cannot_certify_itself() {
    let overlaps = [interval(0, 5), interval(3, 8)];
    assert!(Bounds::default().conserve(&overlaps, &overlaps).is_err());
}

#[test]
fn empty_pieces_have_no_required_location() {
    let inputs = [interval(9, 9), interval(1, 3)];
    let outputs = [interval(1, 2), interval(2, 3), interval(100, 100)];
    Bounds::default().conserve(&inputs, &outputs).unwrap();
}
