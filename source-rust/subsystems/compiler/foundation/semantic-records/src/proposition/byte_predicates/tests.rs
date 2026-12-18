// Exhaustive soundness tests for `ByteSequencePredicateSet` concatenation and
// subslice transfer rules.

use super::*;

#[test]
fn concatenation_predicates_hold_for_the_completed_bytes() {
    let samples = [b"".as_slice(), b"alpha", b"\0", &[0xff], "Ã©".as_bytes()];
    let predicates_for = |bytes: &[u8]| {
        let mut predicates = ByteSequencePredicateSet::EMPTY;
        for predicate in ByteSequencePredicate::ALL {
            if predicate.holds_for(bytes) {
                predicates.insert(predicate);
            }
        }
        predicates
    };
    for left in samples {
        for right in samples {
            let completed = [left, right].concat();
            assert!(
                predicates_for(left)
                    .concatenation(predicates_for(right))
                    .holds_for(&completed)
            );
        }
    }
}

#[test]
fn concatenation_preserves_nonempty_from_either_operand() {
    let mut nonempty = ByteSequencePredicateSet::EMPTY;
    nonempty.insert(ByteSequencePredicate::NonEmpty);
    for (left, right, expected) in [
        (nonempty, ByteSequencePredicateSet::EMPTY, true),
        (ByteSequencePredicateSet::EMPTY, nonempty, true),
        (nonempty, nonempty, true),
        (
            ByteSequencePredicateSet::EMPTY,
            ByteSequencePredicateSet::EMPTY,
            false,
        ),
    ] {
        assert_eq!(left.concatenation(right).implies(nonempty), expected);
    }
    for predicate in [
        ByteSequencePredicate::ValidUtf8,
        ByteSequencePredicate::NoNul,
        ByteSequencePredicate::AsciiOnly,
    ] {
        let mut required = ByteSequencePredicateSet::EMPTY;
        required.insert(predicate);
        assert!(!required.concatenation(nonempty).implies(required));
        assert!(!nonempty.concatenation(required).implies(required));
    }
}

#[test]
fn subslice_predicates_hold_for_every_window_including_empty_and_split_utf8() {
    for bytes in [b"A\0Z".as_slice(), b"alpha", "Ã©".as_bytes(), b"", &[0xff]] {
        let mut source = ByteSequencePredicateSet::EMPTY;
        for predicate in ByteSequencePredicate::ALL {
            if predicate.holds_for(bytes) {
                source.insert(predicate);
            }
        }
        let result = source.subslice();
        assert!(!result.predicates().any(|predicate| matches!(
            predicate,
            ByteSequencePredicate::ValidUtf8 | ByteSequencePredicate::NonEmpty
        )));
        for start in 0..=bytes.len() {
            for end in start..=bytes.len() {
                assert!(result.holds_for(&bytes[start..end]));
            }
        }
        for predicate in [
            ByteSequencePredicate::NoNul,
            ByteSequencePredicate::AsciiOnly,
        ] {
            assert_eq!(
                result.predicates().any(|candidate| candidate == predicate),
                source.predicates().any(|candidate| candidate == predicate)
            );
        }
    }
}
