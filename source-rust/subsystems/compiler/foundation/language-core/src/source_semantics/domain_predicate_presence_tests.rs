// Unit tests pinning the default variant and canonical wire strings of
// `DomainPredicatePresence`.

use super::DomainPredicatePresence;

#[test]
fn absence_and_presence_preserve_canonical_encoding_tags() {
    assert_eq!(
        DomainPredicatePresence::default(),
        DomainPredicatePresence::Absent
    );
    assert!(!DomainPredicatePresence::Absent.is_present());
    assert!(DomainPredicatePresence::Present.is_present());
    assert_eq!(DomainPredicatePresence::Absent.as_str(), "bodyless");
    assert_eq!(DomainPredicatePresence::Present.as_str(), "present");
}
