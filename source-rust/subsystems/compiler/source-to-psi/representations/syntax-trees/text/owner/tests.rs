// Unit tests for `SyntaxTextOwner` generation isolation, sorted deduplicating merges
// (`retain_from` and `adopt`), and zero-reallocation subset merges.

use crate::text_owner::{SyntaxTextContext, SyntaxTextOwner};
use std::sync::Arc;

#[test]
fn adoption_keeps_independent_page_identities_and_moves_source_ownership() {
    let text: Arc<str> = Arc::from("retained");
    let mut destination = SyntaxTextOwner::default();
    let first = destination.retain(Arc::from("original"));
    let mut source = SyntaxTextOwner::default();
    let second = source.retain(text.clone());
    destination.adopt(source);
    assert_eq!(Arc::strong_count(&text), 2, "adoption moves the owner");
    assert_eq!(destination.source_text(first), "original");
    assert_eq!(destination.source_text(second), "retained");
}

#[test]
#[should_panic(expected = "does not belong to this forest")]
fn unrelated_forest_cannot_resolve_a_name_page() {
    let mut source = SyntaxTextOwner::default();
    let handle = source.retain(Arc::from("owned"));
    SyntaxTextOwner::default().source_text(handle);
}

#[test]
fn interleaved_and_overlapping_merges_preserve_sorted_order_and_move_ownership() {
    let mut left = SyntaxTextOwner::default();
    let mut right = SyntaxTextOwner::default();
    let a: Arc<str> = Arc::from("alpha");
    let b: Arc<str> = Arc::from("beta");
    let c: Arc<str> = Arc::from("gamma");
    let d: Arc<str> = Arc::from("delta");

    // Interleave generation acquisition between left and right
    let h_a = left.retain(a.clone());
    let h_b = right.retain(b.clone());
    let h_c = left.retain(c.clone());
    let h_d = right.retain(d.clone());

    // Retain a shared copy first so overlapping generations are deduplicated cleanly
    let mut cloned = left.clone();
    cloned.retain_from(&right);
    cloned.retain_from(&left);
    assert_eq!(cloned.source_text(h_a), "alpha");
    assert_eq!(cloned.source_text(h_b), "beta");
    assert_eq!(cloned.source_text(h_c), "gamma");
    assert_eq!(cloned.source_text(h_d), "delta");
    drop(cloned);

    // Adopt moves ownership without keeping extra Arc clones alive
    left.adopt(right);
    assert_eq!(Arc::strong_count(&a), 2);
    assert_eq!(Arc::strong_count(&b), 2);
    assert_eq!(Arc::strong_count(&c), 2);
    assert_eq!(Arc::strong_count(&d), 2);
    assert_eq!(left.source_text(h_a), "alpha");
    assert_eq!(left.source_text(h_b), "beta");
    assert_eq!(left.source_text(h_c), "gamma");
    assert_eq!(left.source_text(h_d), "delta");
}

#[test]
fn retaining_or_adopting_a_subset_keeps_the_existing_source_storage() {
    let mut destination = SyntaxTextOwner::default();
    let first = destination.retain(Arc::from("first"));
    let mut subset = SyntaxTextOwner::default();
    let middle = subset.retain(Arc::from("middle"));
    destination.retain_from(&subset);
    let last = destination.retain(Arc::from("last"));
    let storage = destination.sources.as_ptr();

    destination.retain_from(&subset);
    assert_eq!(destination.sources.as_ptr(), storage);
    subset.retain_from(&destination);
    destination.adopt(subset);
    assert_eq!(destination.sources.as_ptr(), storage);
    assert_eq!(destination.sources.len(), 3);
    assert_eq!(destination.source_text(first), "first");
    assert_eq!(destination.source_text(middle), "middle");
    assert_eq!(destination.source_text(last), "last");
}

#[test]
fn every_small_owner_union_keeps_unique_generations_in_order() {
    let mut original = SyntaxTextOwner::default();
    for text in ["first", "", "third", "fourth"] {
        original.retain(Arc::from(text));
    }
    let subset = |mask: usize| {
        let mut owner = original.clone();
        let mut bit = 1;
        owner.sources.retain(|_| {
            let keep = mask & bit != 0;
            bit <<= 1;
            keep
        });
        owner
    };
    for left in 0..16 {
        for right in 0..16 {
            let mut retained = subset(left);
            let mut adopted = retained.clone();
            let incoming = subset(right);
            retained.retain_from(&incoming);
            adopted.adopt(incoming);
            let expected = subset(left | right);
            for owner in [retained, adopted] {
                assert_eq!(owner.sources.len(), expected.sources.len());
                for (actual, source) in owner.sources.iter().zip(&expected.sources) {
                    assert_eq!(actual.generation, source.generation);
                    assert!(Arc::ptr_eq(&actual.text, &source.text));
                }
            }
        }
    }
}
