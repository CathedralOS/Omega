// Unit tests for `RetainedArena` sharing, page boundaries, and split serialization.

use super::*;

#[test]
fn retirement_rejects_handles_from_shared_pages_and_reused_rows() {
    let mut source = RetainedArena::<u32>::new();
    let first = source.insert(7);
    let mut selected = source.clone();
    let appended = selected.insert(8);
    assert!(selected.free(first));
    selected.retire_all_retain_capacity();
    let replacement = selected.insert(9);
    assert_eq!(replacement.arena_index(), first.arena_index());
    assert!(replacement.generation() > first.generation());
    assert!(replacement.generation() > appended.generation());
    assert!(!selected.is_valid(first));
    assert!(!selected.is_valid(appended));
    assert_eq!(*source.get(first), 7);
    let retained = selected.clone();
    selected.retire_all_retain_capacity();
    let next = selected.insert(10);
    assert!(next.generation() > replacement.generation());
    assert!(!selected.is_valid(replacement));
    assert_eq!(*retained.get(replacement), 9);
}

#[test]
fn owner_boundaries_copy_only_the_rewritten_owners_rows() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Default)]
    struct Tracked(Arc<AtomicUsize>);
    impl Clone for Tracked {
        fn clone(&self) -> Self {
            self.0.fetch_add(1, Ordering::Relaxed);
            Self(Arc::clone(&self.0))
        }
    }
    let copies = Arc::new(AtomicUsize::new(0));
    let mut original = RetainedArena::new();
    let first = original.insert_many((0..3).map(|_| Tracked(Arc::clone(&copies))));
    let revision = original.revision();
    original.finish_append_page();
    assert_eq!(original.revision(), revision);
    let second = original.insert_many((0..5).map(|_| Tracked(Arc::clone(&copies))));
    original.finish_append_page();
    original.finish_append_page();
    let mut selected = original.clone();
    assert!(Arc::ptr_eq(&original.directory, &selected.directory));
    let _ = selected.get_mut(second.start());
    assert_eq!(copies.load(Ordering::Relaxed), 5);
    assert!(std::ptr::eq(
        original.get(first.start()),
        selected.get(first.start())
    ));
    selected.append(Tracked(Arc::clone(&copies)));
    assert_eq!(copies.load(Ordering::Relaxed), 5);
    assert_eq!(original.len(), 8);
    assert_eq!(selected.len(), 9);
    assert_eq!(selected.span_or_empty(first).len(), 3);
    assert_eq!(selected.span_or_empty(second).len(), 5);
}

#[test]
fn slot_directory_is_shared_until_changed_and_keeps_retired_positions() {
    let mut original = RetainedArena::new();
    original.appended = Arc::new(Arena::with_generation(9));
    let first = original.insert_many([10u32, 20]);
    original.finish_append_page();
    let mut selected = original.clone();
    assert!(Arc::ptr_eq(&original.directory, &selected.directory));
    let second = selected.insert_many([30, 40]);
    selected.finish_append_page();
    assert!(!Arc::ptr_eq(&original.directory, &selected.directory));
    let private_directory = Arc::as_ptr(&selected.directory);
    selected.append(50);
    selected.finish_append_page();
    assert_eq!(Arc::as_ptr(&selected.directory), private_directory);
    assert_eq!(selected.directory.page_by_slot, [0, 0, 1, 1, 2]);
    assert_eq!(original.directory.page_by_slot, [0, 0]);
    assert!(selected.free(first.start()));
    assert!(!selected.is_valid(first.start()));
    assert!(original.is_valid(first.start()));
    assert!(!selected.is_valid(Handle::from_arena_index(second.start().arena_index())));
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&selected, limits).unwrap();
    let decoded: RetainedArena<u32> = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(decoded.directory.page_by_slot, [0, 0, 1, 1, 2]);
    assert!(!decoded.is_valid(first.start()));
    assert_eq!(decoded.span_or_empty(second), [30, 40]);
    assert_eq!(decoded, selected);
}

#[test]
fn publishing_checks_slot_overflow_before_changing_the_directory() {
    let mut rows = RetainedArena::new();
    rows.append(1u32);
    rows.start = u32::MAX as usize;
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            rows.finish_append_page();
        }))
        .is_err()
    );
    assert!(rows.directory.pages.is_empty());
    assert!(rows.directory.page_by_slot.is_empty());
    assert_eq!(rows.appended.len(), 1);
}

#[test]
fn private_record_charges_the_rebuilt_slot_directory() {
    let mut rows = RetainedArena::new();
    rows.insert_many(std::iter::repeat_n((), 4096));
    rows.finish_append_page();
    let bytes = record_storage::encode(&rows, record_storage::RecordLimits::default()).unwrap();
    let result = record_storage::decode::<RetainedArena<()>>(
        &bytes,
        record_storage::RecordLimits {
            allocation: 4096,
            ..Default::default()
        },
    );
    assert!(
        result
            .unwrap_err()
            .to_string()
            .contains("decoded allocation limit exceeded")
    );
}

#[test]
fn private_record_keeps_the_page_wire_shape() {
    #[derive(record_storage::Record)]
    struct StoredPages {
        pages: Vec<RetainedPage<u32>>,
        appended: Arc<Arena<u32>>,
        start: usize,
    }
    let mut rows = RetainedArena::new();
    rows.insert_many([1u32, 2]);
    rows.finish_append_page();
    rows.append(3);
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&rows, limits).unwrap();
    let expected = record_storage::encode(
        &StoredPages {
            pages: rows.directory.pages.clone(),
            appended: Arc::clone(&rows.appended),
            start: rows.start,
        },
        limits,
    )
    .unwrap();
    assert_eq!(bytes, expected);
}

#[test]
fn extending_an_owners_span_retains_the_other_owner_and_generations() {
    let mut rows = RetainedArena::new();
    rows.appended = Arc::new(Arena::with_generation(9));
    let mut first = rows.insert_many([1u32, 2]);
    rows.finish_append_page();
    let other = rows.insert_many([3, 4]);
    let retained = rows.clone();
    rows.append_to_span(&mut first, 5);
    assert_eq!(first.start().generation(), 9);
    assert_eq!(rows.span_or_empty(first), [1, 2, 5]);
    assert_eq!(retained.span_or_empty(other), [3, 4]);
    assert!(std::ptr::eq(
        rows.get(other.start()),
        retained.get(other.start())
    ));
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&rows, limits).unwrap();
    let decoded: RetainedArena<u32> = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(decoded, rows);
}

#[test]
fn cloning_and_appending_do_not_clone_retained_payloads() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Default)]
    struct Tracked(Arc<AtomicUsize>);

    impl Clone for Tracked {
        fn clone(&self) -> Self {
            self.0.fetch_add(1, Ordering::Relaxed);
            Self(Arc::clone(&self.0))
        }
    }

    let copies = Arc::new(AtomicUsize::new(0));
    let mut original = RetainedArena::new();
    original.insert_many((0..100).map(|_| Tracked(Arc::clone(&copies))));
    let mut cleared = original.clone();
    cleared.reset_retain_capacity();
    assert_eq!(cleared.len(), 0);
    assert_eq!(copies.load(Ordering::Relaxed), 0);
    let mut selected = original.clone();
    selected.append(Tracked(Arc::clone(&copies)));
    assert_eq!(copies.load(Ordering::Relaxed), 0);
    let mut span = HandleSpan::from_parts(Handle::from_arena_index(10), 2);
    selected.append_to_span(&mut span, Tracked(Arc::clone(&copies)));
    assert_eq!(copies.load(Ordering::Relaxed), 2);
    assert_eq!(original.len(), 100);
    assert_eq!(selected.len(), 104);
}

#[test]
fn continuation_shares_rows_and_owns_new_output() {
    let mut original = RetainedArena::<String>::new();
    let retained = original.insert_many(["first".into(), "second".into()]);
    let mut selected = original.clone();
    assert!(std::ptr::eq(
        original.get(retained.start()),
        selected.get(retained.start())
    ));
    let added = selected.insert_many(["third".into(), "fourth".into()]);
    assert_eq!(added.start().arena_index(), 3);
    assert_eq!(added.start().generation(), retained.start().generation());
    assert_eq!(selected.span_or_empty(retained), ["first", "second"]);
    assert_eq!(selected.span_or_empty(added), ["third", "fourth"]);
    assert!(!original.is_valid(added.start()));
    assert!(std::ptr::eq(
        original.get(retained.start()),
        selected.get(retained.start())
    ));
    selected.get_mut(retained.start()).push_str(" changed");
    assert_eq!(original.get(retained.start()), "first");
    assert_eq!(selected.get(retained.start()), "first changed");
    let stale = Handle::from_parts(
        retained.start().arena_index(),
        retained.start().generation() + 1,
    );
    assert!(!selected.is_valid(stale));
    assert!(
        selected
            .span(HandleSpan::from_parts(retained.start(), 3))
            .is_none()
    );
}

#[test]
fn extending_a_retained_span_copies_only_that_span() {
    let mut original = RetainedArena::<u32>::new();
    original.insert_many([100, 200]);
    let mut span = original.insert_many([1, 2]);
    let mut selected = original.clone();
    let last = selected.append_to_span(&mut span, 3);
    assert_eq!(selected.span_or_empty(span), [1, 2, 3]);
    assert_eq!(last.arena_index(), 7);
    assert_eq!(
        original.iter().map(|(_, row)| *row).collect::<Vec<_>>(),
        [100, 200, 1, 2]
    );
    assert!(std::ptr::eq(
        original.get(Handle::from_arena_index(1)),
        selected.get(Handle::from_arena_index(1))
    ));
}

#[test]
fn rows_compare_independently_of_continuation_pages() {
    let mut first = RetainedArena::<u32>::new();
    first.insert_many([1, 2]);
    let mut second = first.clone();
    first.insert_many([3, 4]);
    second.insert_many([3, 4]);
    let mut contiguous = RetainedArena::<u32>::new();
    contiguous.insert_many([1, 2, 3, 4]);
    assert_eq!(first, second);
    assert_eq!(first, contiguous);
    assert_eq!(
        first
            .iter_from(2)
            .map(|(handle, value)| (handle.arena_index(), *value))
            .collect::<Vec<_>>(),
        [(3, 3), (4, 4)]
    );
    assert!(first.free(Handle::from_arena_index(1)));
    assert!(!first.is_valid(Handle::from_arena_index(1)));
    assert!(!first.free(Handle::from_arena_index(1)));
    assert_eq!(first.append_epoch(), None);
    assert!(second.is_valid(Handle::from_arena_index(1)));
    assert_eq!(first.append(5).arena_index(), 5);
}

#[test]
fn partition_queries_and_reset_keep_retained_pages_independent() {
    let mut original = RetainedArena::with_capacity(8);
    original.insert_many([1u32, 2, 3]);
    let mut selected = original.clone();
    selected.insert_many([4, 5]);
    for threshold in 0..=6 {
        assert_eq!(
            selected.partition_point(|value| *value < threshold),
            [1u32, 2, 3, 4, 5].partition_point(|value| *value < threshold)
        );
    }
    selected.reset_retain_capacity();
    assert!(selected.is_empty());
    assert_eq!(selected.append(9).arena_index(), 1);
    assert_eq!(
        original.iter().map(|(_, value)| *value).collect::<Vec<_>>(),
        [1, 2, 3]
    );
}

#[test]
fn private_record_keeps_page_ranges_and_generations() {
    let mut first = RetainedArena::<u32>::new();
    let retained = first.insert_many([1, 2]);
    let mut selected = first.clone();
    let added = selected.insert_many([3, 4]);
    selected.free(retained.start());
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&selected, limits).unwrap();
    let decoded: RetainedArena<u32> = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(selected, decoded);
    assert!(!decoded.is_valid(retained.start()));
    assert_eq!(decoded.span_or_empty(added), [3, 4]);
}

#[test]
fn fallible_append_and_nondefault_generation_keep_retained_coordinates() {
    let mut original = RetainedArena::<u32>::new();
    original.appended = Arc::new(Arena::with_generation(9));
    let retained = original.append(1);
    let mut selected = original.clone();
    assert_eq!(selected.try_insert_many([Ok(2), Err("stop")]), Err("stop"));
    assert_eq!(selected.len(), 1);
    assert!(std::ptr::eq(original.get(retained), selected.get(retained)));
    let added = selected.append(2);
    assert_eq!(added.arena_index(), 2);
    assert_eq!(added.generation(), 9);
    assert!(selected.try_get(Handle::from_arena_index(2)).is_none());
    assert_eq!(
        selected.iter().map(|(_, row)| *row).collect::<Vec<_>>(),
        [1, 2]
    );
}

#[test]
fn private_record_refuses_overlapping_page_ranges() {
    let mut original = RetainedArena::<u32>::new();
    original.append(1);
    original.finish_append_page();
    original.append(2);
    original.finish_append_page();
    let mut selected = original.clone();
    selected.append(2);
    Arc::make_mut(&mut selected.directory).pages[1].start = 0;
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&selected, limits).unwrap();
    assert!(record_storage::decode::<RetainedArena<u32>>(&bytes, limits).is_err());
    Arc::make_mut(&mut selected.directory).pages[1].start = 2;
    let bytes = record_storage::encode(&selected, limits).unwrap();
    assert!(record_storage::decode::<RetainedArena<u32>>(&bytes, limits).is_err());
}

#[test]
fn failed_page_detachment_does_not_retire_a_live_row() {
    use std::sync::atomic::{AtomicBool, Ordering};

    #[derive(Default)]
    struct PanickingClone(Arc<AtomicBool>);

    impl Clone for PanickingClone {
        fn clone(&self) -> Self {
            assert!(!self.0.load(Ordering::Relaxed), "payload clone failed");
            Self(Arc::clone(&self.0))
        }
    }

    let should_panic = Arc::new(AtomicBool::new(false));
    let mut original = RetainedArena::new();
    let handle = original.append(PanickingClone(Arc::clone(&should_panic)));
    let mut selected = original.clone();
    should_panic.store(true, Ordering::Relaxed);
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        selected.free(handle);
    }));
    assert!(failed.is_err());
    assert_eq!(selected.len(), 1);
    assert!(selected.is_valid(handle));
    should_panic.store(false, Ordering::Relaxed);
    assert!(selected.free(handle));
    assert_eq!(selected.len(), 0);
    assert_eq!(original.len(), 1);
    assert!(original.is_valid(handle));
}

#[test]
fn equality_keeps_the_generation_used_by_the_next_append() {
    for retire_existing_row in [false, true] {
        let mut original = RetainedArena::<u32>::new();
        if retire_existing_row {
            let existing = original.append(1);
            assert!(original.free(existing));
        }
        let storage = original.appended.storage_view();
        let mut other_generation = original.clone();
        other_generation.appended = Arc::new(
            Arena::from_storage(
                *storage.dummy,
                storage.items.to_vec(),
                storage.slots.cloned(),
                9,
                storage.fresh,
            )
            .unwrap(),
        );
        let original_next = original.clone().append(2);
        let other_next = other_generation.clone().append(2);
        assert_eq!(original_next.arena_index(), other_next.arena_index());
        assert_ne!(original_next.generation(), other_next.generation());
        assert_ne!(original, other_generation);
    }
}

#[test]
fn eq_shared_agrees_with_partial_eq_across_shared_pages_and_splits() {
    let mut original = RetainedArena::<u32>::new();
    let first = original.append(10);
    original.finish_append_page();
    let second = original.append(20);
    original.finish_append_page();
    original.append(30);

    let fork = original.clone();
    assert!(original.eq_shared(&fork));

    let mut same_values_different_splits = RetainedArena::<u32>::new();
    same_values_different_splits.append(10);
    same_values_different_splits.append(20);
    same_values_different_splits.finish_append_page();
    same_values_different_splits.append(30);
    assert!(original.eq_shared(&same_values_different_splits));
    assert_eq!(original, same_values_different_splits);

    let mut edited = original.clone();
    *edited.get_mut(first) = 11;
    assert!(!original.eq_shared(&edited));
    assert_ne!(original, edited);

    let mut edited_same = original.clone();
    *edited_same.get_mut(second) = 20;
    assert!(original.eq_shared(&edited_same));
    assert_eq!(original, edited_same);

    let mut extended = original.clone();
    extended.append(40);
    assert!(!original.eq_shared(&extended));
    assert_ne!(original, extended);
}

#[test]
#[should_panic(expected = "get_mut")]
fn unresolved_mutation_never_changes_the_default_row() {
    RetainedArena::<u32>::new().get_mut(Handle::invalid());
}

#[test]
fn dense_generation_fast_path_direct_iter_from_and_split_roundtrip() {
    let mut rows = RetainedArena::<u32>::new();
    let first_handle = rows.append(10);
    rows.append(20);
    rows.finish_append_page();
    rows.append(30);
    rows.finish_append_page();
    rows.append(40);
    assert!(rows.has_dense_generation());

    // Direct O(1) first_page_index agrees at every slot boundary.
    for slot in 0..=5 {
        let values: Vec<u32> = rows
            .iter_from(slot)
            .map(|(_, &item_value)| item_value)
            .collect();
        assert_eq!(values, &[10, 20, 30, 40][slot.min(4)..]);
    }

    // Split header + range round-trip matches full arena via single-pass reconstruction.
    let limits = record_storage::RecordLimits::default();
    let mut header_writer = record_storage::RecordWriter::new(limits);
    rows.write_split_header(&mut header_writer).unwrap();
    let header_bytes = header_writer.finish();
    let mut reader = record_storage::RecordReader::<()>::new(&header_bytes, limits).unwrap();
    let header = RetainedArena::<u32>::read_split_header(&mut reader).unwrap();
    let mut range_writer = record_storage::RecordWriter::new(limits);
    rows.write_split_range(1..4, &mut range_writer).unwrap();
    let range_bytes = range_writer.finish();
    let mut range_reader = record_storage::RecordReader::<()>::new(&range_bytes, limits).unwrap();
    let range_items: Vec<u32> = record_storage::Record::read(&mut range_reader).unwrap();
    assert_eq!(range_items, vec![20, 30, 40]);

    let rebuilt = RetainedArena::from_split_parts(header, vec![10, 20, 30, 40]).unwrap();
    assert!(rows.eq_shared(&rebuilt));
    assert_eq!(rows, rebuilt);

    // Retiring a slot breaks dense generation and trips O(1) retired-count eq reject.
    let mut retired = rows.clone();
    assert!(retired.free(first_handle));
    assert!(!retired.has_dense_generation());
    assert!(!rows.eq_shared(&retired));
    assert_ne!(rows, retired);
}

#[test]
fn eq_shared_skips_shared_prefix_across_mismatched_splits_and_append_to_span_clones_once() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Default, Debug)]
    struct Counted {
        value: u32,
        comparisons: Arc<AtomicUsize>,
        clones: Arc<AtomicUsize>,
    }
    impl Clone for Counted {
        fn clone(&self) -> Self {
            self.clones.fetch_add(1, Ordering::Relaxed);
            Self {
                value: self.value,
                comparisons: Arc::clone(&self.comparisons),
                clones: Arc::clone(&self.clones),
            }
        }
    }
    impl PartialEq for Counted {
        fn eq(&self, other: &Self) -> bool {
            self.comparisons.fetch_add(1, Ordering::Relaxed);
            self.value == other.value
        }
    }
    impl Eq for Counted {}

    let comparisons = Arc::new(AtomicUsize::new(0));
    let clones = Arc::new(AtomicUsize::new(0));
    let make = |value: u32| Counted {
        value,
        comparisons: Arc::clone(&comparisons),
        clones: Arc::clone(&clones),
    };

    let mut base = RetainedArena::<Counted>::new();
    let mut span = base.insert_many((0..50u32).map(&make));
    base.finish_append_page();
    base.append(make(50));

    // Fork seals `base.appended` when appending, creating mismatched page counts
    // (`pages.len()` 2 vs 1) while sharing all 51 prefix slots.
    let mut fork = base.clone();
    fork.finish_append_page();
    comparisons.store(0, Ordering::Relaxed);
    assert!(base.eq_shared(&fork));
    assert!(fork.eq_shared(&base));
    assert_eq!(
        comparisons.load(Ordering::Relaxed),
        0,
        "shared prefix + cross-append page must not compare elements"
    );

    // Extending a retained-page span clones each existing element once (no intermediate Vec).
    clones.store(0, Ordering::Relaxed);
    let appended_handle = fork.append_to_span(&mut span, make(99));
    assert_eq!(clones.load(Ordering::Relaxed), 50);
    assert_eq!(fork.get(appended_handle).value, 99);
    assert_eq!(fork.span(span).unwrap().len(), 51);
    assert_eq!(fork.span(span).unwrap()[50].value, 99);
    assert_eq!(
        fork.copy_span_pair(HandleSpan::empty(), HandleSpan::empty()),
        HandleSpan::empty()
    );
}

#[test]
fn split_serialization_rejects_overflow_out_of_bounds_ranges_and_budget_violations() {
    let mut rows = RetainedArena::<u32>::new();
    rows.append(10);
    rows.finish_append_page();
    rows.append(20);
    rows.finish_append_page();
    rows.append(30);

    let limits = record_storage::RecordLimits::default();

    // Out-of-bounds or inverted split ranges must fail closed instead of emitting
    // a count prefix that disagrees with the written element count.
    let mut range_writer = record_storage::RecordWriter::new(limits);
    assert!(rows.write_split_range(0..4, &mut range_writer).is_err());
    let mut inverted_writer = record_storage::RecordWriter::new(limits);
    assert!(
        rows.write_split_range(std::ops::Range { start: 3, end: 1 }, &mut inverted_writer)
            .is_err()
    );

    // `write_split_header` and `write_split_range` enforce depth and element limits
    // symmetrically with `read_split_header` and `Vec::<T>::read`.
    let shallow_header_limits = record_storage::RecordLimits { depth: 1, ..limits };
    let mut shallow_header_writer = record_storage::RecordWriter::new(shallow_header_limits);
    assert!(rows.write_split_header(&mut shallow_header_writer).is_err());

    let tiny_element_limits = record_storage::RecordLimits {
        elements: 1,
        ..limits
    };
    let mut tiny_header_writer = record_storage::RecordWriter::new(tiny_element_limits);
    assert!(rows.write_split_header(&mut tiny_header_writer).is_err());
    let mut tiny_range_writer = record_storage::RecordWriter::new(tiny_element_limits);
    assert!(
        rows.write_split_range(0..2, &mut tiny_range_writer)
            .is_err()
    );

    // Overflowing page lengths in a crafted split header must fail closed rather than
    // wrapping in release builds to match `items.len() == 0`.
    let overflowing_header = RetainedArenaSplitHeader::<u32> {
        pages: vec![(0, 0, None, 1, true, usize::MAX), (0, 0, None, 1, true, 1)],
        appended: (0, None, 1, true, 0),
        start: 0,
    };
    assert_eq!(
        RetainedArena::from_split_parts(overflowing_header, Vec::new()).unwrap_err(),
        "retained arena split item count overflow"
    );
}
