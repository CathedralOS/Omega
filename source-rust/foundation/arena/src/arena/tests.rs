/// A freshness stamp names one storage at one mutation epoch: a clone keeps it,
/// mutation of either copy leaves it, and replacement storage at the same row count
/// and mutation count never reproduces it.
#[test]
fn revision_stamps_identify_storage_and_mutation_epoch() {
    let mut original = Arena::<u64>::new();
    let row = original.insert(1);
    let warmed = original.revision();
    assert_eq!(warmed, original.revision());

    let mut copy = original.clone();
    assert_eq!(copy.revision(), warmed);
    *copy.get_mut(row) = 2;
    assert_ne!(copy.revision(), warmed);
    assert_eq!(original.revision(), warmed);

    let mut replacement = Arena::<u64>::new();
    replacement.insert(3);
    assert_ne!(replacement.revision(), warmed);
    assert_ne!(replacement.revision(), copy.revision());

    let later = copy.revision();
    *original.get_mut(row) = 2;
    assert!(original.revision() > later);
    assert_ne!(original.revision(), copy.revision());
}

/// Cloning before anything has read the stamp still gives both copies one stamp,
/// so a snapshot taken right after a mutation keeps that epoch.
#[test]
fn clone_of_unread_arena_shares_its_stamp() {
    let mut original = Arena::<u64>::new();
    let row = original.insert(1);
    let snapshot = original.clone();
    let shared = original.revision();
    assert_eq!(snapshot.revision(), shared);
    *original.get_mut(row) = 2;
    assert_ne!(original.revision(), shared);
    assert_eq!(snapshot.revision(), shared);
}
#[test]
fn removed_ordered_roots_retain_metadata_without_membership() {
    let mut roots = super::OrderedRootArena::new();
    let original = roots.push(String::from("original"));
    roots.push(String::from("selected"));
    roots.retain(|value| value == "selected");
    let copy = roots.clone();
    assert!(!copy.contains(original));
    assert_eq!(
        copy.iter().map(String::as_str).collect::<Vec<_>>(),
        ["selected"]
    );
    assert_eq!(copy.get(original), "original");
    assert_eq!(
        copy.retained_records()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["original", "selected"]
    );
}

use std::collections::HashSet;

use super::{
    Arena, ArenaSlotStorage, Handle, HandleSpan, HierarchyArena, HierarchyNode, OrderedRootArena,
    storage_index_from_arena_index, unique_handles_in_order,
};

struct NonHashItem;

#[test]
fn hash_uses_the_complete_untyped_handle_identity() {
    let first = Handle::<NonHashItem>::from_parts(7, 2);
    let same = Handle::<NonHashItem>::from_parts(7, 2);
    let next_generation = Handle::<NonHashItem>::from_parts(7, 3);

    assert_eq!(HashSet::from([first, same, next_generation]).len(), 2);
}

#[test]
fn unique_handles_preserve_generations_and_first_appearance() {
    let handles = [
        Handle::<NonHashItem>::from_parts(8, 1),
        Handle::from_parts(7, 2),
        Handle::from_parts(7, 1),
        Handle::invalid(),
    ];
    for length in 0..=5 {
        for sequence_number in 0..handles.len().pow(length) {
            let mut digits = sequence_number;
            let mut sequence = Vec::new();
            for _ in 0..length {
                sequence.push(handles[digits % handles.len()]);
                digits /= handles.len();
            }
            let mut expected = Vec::new();
            for handle in &sequence {
                if !expected.contains(handle) {
                    expected.push(*handle);
                }
            }
            assert_eq!(unique_handles_in_order(sequence), expected);
        }
    }
}

#[test]
#[should_panic(expected = "handle span offset 2 out of bounds for 2 rows")]
fn indexing_a_span_stops_before_the_next_row() {
    let mut arena = Arena::new();
    let span = arena.insert_many([10_u32, 20]);
    arena.insert(30);

    assert_eq!(*arena.get(span.handle_at(1)), 20);
    span.handle_at(2);
}

#[test]
#[should_panic(expected = "handle span offset 0 out of bounds for 0 rows")]
fn an_empty_span_has_no_first_row() {
    HandleSpan::<u32>::empty().handle_at(0);
}

#[test]
fn a_suffix_can_end_at_the_last_representable_handle() {
    let last = Handle::<u32>::from_parts(u32::MAX, 3);
    let span = HandleSpan::from_parts(last, 1);
    assert_eq!(span.suffix(0), span);
    assert_eq!(span.suffix(1), HandleSpan::empty());
    assert_eq!(HandleSpan::<u32>::empty().suffix(0), HandleSpan::empty());
}

#[test]
fn pushes_contiguous_handles() {
    let mut span = HandleSpan::<String>::empty();

    span.push_contiguous(Handle::from_arena_index(4));
    span.push_contiguous(Handle::from_arena_index(5));

    assert_eq!(span.start(), Handle::from_arena_index(4));
    assert_eq!(span.count(), 2);
}

#[test]
#[should_panic(expected = "handle span push must be contiguous")]
fn panics_on_non_contiguous_handles() {
    let mut span = HandleSpan::<String>::empty();

    span.push_contiguous(Handle::from_arena_index(4));
    span.push_contiguous(Handle::from_arena_index(6));
}

#[test]
#[should_panic(expected = "handle span push must keep one generation")]
fn panics_on_mixed_generation_handles() {
    let mut span = HandleSpan::<String>::empty();

    span.push_contiguous(Handle::from_arena_index(4));
    span.push_contiguous(Handle::from_parts(5, 2));
}

#[test]
fn resolves_zero_to_dummy_slot() {
    let mut arena = Arena::new();
    let invalid = Handle::<String>::invalid();
    let first = arena.insert("alpha".to_owned());
    let second = arena.insert("beta".to_owned());

    assert!(!invalid.is_valid());
    assert_eq!(arena.len(), 2);
    assert_eq!(first.arena_index(), 1);
    assert_eq!(second.arena_index(), 2);
    assert_eq!(arena.get(invalid).as_str(), "");
    assert_eq!(arena.get(first).as_str(), "alpha");
    assert_eq!(arena.get(second).as_str(), "beta");
}

#[test]
fn infallible_lookups_keep_zero_and_empty_as_absence() {
    let mut arena = Arena::<u32>::new();
    arena.insert(7);
    assert_eq!(arena.get(Handle::invalid()), &0);
    assert_eq!(arena.span_or_empty(HandleSpan::empty()), &[] as &[u32]);
    assert_eq!(
        arena.span_mut_or_empty(HandleSpan::empty()),
        &mut [] as &mut [u32]
    );
}

#[test]
#[should_panic(expected = "arena get received an unresolved handle")]
fn get_refuses_a_retired_handle_instead_of_answering_the_default() {
    let mut arena = Arena::new();
    let retired = arena.insert(7u32);
    assert!(arena.free(retired));
    arena.insert(8);
    let _ = arena.get(retired);
}

#[test]
#[should_panic(expected = "arena get received an unresolved handle")]
fn get_refuses_an_out_of_range_handle() {
    let mut arena = Arena::new();
    let handle = arena.insert(7u32);
    let _ = arena.get(Handle::from_parts(9, handle.generation()));
}

#[test]
#[should_panic(expected = "arena get_mut received an unresolved handle")]
fn get_mut_refuses_handle_zero_so_the_shared_default_cannot_change() {
    let mut arena = Arena::<u32>::new();
    arena.insert(7);
    *arena.get_mut(Handle::invalid()) = 99;
}

#[test]
#[should_panic(expected = "arena get_mut received an unresolved handle")]
fn get_mut_refuses_a_foreign_generation() {
    let mut arena = Arena::<u32>::with_generation(3);
    let handle = arena.insert(7);
    *arena.get_mut(Handle::from_parts(handle.arena_index(), 4)) = 99;
}

#[test]
#[should_panic(expected = "arena span_or_empty received an unresolved span")]
fn span_or_empty_refuses_a_stale_span_instead_of_reading_no_members() {
    let mut arena = Arena::new();
    let span = arena.insert_many([1u32, 2]);
    arena.rewind_appended(0);
    let _ = arena.span_or_empty(span);
}

#[test]
#[should_panic(expected = "arena span_mut_or_empty received an unresolved span")]
fn span_mut_or_empty_refuses_a_stale_span() {
    let mut arena = Arena::new();
    let span = arena.insert_many([1u32, 2]);
    assert!(arena.free(span.start()));
    let _ = arena.span_mut_or_empty(span);
}

#[test]
fn checked_lookup_does_not_substitute_dummy_for_missing_storage() {
    let mut arena = Arena::new();
    let handle = arena.insert(7u32);
    arena.dummy = 99;
    assert_eq!(arena.try_get(handle), Some(&7));
    assert_eq!(arena.try_get(Handle::invalid()), None);
    assert_eq!(
        arena.try_get(Handle::from_parts(handle.arena_index(), 9)),
        None
    );
    assert_eq!(
        arena.try_get(Handle::from_parts(99, handle.generation())),
        None
    );
    assert!(arena.free(handle));
    let replacement = arena.insert(8);
    assert_eq!(arena.try_get(handle), None);
    assert_eq!(arena.try_get(replacement), Some(&8));
    assert_eq!(arena.get(Handle::invalid()), &99);
}

#[test]
fn invalidates_freed_handles() {
    let mut arena = Arena::new();
    let first = arena.insert("alpha".to_owned());

    assert_eq!(arena.get(first).as_str(), "alpha");
    assert!(arena.is_valid(first));
    assert!(arena.free(first));
    assert!(!arena.is_valid(first));
    assert_eq!(arena.try_get(first), None);

    let reused = arena.insert("beta".to_owned());

    assert_eq!(reused.arena_index(), first.arena_index());
    assert_ne!(reused.generation(), first.generation());
    assert_eq!(arena.try_get(first), None);
    assert_eq!(arena.get(reused).as_str(), "beta");
}

#[test]
fn stores_contiguous_handle_spans() {
    let mut arena = Arena::new();
    let span = arena.insert_many(["alpha".to_owned(), "beta".to_owned(), "gamma".to_owned()]);

    assert_eq!(span.start().arena_index(), 1);
    assert_eq!(span.count(), 3);
    assert_eq!(
        arena.span(span).expect("span should resolve"),
        &["alpha".to_owned(), "beta".to_owned(), "gamma".to_owned()]
    );

    arena.span_mut(span).expect("span should resolve")[1] = "bravo".to_owned();

    assert_eq!(
        arena.span(span).expect("span should resolve"),
        &["alpha".to_owned(), "bravo".to_owned(), "gamma".to_owned()]
    );
}

#[test]
fn relocates_stale_spans_to_the_tail_before_appending() {
    let mut arena = Arena::new();
    let mut span = HandleSpan::empty();
    arena.append_to_span(&mut span, "alpha".to_owned());
    let gap = arena.append("gap".to_owned());

    let beta = arena.append_to_span(&mut span, "beta".to_owned());

    assert_eq!(beta.arena_index(), 4);
    assert_eq!(span.start().arena_index(), 3);
    assert_eq!(span.count(), 2);
    assert_eq!(
        arena.span(span).expect("span should resolve"),
        &["alpha".to_owned(), "beta".to_owned()]
    );
    assert_eq!(arena.get(gap).as_str(), "gap");
}

#[test]
#[should_panic(expected = "arena span append on an unresolvable span")]
fn panics_when_extending_a_span_with_freed_rows() {
    let mut arena = Arena::new();
    let mut span = HandleSpan::empty();
    let alpha = arena.append_to_span(&mut span, "alpha".to_owned());
    assert!(arena.free(alpha));
    arena.append("gap".to_owned());

    arena.append_to_span(&mut span, "beta".to_owned());
}

#[test]
fn fallible_span_insert_rolls_back_partial_appends() {
    let mut arena = Arena::new();
    let first = arena.insert("alpha".to_owned());

    let result =
        arena.try_insert_many([Ok("beta".to_owned()), Err("boom"), Ok("gamma".to_owned())]);

    assert_eq!(result, Err("boom"));
    assert_eq!(arena.len(), 1);
    assert_eq!(arena.get(first).as_str(), "alpha");

    let next = arena.append("delta".to_owned());

    assert_eq!(next.arena_index(), 2);
    assert_eq!(arena.get(next).as_str(), "delta");
}

#[test]
fn fallible_span_insert_returns_contiguous_span_on_success() {
    let mut arena = Arena::new();
    let span = arena
        .try_insert_many::<&str>([Ok("alpha".to_owned()), Ok("beta".to_owned())])
        .expect("fallible insert should succeed");

    assert_eq!(span.start().arena_index(), 1);
    assert_eq!(span.count(), 2);
    assert_eq!(
        arena.span(span).expect("span should resolve"),
        &["alpha".to_owned(), "beta".to_owned()]
    );
}

#[test]
fn fallible_direct_span_insert_rolls_back_partial_appends() {
    let mut arena = Arena::new();
    let first = arena.insert("alpha".to_owned());

    let result = arena.try_insert_many_with(|inserter| {
        inserter.insert("beta".to_owned());
        Err("boom")
    });

    assert_eq!(result, Err("boom"));
    assert_eq!(arena.len(), 1);
    assert_eq!(arena.get(first).as_str(), "alpha");

    let next = arena.append("delta".to_owned());

    assert_eq!(next.arena_index(), 2);
    assert_eq!(arena.get(next).as_str(), "delta");
}

#[test]
fn fallible_direct_span_insert_returns_contiguous_span_on_success() {
    let mut arena = Arena::new();
    let span = arena
        .try_insert_many_with::<&str>(|inserter| {
            inserter.insert("alpha".to_owned());
            inserter.insert("beta".to_owned());
            Ok(())
        })
        .expect("fallible direct insert should succeed");

    assert_eq!(span.start().arena_index(), 1);
    assert_eq!(span.count(), 2);
    assert_eq!(
        arena.span(span).expect("span should resolve"),
        &["alpha".to_owned(), "beta".to_owned()]
    );
}

#[test]
fn copies_two_spans_into_one_contiguous_span() {
    let mut arena = Arena::new();
    let first = arena.insert_many(["alpha".to_owned(), "beta".to_owned()]);
    let _gap = arena.insert_many(["gap".to_owned()]);
    let second = arena.insert_many(["gamma".to_owned(), "delta".to_owned()]);

    let copied = arena.copy_span_pair(first, second);

    assert_eq!(copied.start().arena_index(), 6);
    assert_eq!(copied.count(), 4);
    assert_eq!(
        arena.span(copied).expect("span should resolve"),
        &[
            "alpha".to_owned(),
            "beta".to_owned(),
            "gamma".to_owned(),
            "delta".to_owned()
        ]
    );
}

#[test]
fn rejects_spans_with_freed_slots() {
    let mut arena = Arena::new();
    let span = arena.insert_many(["alpha".to_owned(), "beta".to_owned(), "gamma".to_owned()]);
    let middle = Handle::from_arena_index(2);

    assert!(arena.span(span).is_some());
    assert!(arena.free(middle));
    assert!(arena.span(span).is_none());
    assert!(arena.span_mut(span).is_none());
}

#[test]
fn rejects_spans_with_reused_slots() {
    let mut arena = Arena::new();
    let span = arena.insert_many(["alpha".to_owned(), "beta".to_owned(), "gamma".to_owned()]);
    let middle = Handle::from_arena_index(2);

    assert!(arena.free(middle));
    let reused = arena.insert("delta".to_owned());

    assert_eq!(reused.arena_index(), middle.arena_index());
    assert!(arena.span(span).is_none());
    assert!(arena.span_mut(span).is_none());
}

#[test]
fn clear_invalidates_existing_handles() {
    let mut arena = Arena::new();
    let first = arena.insert("alpha".to_owned());

    arena.clear();

    assert_eq!(arena.len(), 0);
    assert!(!arena.is_valid(first));
    assert_eq!(arena.try_get(first), None);

    let reused = arena.insert("beta".to_owned());

    assert_eq!(reused.arena_index(), first.arena_index());
    assert_ne!(reused.generation(), first.generation());
    assert_eq!(arena.try_get(first), None);
    assert_eq!(arena.get(reused).as_str(), "beta");
}

#[test]
fn clone_from_preserves_free_slots_generations_and_later_operations() {
    let mut source = Arena::new();
    let first = source.insert("alpha".to_owned());
    let retired = source.insert("beta".to_owned());
    let free = source.insert("gamma".to_owned());
    assert!(source.free(retired));
    let replacement = source.insert("replacement".to_owned());
    assert_ne!(replacement.generation(), retired.generation());
    assert!(source.free(free));
    source.dummy = "source dummy".to_owned();

    let mut copied = Arena::new();
    copied.insert("old".to_owned());
    copied.clone_from(&source);
    let mut expected = source.clone();
    assert_eq!(copied, expected);
    assert!(!copied.is_valid(retired));
    assert!(!copied.is_valid(free));
    assert_eq!(copied.get(replacement), source.get(replacement));
    assert_eq!(copied.try_get(retired), None);

    assert_eq!(
        copied.insert("reuse".to_owned()),
        expected.insert("reuse".to_owned())
    );
    assert_eq!(
        copied.append("append".to_owned()),
        expected.append("append".to_owned())
    );
    assert_eq!(copied.free(first), expected.free(first));
    assert_eq!(copied, expected);

    copied.get_mut(replacement).push_str(" changed");
    assert_eq!(source.get(replacement), "replacement");
    copied.clone_from(&Arena::default());
    assert_eq!(copied, Arena::default());
    copied.clone_from(&source);
    assert_eq!(copied, source.clone());
}

#[test]
fn clone_from_reuses_storage_and_nested_payload_capacity_when_source_fits() {
    let mut source = Arena::new();
    source.append(vec!["short".to_owned()]);
    let free = source.append(vec!["unused".to_owned()]);
    assert!(source.free(free));
    source.dummy = vec!["dummy".to_owned()];

    let mut copied = Arena::with_capacity(8);
    copied.slot_metadata_mut().free_indices.reserve(8);
    for _ in 0..4 {
        copied.append(vec!["longer destination payload".to_owned()]);
    }
    let retired = copied.append(vec!["retired destination payload".to_owned()]);
    assert!(copied.free(retired));
    copied.dummy = vec!["longer destination dummy".to_owned()];
    let storage_pointers = (
        copied.items.as_ptr(),
        copied.slot_metadata().generations.as_ptr(),
        copied.slot_metadata().occupied.as_ptr(),
        copied.slot_metadata().free_indices.as_ptr(),
    );
    let capacities = (
        copied.items.capacity(),
        copied.slot_metadata().generations.capacity(),
        copied.slot_metadata().occupied.capacity(),
        copied.slot_metadata().free_indices.capacity(),
    );
    let nested_pointer = copied.items[0].as_ptr();
    let payload_pointer = copied.items[0][0].as_ptr();
    let dummy_pointer = copied.dummy[0].as_ptr();

    copied.clone_from(&source);

    assert_eq!(copied, source.clone());
    assert_eq!(
        storage_pointers,
        (
            copied.items.as_ptr(),
            copied.slot_metadata().generations.as_ptr(),
            copied.slot_metadata().occupied.as_ptr(),
            copied.slot_metadata().free_indices.as_ptr(),
        )
    );
    assert_eq!(
        capacities,
        (
            copied.items.capacity(),
            copied.slot_metadata().generations.capacity(),
            copied.slot_metadata().occupied.capacity(),
            copied.slot_metadata().free_indices.capacity(),
        )
    );
    assert_eq!(nested_pointer, copied.items[0].as_ptr());
    assert_eq!(payload_pointer, copied.items[0][0].as_ptr());
    assert_eq!(dummy_pointer, copied.dummy[0].as_ptr());
    copied.items[0][0].push_str(" changed");
    assert_eq!(source.items[0][0], "short");
}

#[derive(Debug, Default, PartialEq, Eq)]
struct PanicOnClone {
    value: u32,
    panic_on_clone: bool,
}

impl Clone for PanicOnClone {
    fn clone(&self) -> Self {
        assert!(!self.panic_on_clone, "requested payload clone panic");
        Self {
            value: self.value,
            panic_on_clone: false,
        }
    }
}

fn assert_usable_after_clone_panic(arena: &mut Arena<PanicOnClone>) {
    assert_eq!(arena.items.len(), arena.slot_metadata().generations.len());
    assert_eq!(arena.items.len(), arena.slot_metadata().occupied.len());
    assert_eq!(arena.len(), arena.iter().count());
    for arena_index in &arena.slot_metadata().free_indices {
        let index = storage_index_from_arena_index(*arena_index);
        assert!(!arena.slot_metadata().occupied[index]);
    }
    for (handle, value) in arena.iter() {
        assert!(arena.is_valid(handle));
        assert_eq!(arena.get(handle), value);
    }
    let count = arena.len();
    let inserted = arena.insert(PanicOnClone {
        value: 100,
        ..Default::default()
    });
    let appended = arena.append(PanicOnClone {
        value: 101,
        ..Default::default()
    });
    assert_eq!(arena.len(), count + 2);
    assert_eq!(arena.get(inserted).value, 100);
    assert_eq!(arena.get(appended).value, 101);
    assert!(arena.free(inserted));
    assert!(!arena.is_valid(inserted));
    assert_eq!(arena.len(), count + 1);
    assert_eq!(arena.len(), arena.iter().count());
}

#[test]
fn clone_from_payload_panic_after_shrinking_preserves_arena_structure() {
    let mut source = Arena::new();
    source.append(PanicOnClone::default());
    source.append(PanicOnClone {
        value: 1,
        panic_on_clone: true,
    });
    let free = source.append(PanicOnClone::default());
    assert!(source.free(free));
    let mut copied = Arena::new();
    for _ in 0..6 {
        copied.append(PanicOnClone::default());
    }

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        copied.clone_from(&source);
    }));

    assert!(result.is_err());
    assert_eq!(copied.items.len(), 3);
    assert_eq!(
        copied.slot_metadata().generations,
        source.slot_metadata().generations
    );
    assert_eq!(
        copied.slot_metadata().free_indices,
        source.slot_metadata().free_indices
    );
    assert_usable_after_clone_panic(&mut copied);
}

#[test]
fn clone_from_payload_panic_after_partial_growth_preserves_arena_structure() {
    let mut source = Arena::new();
    for value in 0..6 {
        source.append(PanicOnClone {
            value,
            panic_on_clone: value == 2,
        });
    }
    assert!(source.free(Handle::from_arena_index(5)));
    let mut copied = Arena::new();
    copied.append(PanicOnClone::default());

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        copied.clone_from(&source);
    }));

    assert!(result.is_err());
    assert_eq!(copied.items.len(), 2);
    assert!(copied.slot_metadata().free_indices.is_empty());
    assert_usable_after_clone_panic(&mut copied);
}

#[test]
fn span_resolution_rechecks_rows_once_a_slot_was_freed() {
    let mut arena = Arena::new();
    let span = arena.insert_many(["alpha".to_owned(), "beta".to_owned(), "gamma".to_owned()]);
    let past_end = HandleSpan::from_parts(span.start(), 4);
    assert_eq!(arena.span(span).map(<[String]>::len), Some(3));
    assert!(
        arena.span(past_end).is_none(),
        "a fresh arena still bounds spans"
    );

    let middle = span.handle_at(1);
    assert!(arena.free(middle));
    assert!(arena.span(span).is_none(), "a freed row breaks the span");

    arena.insert("bravo".to_owned());
    assert!(
        arena.span(span).is_none(),
        "a row recycled at a later generation does not rejoin the span"
    );

    arena.reset_retain_capacity();
    let fresh = arena.insert_many(["delta".to_owned(), "echo".to_owned()]);
    assert_eq!(arena.span(fresh).map(<[String]>::len), Some(2));
}

#[test]
fn dense_retirement_reuses_capacity_without_reusing_any_slot_generation() {
    let mut arena = Arena::with_capacity_and_generation(8, 17);
    let original = arena.insert_many([10_u32, 20, 30]);
    let freed = original.handle_at(1);
    assert!(arena.free(freed));
    let replacement = arena.insert(40);
    let capacity = arena.items.capacity();

    arena.retire_all_retain_capacity();
    let current = arena.insert_many([50, 60, 70]);
    assert_eq!(arena.items.capacity(), capacity);
    assert_eq!(current.start().arena_index(), 1);
    assert!(arena.span(original).is_none());
    for old in original.handles().chain([replacement]) {
        assert!(!arena.is_valid(old));
    }
    assert_eq!(arena.span(current), Some([50, 60, 70].as_slice()));

    arena.retire_all_retain_capacity();
    let next = arena.insert(80);
    assert_eq!(next.arena_index(), 1);
    assert!(!arena.is_valid(current.start()));
    assert_eq!(*arena.get(next), 80);
}

#[test]
fn uniform_page_retirement_preserves_unretired_handles_and_rejects_stale_slot() {
    let mut arena = Arena::with_capacity_and_generation(8, 17);
    let span = arena.insert_many([10_u32, 20, 30]);
    let first = span.handle_at(0);
    let retired = span.handle_at(1);
    let last = span.handle_at(2);
    assert_eq!(arena.clone().into_items().collect::<Vec<_>>(), [10, 20, 30]);
    arena.for_each_mut(|_, value| *value += 1);
    assert!(arena.free(retired));
    let replacement = arena.insert(42);
    assert_eq!(replacement.arena_index(), retired.arena_index());
    assert_ne!(replacement.generation(), retired.generation());
    assert!(!arena.is_valid(retired));
    assert_eq!(*arena.get(first), 11);
    assert_eq!(*arena.get(last), 31);
    assert!(arena.span(span).is_none());
    let copy = arena.clone().map(u64::from);
    assert_eq!(copy.into_items().collect::<Vec<_>>(), [11, 42, 31]);
    arena.clear();
    for handle in [first, retired, last, replacement] {
        assert!(!arena.is_valid(handle));
    }
    assert_eq!(arena.into_items().count(), 0);
}

#[test]
fn uniform_source_clone_unwind_keeps_the_initialized_prefix_usable() {
    let mut source = Arena::new();
    for value in 0..6 {
        source.append(PanicOnClone {
            value,
            panic_on_clone: value == 2,
        });
    }
    let mut copied = Arena::new();
    let retired = copied.insert(PanicOnClone::default());
    copied.free(retired);
    let result =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| copied.clone_from(&source)));
    assert!(result.is_err());
    assert_eq!(
        copied
            .iter()
            .map(|(_, value)| value.value)
            .collect::<Vec<_>>(),
        [0, 1]
    );
    assert_eq!(copied.len(), 2);
    let handle = copied.insert(PanicOnClone {
        value: 10,
        ..Default::default()
    });
    assert_eq!(copied.get(handle).value, 10);
    assert!(copied.free(handle));
    assert!(!copied.is_valid(handle));
}

#[test]
fn failed_first_retirement_preserves_logical_equality() {
    #[derive(Clone, Debug, PartialEq)]
    struct Payload(u32);
    thread_local! { static FAIL_DEFAULT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
    impl Default for Payload {
        fn default() -> Self {
            assert!(
                !FAIL_DEFAULT.with(|flag| flag.get()),
                "requested default panic"
            );
            Self(0)
        }
    }
    for clear_all in [false, true] {
        let mut rows = Arena::new();
        let handle = rows.append(Payload(42));
        let expected = rows.clone();
        FAIL_DEFAULT.with(|flag| flag.set(true));
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            if clear_all {
                rows.clear();
            } else {
                rows.free(handle);
            }
        }));
        FAIL_DEFAULT.with(|flag| flag.set(false));
        assert!(result.is_err());
        assert_eq!(rows, expected);
        assert!(rows.equal_by(&expected, |left, right| left == right));
        assert!(expected.equal_by(&rows, |left, right| left == right));
        rows.rewind_appended(1);
        let next = rows.append(Payload(7));
        assert_eq!(rows.get(handle), &Payload(42));
        assert_eq!(rows.get(next), &Payload(7));
        assert!(rows.free(handle));
        assert!(!rows.is_valid(handle));
    }
}

#[test]
fn recovered_storage_preserves_retirement_and_next_allocation() {
    let mut original = Arena::<u32>::with_generation(7);
    let first = original.insert(11);
    let second = original.insert(22);
    let third = original.insert(33);
    assert!(original.free(first));
    assert!(original.free(third));
    let view = original.storage_view();
    let mut recovered = Arena::from_storage(
        *view.dummy,
        view.items.to_vec(),
        view.slots.cloned(),
        view.fresh_generation,
        view.fresh,
    )
    .expect("valid storage");
    assert_eq!(original, recovered);
    assert!(!recovered.is_valid(first));
    assert!(!recovered.is_valid(third));
    assert_eq!(recovered.get(second), original.get(second));
    for value in [44, 55, 66] {
        let expected = original.insert(value);
        assert_eq!(recovered.insert(value), expected);
        assert_eq!(original, recovered);
    }
    assert!(!recovered.is_valid(first));
    assert!(!recovered.is_valid(third));
}

#[test]
fn recovered_storage_rejects_incomplete_or_repeated_free_roster() {
    for free_indices in [vec![], vec![1, 1], vec![0], vec![2]] {
        let slots = ArenaSlotStorage {
            generations: vec![2],
            occupied: vec![false],
            free_indices,
        };
        assert!(Arena::from_storage(0u32, vec![0], Some(slots), 1, false).is_err());
    }
}

#[test]
fn recovered_storage_refuses_a_false_uniform_generation_claim() {
    let slots = ArenaSlotStorage {
        generations: vec![3],
        occupied: vec![true],
        free_indices: vec![],
    };
    assert!(Arena::from_storage(0u32, vec![10], Some(slots), 1, true).is_err());
}

#[test]
fn arena_iter_supports_exact_fresh_size_hint_nth_and_reverse_and_from_storage_fast_paths() {
    let mut fresh = Arena::<u32>::new();
    for value in 0..10u32 {
        fresh.append(value * 10);
    }
    let mut iter = fresh.iter();
    assert_eq!(iter.size_hint(), (10, Some(10)));
    assert_eq!(iter.nth(2).map(|(_, v)| *v), Some(20));
    assert_eq!(iter.size_hint(), (7, Some(7)));
    assert_eq!(iter.nth_back(1).map(|(_, v)| *v), Some(80));
    assert_eq!(iter.size_hint(), (5, Some(5)));
    assert_eq!(
        iter.by_ref().map(|(_, v)| *v).collect::<Vec<_>>(),
        vec![30, 40, 50, 60, 70]
    );
    assert_eq!(iter.next(), None);
    assert_eq!(iter.next_back(), None);

    // Retired arena with holes iterates cleanly forward and backward.
    let mut sparse = fresh.clone();
    assert!(sparse.free(Handle::from_parts(2, 1)));
    assert!(sparse.free(Handle::from_parts(9, 1)));
    let sparse_iter = sparse.iter();
    assert_eq!(sparse_iter.size_hint(), (0, Some(8)));
    assert_eq!(
        sparse_iter.rev().map(|(_, v)| *v).collect::<Vec<_>>(),
        vec![90, 70, 60, 50, 40, 30, 20, 0]
    );

    // Single-free fast path (1 hole) and multi-word bitset path (>64 slots, 3 holes).
    let single_hole = Arena::from_storage(
        0u32,
        vec![1, 2, 3],
        Some(ArenaSlotStorage {
            generations: vec![1, 2, 1],
            occupied: vec![true, false, true],
            free_indices: vec![2],
        }),
        1,
        false,
    )
    .expect("single-hole storage");
    assert_eq!(single_hole.len(), 2);

    let mut occupied = vec![true; 70];
    occupied[1] = false;
    occupied[64] = false;
    occupied[69] = false;
    let multi_hole = Arena::from_storage(
        0u32,
        vec![0u32; 70],
        Some(ArenaSlotStorage {
            generations: vec![1; 70],
            occupied: occupied.clone(),
            free_indices: vec![2, 65, 70],
        }),
        1,
        false,
    )
    .expect("multi-word bitset storage");
    assert_eq!(multi_hole.len(), 67);

    // Omitted vacant slot, duplicate free entry, and occupied slot in free list all reject.
    assert!(
        Arena::from_storage(
            0u32,
            vec![0u32; 70],
            Some(ArenaSlotStorage {
                generations: vec![1; 70],
                occupied: occupied.clone(),
                free_indices: vec![2, 65],
            }),
            1,
            false,
        )
        .is_err()
    );
    assert!(
        Arena::from_storage(
            0u32,
            vec![0u32; 70],
            Some(ArenaSlotStorage {
                generations: vec![1; 70],
                occupied: occupied.clone(),
                free_indices: vec![2, 65, 65],
            }),
            1,
            false,
        )
        .is_err()
    );
    assert!(
        Arena::from_storage(
            0u32,
            vec![0u32; 70],
            Some(ArenaSlotStorage {
                generations: vec![1; 70],
                occupied,
                free_indices: vec![1, 65, 70],
            }),
            1,
            false,
        )
        .is_err()
    );
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct TestNode {
    parent: Handle<TestNode>,
    children: HandleSpan<TestNode>,
    name: &'static str,
}

impl TestNode {
    fn named(name: &'static str) -> Self {
        Self {
            name,
            ..Self::default()
        }
    }
}

impl HierarchyNode for TestNode {
    fn parent(&self) -> Handle<Self> {
        self.parent
    }

    fn set_parent(&mut self, parent: Handle<Self>) {
        self.parent = parent;
    }

    fn children(&self) -> HandleSpan<Self> {
        self.children
    }

    fn set_children(&mut self, children: HandleSpan<Self>) {
        self.children = children;
    }
}

#[test]
fn construction_sets_parent_and_exact_child_range() {
    let mut arena = HierarchyArena::new();
    let root = arena.insert_root(TestNode::named("root"));
    let children = arena.insert_children(root, [TestNode::named("alpha"), TestNode::named("beta")]);

    assert_eq!(arena.get(root).children(), children);
    assert_eq!(children.start().arena_index(), 2);
    assert_eq!(children.count(), 2);
    assert_eq!(
        arena.children(root).expect("children should resolve")[0].name,
        "alpha"
    );
    assert_eq!(
        arena.children(root).expect("children should resolve")[1].parent(),
        root
    );
}

#[test]
fn bulk_child_range_resolves_as_one_slice() {
    let mut arena = HierarchyArena::new();
    let root = arena.insert_root(TestNode::named("root"));
    let children = arena.insert_children(root, (0..600).map(|_| TestNode::named("child")));

    let resolved = arena.children(root).expect("children should resolve");
    assert_eq!(resolved.len(), 600);
    assert_eq!(children.count(), 600);
    assert_eq!(
        arena
            .child_handles(root)
            .expect("children should resolve")
            .count(),
        600
    );
}

#[test]
fn walks_child_handles() {
    let mut arena = HierarchyArena::new();
    let root = arena.insert_root(TestNode::named("root"));
    arena.insert_children(root, [TestNode::named("alpha"), TestNode::named("beta")]);

    let child_names = arena
        .child_handles(root)
        .expect("children should resolve")
        .map(|child| arena.get(child).name)
        .collect::<Vec<_>>();

    assert_eq!(child_names, vec!["alpha", "beta"]);
}

#[test]
fn child_handles_skip_by_index_and_stay_exhausted() {
    let mut arena = HierarchyArena::new();
    let root = arena.insert_root(TestNode::named("root"));
    arena.insert_children(root, [TestNode::named("alpha"), TestNode::named("beta")]);

    let mut children = arena.child_handles(root).expect("children should resolve");
    assert_eq!(children.len(), 2);
    let second = children.nth(1).expect("second child");
    assert_eq!(arena.get(second).name, "beta");
    assert_eq!(children.len(), 0);
    assert_eq!(children.next(), None);
    assert_eq!(children.next(), None);
}

#[test]
fn finds_child_by_local_sibling_scan() {
    let mut arena = HierarchyArena::new();
    let root = arena.insert_root(TestNode::named("root"));
    arena.insert_children(root, [TestNode::named("alpha"), TestNode::named("beta")]);

    let beta = arena
        .find_child(root, |_, node| node.name == "beta")
        .expect("beta should resolve");

    assert_eq!(arena.get(beta).name, "beta");
    assert_eq!(arena.get(beta).parent(), root);
}

#[test]
fn extends_a_retained_hierarchy_without_rebinding_authored_handles() {
    let mut arena = HierarchyArena::new();
    let root = arena.insert_root(TestNode::named("root"));
    let authored = arena.insert_children(root, [TestNode::named("alpha")]);

    let generated = arena.insert_root(TestNode::named("generated"));
    let supplemental = arena.insert_supplemental_child(root, TestNode::named("late"));

    assert_eq!(arena.get(authored.start()).name, "alpha");
    assert_eq!(arena.get(root).children(), authored);
    assert_eq!(
        arena.children(root).expect("authored range")[0].name,
        "alpha"
    );
    assert_eq!(arena.get(supplemental).parent(), root);
    assert_eq!(arena.len(), 4);
    assert_eq!(arena.nodes().len(), 4);
    assert_eq!(arena.get(generated).parent(), Handle::invalid());
}

#[test]
fn rejects_duplicate_child_ranges() {
    let mut arena = HierarchyArena::new();
    let root = arena.insert_root(TestNode::named("root"));
    arena.insert_children(root, [TestNode::named("alpha")]);

    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        arena.insert_children(root, [TestNode::named("beta")]);
    }));

    assert!(panic.is_err());
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct WireHierarchyNode {
    parent: Handle<WireHierarchyNode>,
    children: HandleSpan<WireHierarchyNode>,
    tag: u32,
}

impl HierarchyNode for WireHierarchyNode {
    fn parent(&self) -> Handle<Self> {
        self.parent
    }
    fn set_parent(&mut self, parent: Handle<Self>) {
        self.parent = parent;
    }
    fn children(&self) -> HandleSpan<Self> {
        self.children
    }
    fn set_children(&mut self, children: HandleSpan<Self>) {
        self.children = children;
    }
}

impl record_storage::Record for WireHierarchyNode {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.parent.write(output)?;
            self.children.write(output)?;
            self.tag.write(output)
        })
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            Ok(Self {
                parent: Handle::read(input)?,
                children: HandleSpan::read(input)?,
                tag: u32::read(input)?,
            })
        })
    }
}

#[test]
fn hierarchy_record_roundtrip_handles_empty_top_down_out_of_order_and_cycles() {
    let limits = record_storage::RecordLimits::default();

    // Empty hierarchy decodes without allocating cycle-check scratch.
    let empty = HierarchyArena::<WireHierarchyNode>::new();
    let empty_bytes = record_storage::encode(&empty, limits).unwrap();
    let decoded_empty: HierarchyArena<WireHierarchyNode> =
        record_storage::decode(&empty_bytes, limits).unwrap();
    assert!(decoded_empty.is_empty());

    // Top-down hierarchy resolves every node on the zero-chain fast path.
    let mut tree = HierarchyArena::<WireHierarchyNode>::new();
    let root = tree.insert_root(WireHierarchyNode {
        tag: 1,
        ..Default::default()
    });
    let kids = tree.insert_children(
        root,
        [
            WireHierarchyNode {
                tag: 2,
                ..Default::default()
            },
            WireHierarchyNode {
                tag: 3,
                ..Default::default()
            },
        ],
    );
    let grandkids = tree.insert_children(
        kids.handle_at(0),
        (10..30u32).map(|tag| WireHierarchyNode {
            tag,
            ..Default::default()
        }),
    );
    assert_eq!(grandkids.count(), 20);
    let tree_bytes = record_storage::encode(&tree, limits).unwrap();
    let decoded_tree: HierarchyArena<WireHierarchyNode> =
        record_storage::decode(&tree_bytes, limits).unwrap();
    assert_eq!(decoded_tree, tree);

    // Out-of-order parent links (child at lower index than parent) exercise lazy chain growth.
    let mut out_of_order = Arena::<WireHierarchyNode>::new();
    let handles: Vec<_> = (0..20u32)
        .map(|tag| {
            out_of_order.append(WireHierarchyNode {
                tag,
                ..Default::default()
            })
        })
        .collect();
    for index in 0..19 {
        out_of_order.get_mut(handles[index]).parent = handles[index + 1];
    }
    let ooo_bytes = record_storage::encode(&out_of_order, limits).unwrap();
    let decoded_ooo: HierarchyArena<WireHierarchyNode> =
        record_storage::decode(&ooo_bytes, limits).unwrap();
    assert_eq!(decoded_ooo.len(), 20);
    assert_eq!(decoded_ooo.get(handles[0]).parent(), handles[1]);

    // Self-cycle is rejected immediately.
    let mut self_cycle = Arena::<WireHierarchyNode>::new();
    let self_h = self_cycle.append(WireHierarchyNode::default());
    self_cycle.get_mut(self_h).parent = self_h;
    let self_bytes = record_storage::encode(&self_cycle, limits).unwrap();
    assert!(
        record_storage::decode::<HierarchyArena<WireHierarchyNode>>(&self_bytes, limits).is_err()
    );

    // Multi-hop cycle is rejected by the lazy chain walk.
    let mut cycle = Arena::<WireHierarchyNode>::new();
    let a = cycle.append(WireHierarchyNode::default());
    let b = cycle.append(WireHierarchyNode::default());
    let c = cycle.append(WireHierarchyNode::default());
    cycle.get_mut(a).parent = b;
    cycle.get_mut(b).parent = c;
    cycle.get_mut(c).parent = a;
    let cycle_bytes = record_storage::encode(&cycle, limits).unwrap();
    assert!(
        record_storage::decode::<HierarchyArena<WireHierarchyNode>>(&cycle_bytes, limits).is_err()
    );
}

#[test]
fn selecting_roots_preserves_retained_identity_and_changes_revision() {
    let mut roots = OrderedRootArena::<u64>::new();
    let first = roots.push(10);
    let removed = roots.push(20);
    let last = roots.push(30);
    let revision = roots.revision();
    roots.retain(|value| *value != 20);
    assert_eq!(roots.get(first), &10);
    assert_eq!(roots.get(last), &30);
    assert_eq!(roots[1], 30);
    assert!(!roots.contains(removed));
    assert!(roots.revision() > revision);
}

#[test]
fn revision_tracks_ordered_root_mutation_and_clone_routes() {
    let mut roots = OrderedRootArena::<u64>::new();
    let first = roots.push(10);
    roots.push(20);
    let initial = roots.revision();
    let copy = roots.clone();
    assert_eq!(copy.revision(), initial);
    let mut previous = initial;
    let mut changed = |roots: &OrderedRootArena<u64>| {
        let current = roots.revision();
        assert_ne!(current, previous);
        assert_eq!(roots.revision(), current);
        previous = current;
    };
    *roots.get_mut(first) += 1;
    changed(&roots);
    roots[0] += 1;
    changed(&roots);
    *roots.find_mut(|value| *value == 20).expect("second root") += 1;
    changed(&roots);
    roots.for_each_mut(|value| *value += 1);
    changed(&roots);
    roots.retain(|_| false);
    changed(&roots);
    assert!(roots.is_empty());
    assert_eq!(copy.revision(), initial);
    assert_eq!(copy.get(first), &10);
    assert_eq!(roots.get(first), &13);
}

#[test]
fn preserves_insertion_order_over_stable_handles() {
    let mut arena = OrderedRootArena::<String>::new();

    let first = arena.push("alpha".to_owned());
    let second = arena.push("beta".to_owned());

    assert_eq!(arena.len(), 2);
    assert_eq!(arena.first().map(String::as_str), Some("alpha"));
    assert_eq!(arena[0], "alpha");
    assert_eq!(arena[1], "beta");
    assert_ne!(first, second);
    assert_eq!(
        arena.iter().map(String::as_str).collect::<Vec<_>>(),
        ["alpha", "beta"]
    );
}

#[test]
fn mutates_roots_in_order() {
    let mut arena = OrderedRootArena::<usize>::new();
    arena.push(1);
    arena.push(2);

    arena.for_each_mut(|value| *value *= 10);
    *arena.find_mut(|value| *value == 20).expect("root exists") = 25;

    assert_eq!(arena.iter().copied().collect::<Vec<_>>(), [10, 25]);
}

#[test]
fn selecting_roots_preserves_backing_handles_and_moves_freshness() {
    let mut arena = OrderedRootArena::<usize>::new();
    let first = arena.push(1);
    let second = arena.push(2);
    let before = arena.revision();
    arena.retain(|value| *value == 2);
    assert_eq!(arena.iter().copied().collect::<Vec<_>>(), [2]);
    assert_eq!(*arena.storage.get(first), 1);
    assert_eq!(*arena.storage.get(second), 2);
    assert_ne!(before, arena.revision());
    let selected = arena.revision();
    arena.retain(|_| true);
    assert_eq!(selected, arena.revision());
    arena.push(3);
    assert_eq!(arena.iter().copied().collect::<Vec<_>>(), [2, 3]);
    assert_eq!(*arena.storage.get(second), 2);
}

#[test]
fn span_handles_supports_double_ended_nth_back_and_packed_handle_hashing() {
    let span = HandleSpan::<u32>::from_parts(Handle::from_parts(10, 4), 6);
    let mut handles = span.handles();
    assert_eq!(handles.len(), 6);
    assert_eq!(handles.next(), Some(Handle::from_parts(10, 4)));
    assert_eq!(handles.next_back(), Some(Handle::from_parts(15, 4)));
    assert_eq!(handles.nth(1), Some(Handle::from_parts(12, 4)));
    assert_eq!(handles.nth_back(1), Some(Handle::from_parts(13, 4)));
    assert_eq!(handles.len(), 0);
    assert_eq!(handles.next(), None);
    assert_eq!(handles.next_back(), None);

    let rev: Vec<_> = span.handles().rev().collect();
    assert_eq!(
        rev,
        (10..16u32)
            .rev()
            .map(|idx| Handle::from_parts(idx, 4))
            .collect::<Vec<_>>()
    );

    let mut overflow = span.handles();
    assert_eq!(overflow.nth_back(6), None);
    assert_eq!(overflow.len(), 0);
    assert_eq!(overflow.next(), None);

    let mut empty = crate::SpanHandles::<u32>::empty();
    assert_eq!(empty.len(), 0);
    assert_eq!(empty.next_back(), None);

    let mut map = crate::HandleKeyMap::default();
    map.insert(Handle::<u32>::from_parts(10, 4), 100);
    map.insert(Handle::<u32>::from_parts(10, 5), 200);
    map.insert(Handle::<u32>::from_parts(11, 4), 300);
    assert_eq!(map.get(&Handle::from_parts(10, 4)), Some(&100));
    assert_eq!(map.get(&Handle::from_parts(10, 5)), Some(&200));
    assert_eq!(map.get(&Handle::from_parts(11, 4)), Some(&300));
}

#[test]
fn batched_insert_copy_append_and_single_pass_storage_validation() {
    // Explicit metadata mode: bulk insert_many, copy_span_pair, relocated append_to_span,
    // and try_insert_many error rollback keep metadata and active_count exact.
    let mut arena = Arena::<u32>::new();
    let victim = arena.append(1);
    let mut first = arena.insert_many([10, 20, 30]);
    assert!(arena.free(victim));
    assert_eq!(arena.len(), 3);

    let second = arena.insert_many([40, 50]);
    assert_eq!(arena.span_or_empty(second), [40, 50]);
    assert_eq!(arena.len(), 5);

    let err = arena.try_insert_many([Ok(60), Err("boom"), Ok(70)]);
    assert_eq!(err, Err("boom"));
    assert_eq!(arena.len(), 5);
    assert_eq!(arena.storage_slice().len(), 6);

    let combined = arena.copy_span_pair(first, second);
    assert_eq!(arena.span_or_empty(combined), [10, 20, 30, 40, 50]);
    assert_eq!(arena.len(), 10);

    // Relocating non-tail `first` via `append_to_span` copies once and appends cleanly.
    let appended = arena.append_to_span(&mut first, 35);
    assert_eq!(*arena.get(appended), 35);
    assert_eq!(arena.span_or_empty(first), [10, 20, 30, 35]);
    assert_eq!(arena.len(), 14);

    // `for_each_mut` over explicit metadata visits only live slots.
    let mut visited = 0usize;
    arena.for_each_mut(|_, value| {
        *value += 1;
        visited += 1;
    });
    assert_eq!(visited, 14);
    assert_eq!(arena.span_or_empty(first), [11, 21, 31, 36]);

    // Single-pass `from_storage` validation preserves error precedence for zero gen vs fresh mismatch.
    let zero_gen_err = Arena::from_storage(
        0u32,
        vec![1, 2],
        Some(ArenaSlotStorage {
            generations: vec![1, 0],
            occupied: vec![true, true],
            free_indices: Vec::new(),
        }),
        1,
        true,
    );
    assert_eq!(
        zero_gen_err.unwrap_err(),
        "arena slot roster has a zero generation"
    );

    let fresh_mismatch_err = Arena::from_storage(
        0u32,
        vec![1, 2],
        Some(ArenaSlotStorage {
            generations: vec![1, 2],
            occupied: vec![true, true],
            free_indices: Vec::new(),
        }),
        1,
        true,
    );
    assert_eq!(
        fresh_mismatch_err.unwrap_err(),
        "arena fresh storage disagrees with its slot roster"
    );

    let fresh_vacant_err = Arena::from_storage(
        0u32,
        vec![1, 2],
        Some(ArenaSlotStorage {
            generations: vec![1, 1],
            occupied: vec![true, false],
            free_indices: vec![2],
        }),
        1,
        true,
    );
    assert_eq!(
        fresh_vacant_err.unwrap_err(),
        "arena fresh storage disagrees with its slot roster"
    );
}
