// Unit tests for `RootedArena` and `RootRows` sharing, projection, and wire compatibility.

use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn row_equality_observes_values_not_storage_geometry() {
    let mut original = RootedArena::new();
    let span = original.insert_many([1u32, 2, 3]);
    let mut fork = original.clone();
    let borrowed = RootRows::from_slice(&[1u32, 2, 3]);
    assert_eq!(original.span_or_empty(span), borrowed);
    assert_eq!(fork.span_or_empty(span), borrowed);
    assert!(borrowed.starts_with(original.span_or_empty(span).slice(0..2)));
    assert!(
        !borrowed
            .slice(0..2)
            .starts_with(original.span_or_empty(span))
    );
    assert!(borrowed.starts_with(RootRows::default()));
    *fork.get_mut(span.start()) = 8;
    assert_eq!(original.span_or_empty(span), borrowed);
    assert_ne!(fork.span_or_empty(span), borrowed);
    assert_ne!(original.span_or_empty(span), borrowed.slice(0..2));
    assert_eq!(RootRows::<u32>::default(), borrowed.slice(0..0));
}

#[test]
fn empty_subranges_do_not_mint_a_handle_past_the_slot_domain() {
    let arena = RootedArena::<u8>::new();
    // This tests span arithmetic only: an empty subrange reads no row,
    // so it must not ask the owner for a one-past-end handle or record.
    let geometry = RootRows::retained(
        &arena,
        HandleSpan::from_parts(Handle::from_parts(u32::MAX, 1), 1),
    );
    assert!(geometry.slice(1..1).is_empty());
    assert!(geometry.slice(0..0).is_empty());
}

#[test]
fn borrowed_rows_preserve_exact_cardinality_and_logical_subranges() {
    let mut original = RootedArena::new();
    let span = original.insert_many(0u32..300);
    let mut fork = original.clone();
    fork.set(span.handle_at(129), 900);
    let rows = fork.span_or_empty(span);
    let selected = rows.slice(128..131);
    let contiguous = [128, 900, 130];
    let borrowed = RootRows::from_slice(&contiguous);
    assert_eq!(selected.to_vec(), borrowed.to_vec());
    assert_eq!(selected.as_array::<3>(), Some([&128, &900, &130]));
    assert!(selected.as_array::<2>().is_none());
    assert_eq!(
        selected.iter().rev().copied().collect::<Vec<_>>(),
        [130, 900, 128]
    );
    assert!(rows.slice(300..300).is_empty());
    assert!(RootRows::<u32>::default().as_array::<0>().is_some());
    assert_eq!(*original.get(span.handle_at(129)), 129);
}

#[test]
fn scalar_reads_validate_fresh_and_retired_roots() {
    let dense = Arena::with_capacity_and_generation(300, 7);
    let mut rows = RootedArena::from(dense);
    let roots = rows.insert_many(0..300u32);
    let mut successor = rows.clone();
    successor.set(roots.handle_at(129), 900);
    for owner in [&rows, &successor] {
        assert_eq!(owner.try_get(Handle::invalid()), None);
        assert_eq!(*owner.get(Handle::invalid()), 0);
        for position in [0, 127, 128, 129, 299] {
            assert!(owner.try_get(roots.handle_at(position)).is_some());
            assert!(owner.try_get(Handle::from_parts(position + 1, 0)).is_none());
            assert!(owner.try_get(Handle::from_parts(position + 1, 1)).is_none());
            assert!(owner.try_get(Handle::from_parts(position + 1, 8)).is_none());
        }
        assert!(owner.try_get(Handle::from_parts(301, 7)).is_none());
        assert!(owner.try_get(Handle::from_parts(u32::MAX, 7)).is_none());
    }
    let retired = roots.handle_at(129);
    assert!(successor.free(retired));
    let reused = successor.insert(901);
    assert_eq!(successor.try_get(retired), None);
    assert_eq!(successor.try_get(reused), Some(&901));
    assert_eq!(rows.try_get(retired), Some(&129));
    let appended = successor.append(902);
    assert_eq!(successor.try_get(appended), Some(&902));
    assert_eq!(rows.try_get(appended), None);
    let limits = record_storage::RecordLimits::default();
    for owner in [&rows, &successor] {
        let bytes = record_storage::encode(owner, limits).unwrap();
        let decoded: RootedArena<u32> = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(&decoded, owner);
        for handle in [retired, reused, appended] {
            assert_eq!(decoded.try_get(handle), owner.try_get(handle));
        }
    }
}

#[test]
fn iteration_starts_at_a_logical_slot_and_preserves_reused_generations() {
    let mut rows = RootedArena::new();
    let span = rows.insert_many(0u32..300);
    let retired = span.handle_at(129);
    assert!(rows.free(retired));
    let reused = rows.insert(900);
    assert_eq!(reused.arena_index(), retired.arena_index());
    assert_ne!(reused.generation(), retired.generation());
    let tail = rows
        .iter_from(128)
        .take(3)
        .map(|(handle, row)| (handle, *row))
        .collect::<Vec<_>>();
    assert_eq!(
        tail,
        [
            (span.handle_at(128), 128),
            (reused, 900),
            (span.handle_at(130), 130)
        ]
    );
    assert!(rows.iter_from(300).next().is_none());
    assert!(rows.iter_from(usize::MAX).next().is_none());
}

#[derive(Default)]
struct Tracked {
    copies: Arc<AtomicUsize>,
    value: usize,
}
impl Clone for Tracked {
    fn clone(&self) -> Self {
        self.copies.fetch_add(1, Ordering::Relaxed);
        Self {
            copies: Arc::clone(&self.copies),
            value: self.value,
        }
    }
}

#[test]
fn span_member_writes_check_the_entire_span_before_detaching() {
    let copies = Arc::new(AtomicUsize::new(0));
    let mut rows = RootedArena::new();
    let roots = rows.insert_many((0..3).map(|value| Tracked {
        copies: Arc::clone(&copies),
        value,
    }));
    let predecessor = rows.clone();
    let first = HandleSpan::from_parts(roots.start(), 1);
    let oversized = HandleSpan::from_parts(roots.start(), 4);
    let mut callbacks = 0;
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            rows.for_each_span_mut(oversized, |row| {
                callbacks += 1;
                row.value = 900;
            });
        }))
        .is_err()
    );
    assert_eq!(callbacks, 0);
    assert_eq!(copies.load(Ordering::Relaxed), 0);
    assert!(Arc::ptr_eq(
        &rows.associations[0],
        &predecessor.associations[0]
    ));
    assert!(Arc::ptr_eq(&rows.batches[0], &predecessor.batches[0]));
    let wrong_generation = HandleSpan::from_parts(
        Handle::from_parts(roots.start().arena_index(), roots.start().generation() + 1),
        1,
    );
    for (span, position) in [
        (first, 1),
        (first, usize::MAX),
        (oversized, 0),
        (wrong_generation, 0),
        (HandleSpan::empty(), 0),
    ] {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                rows.get_span_member_mut(span, position).value = 900;
            }))
            .is_err()
        );
        assert!(Arc::ptr_eq(
            &rows.associations[0],
            &predecessor.associations[0]
        ));
        assert!(Arc::ptr_eq(&rows.batches[0], &predecessor.batches[0]));
        assert_eq!(copies.load(Ordering::Relaxed), 0);
        assert_eq!(rows.get(roots.handle_at(1)).value, 1);
    }
    rows.get_span_member_mut(first, 0).value = 901;
    assert_eq!(copies.load(Ordering::Relaxed), 1);
    assert_eq!(rows.get(roots.start()).value, 901);
    assert_eq!(predecessor.get(roots.start()).value, 0);
    assert_eq!(rows.get(roots.handle_at(1)).value, 1);

    let retired = roots.handle_at(1);
    assert!(rows.free(retired));
    let reused = rows.insert(Tracked {
        copies: Arc::clone(&copies),
        value: 902,
    });
    let copies_before = copies.load(Ordering::Relaxed);
    // The selected first slot is live, but another slot in the requested
    // span retired. A scalar check on that first handle is insufficient.
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            rows.get_span_member_mut(roots, 0).value = 903;
        }))
        .is_err()
    );
    assert_eq!(copies.load(Ordering::Relaxed), copies_before);
    assert_eq!(rows.get(roots.start()).value, 901);
    rows.get_span_member_mut(HandleSpan::from_parts(reused, 1), 0)
        .value = 904;
    assert_eq!(rows.get(reused).value, 904);
    assert_eq!(predecessor.get(retired).value, 1);
}

#[test]
fn forks_and_projected_versions_copy_only_the_written_record() {
    let copies = Arc::new(AtomicUsize::new(0));
    let mut original = RootedArena::new();
    let roots = original.insert_many((0..400).map(|value| Tracked {
        copies: Arc::clone(&copies),
        value,
    }));
    let mut fork = original.clone();
    assert!(Arc::ptr_eq(
        &original.associations[0],
        &fork.associations[0]
    ));
    let projected = fork.project(roots, |record| record.value < 100 && record.value % 2 == 0);
    assert_ne!(roots.start(), projected.start());
    assert!(std::ptr::eq(
        original.get(roots.start()),
        fork.get(projected.start())
    ));
    assert_eq!(copies.load(Ordering::Relaxed), 0);
    fork.get_mut(projected.start()).value = 900;
    assert_eq!(copies.load(Ordering::Relaxed), 1);
    assert_eq!(fork.get(roots.start()).value, 0);
    assert_eq!(original.get(roots.start()).value, 0);
    fork.get_mut(projected.start()).value = 901;
    assert_eq!(copies.load(Ordering::Relaxed), 1);
    original.get_mut(roots.start()).value = 902;
    assert_eq!(copies.load(Ordering::Relaxed), 2);
    assert_eq!(fork.get(roots.start()).value, 0);
    assert_eq!(fork.get(projected.start()).value, 901);
    assert!(std::ptr::eq(
        original.get(roots.handle_at(1)),
        fork.get(roots.handle_at(1))
    ));
    assert!(Arc::ptr_eq(
        &original.associations[2],
        &fork.associations[2]
    ));
}

#[test]
fn aliases_protect_both_versions_without_an_external_fork() {
    let mut rows = RootedArena::new();
    let roots = rows.insert_many([String::from("first"), String::from("second")]);
    let projected = rows.project(roots, |_| true);
    rows.get_mut(roots.start()).push_str(" original");
    rows.get_mut(projected.handle_at(1)).push_str(" projected");
    assert_eq!(rows.get(projected.start()), "first");
    assert_eq!(rows.get(roots.handle_at(1)), "second");
}

#[test]
fn reserved_batches_survive_append_and_replacement_without_record_copies() {
    let copies = Arc::new(AtomicUsize::new(0));
    let mut rows = RootedArena::with_capacity(65);
    let original_pointer = rows.batches[0].as_ptr();
    let roots = rows.insert_many((0..65).map(|value| Tracked {
        copies: Arc::clone(&copies),
        value,
    }));
    assert_eq!(rows.batches.len(), 1);
    assert_eq!(rows.batches[0].as_ptr(), original_pointer);
    let original = rows.clone();
    rows.set(
        roots.start(),
        Tracked {
            copies: Arc::clone(&copies),
            value: 99,
        },
    );
    assert_eq!(copies.load(Ordering::Relaxed), 0);
    assert_eq!(original.get(roots.start()).value, 0);
    assert_eq!(rows.get(roots.start()).value, 99);
}

#[test]
fn logical_codec_and_retirement_order_match_the_contiguous_arena() {
    let mut contiguous = Arena::new();
    let roots = contiguous.insert_many((0..300u32).map(|value| value + 1));
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&contiguous, limits).unwrap();
    let mut rooted: RootedArena<u32> = record_storage::decode(&bytes, limits).unwrap();
    for offset in [240, 1, 129, 2] {
        assert!(contiguous.free(roots.handle_at(offset)));
        assert!(rooted.free(roots.handle_at(offset)));
    }
    for value in [400, 401, 402] {
        assert_eq!(rooted.insert(value), contiguous.insert(value));
    }
    let projection = rooted.project(HandleSpan::from_parts(roots.handle_at(3), 100), |value| {
        *value % 2 == 0
    });
    let expected = contiguous
        .span_or_empty(HandleSpan::from_parts(roots.handle_at(3), 100))
        .iter()
        .copied()
        .filter(|value| *value % 2 == 0)
        .collect::<Vec<_>>();
    let expected_projection = contiguous.insert_many(expected);
    assert_eq!(projection, expected_projection);
    assert_eq!(
        record_storage::encode(&rooted, limits).unwrap(),
        record_storage::encode(&contiguous, limits).unwrap()
    );
    let decoded: RootedArena<u32> =
        record_storage::decode(&record_storage::encode(&rooted, limits).unwrap(), limits).unwrap();
    assert_eq!(rooted, decoded);
    assert!(!rooted.is_valid(roots.handle_at(240)));
    assert!(rooted.span(roots).is_none());
    assert!(rooted.try_get(Handle::invalid()).is_none());
    assert_eq!(*rooted.get(Handle::invalid()), 0);
}

#[test]
fn views_cross_association_pages_and_retained_span_extension_keeps_old_rows() {
    let mut rows = RootedArena::new();
    let mut roots = rows.insert_many(0..300u32);
    let original = roots;
    rows.append(1000);
    rows.append_to_span(&mut roots, 300);
    assert_ne!(original.start(), roots.start());
    assert_eq!(
        rows.span_or_empty(roots)
            .iter()
            .copied()
            .collect::<Vec<_>>(),
        (0..301u32).collect::<Vec<_>>()
    );
    assert_eq!(rows.span_or_empty(original).len(), 300);
    let stale = HandleSpan::from_parts(
        Handle::from_parts(roots.start().arena_index(), 2),
        roots.count(),
    );
    assert!(rows.span(stale).is_none());
    assert!(std::ptr::eq(
        rows.get(original.start()),
        rows.get(roots.start())
    ));
    rows.get_mut(original.start()).clone_from(&99);
    assert_eq!(*rows.get(roots.start()), 0);
}

#[test]
fn shared_storage_does_not_make_nan_equal_to_itself() {
    let mut rows = RootedArena::new();
    rows.append(f64::NAN);
    assert_ne!(rows, rows.clone());
}

#[test]
fn retired_partial_pages_fit_the_charged_decode_allocation() {
    use record_storage::{RecordLimits, decode, encode};
    let mut contiguous = Arena::new();
    let roots = contiguous.insert_many(0..193u32);
    for handle in roots.handles() {
        assert!(contiguous.free(handle));
    }
    let bytes = encode(&contiguous, RecordLimits::default()).unwrap();
    let length = roots.len();
    let pages = length.div_ceil(ASSOCIATIONS_PER_PAGE);
    let additional = decoded_association_allocation::<u32>(length).unwrap();
    // The ordinary decoder charges the value, generation, occupancy and
    // free-list vectors. Rooted storage moves that free list, not copies it.
    let total = 13 * length + additional;
    let limits = RecordLimits {
        allocation: total,
        ..RecordLimits::default()
    };
    let decoded: RootedArena<u32> = decode(&bytes, limits).unwrap();
    assert!(
        decode::<RootedArena<u32>>(
            &bytes,
            RecordLimits {
                allocation: total - 1,
                ..limits
            }
        )
        .is_err()
    );
    let mut owned = decoded.associations.capacity()
        * std::mem::size_of::<Arc<Arena<RecordAddress<u32>>>>()
        + decoded.batches.capacity() * std::mem::size_of::<Arc<Vec<u32>>>()
        + std::mem::size_of::<Vec<u32>>()
        + 2 * std::mem::size_of::<usize>()
        + std::mem::size_of::<u32>()
        + 2 * std::mem::size_of::<usize>();
    for page in &decoded.associations {
        owned += std::mem::size_of::<Arena<RecordAddress<u32>>>()
            + 2 * std::mem::size_of::<usize>()
            + page.storage_allocation_bytes();
    }
    // Include the temporary counts, page-vector headers and occupancy
    // validation scratch that no longer exists on the returned value.
    owned += pages * (std::mem::size_of::<usize>() + std::mem::size_of::<Vec<u32>>()) + length;
    assert!(
        additional >= owned,
        "charged {additional} bytes, constructed {owned} bytes"
    );
    assert_eq!(
        decoded.associations[1]
            .storage_view()
            .slots
            .unwrap()
            .free_indices
            .capacity(),
        65
    );
}

#[test]
fn retirement_retains_each_replacement_and_decode_does_not_invoke_default() {
    static DEFAULTS: AtomicUsize = AtomicUsize::new(0);
    #[derive(Debug, PartialEq, Eq, record_storage::Record)]
    struct Stateful(u32);
    impl Default for Stateful {
        fn default() -> Self {
            Self(DEFAULTS.fetch_add(1, Ordering::Relaxed) as u32)
        }
    }
    let mut rows = RootedArena::new();
    let roots = rows.insert_many([Stateful(100), Stateful(101)]);
    let before = DEFAULTS.load(Ordering::Relaxed);
    for handle in roots.handles() {
        assert!(rows.free(handle));
    }
    assert_eq!(DEFAULTS.load(Ordering::Relaxed), before + 2);
    assert_eq!(
        rows.stored_values()
            .map(|value| value.0)
            .collect::<Vec<_>>(),
        [before as u32, before as u32 + 1]
    );
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&rows, limits).unwrap();
    let restored: RootedArena<Stateful> = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(rows, restored);
    assert_eq!(DEFAULTS.load(Ordering::Relaxed), before + 2);
}

#[test]
fn retiring_an_exclusive_record_releases_its_owned_payload() {
    #[derive(Default)]
    struct Payload(Arc<AtomicUsize>);
    impl Drop for Payload {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    let dropped = Arc::new(AtomicUsize::new(0));
    let mut rows = RootedArena::new();
    let handle = rows.append(Payload(Arc::clone(&dropped)));
    assert!(rows.free(handle));
    assert_eq!(dropped.load(Ordering::Relaxed), 1);
}

#[test]
fn over_aligned_zero_sized_sentinels_are_charged_before_sharing() {
    #[repr(align(4096))]
    #[derive(Default, record_storage::Record)]
    struct Aligned;
    let original = Arena::<Aligned>::new();
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&original, limits).unwrap();
    let required = decoded_association_allocation::<Aligned>(0).unwrap();
    assert!(shared_allocation_bytes(Layout::new::<Aligned>()).unwrap() >= 4096);
    assert!(required >= 4096);
    assert!(
        record_storage::decode::<RootedArena<Aligned>>(
            &bytes,
            record_storage::RecordLimits {
                allocation: required - 1,
                ..limits
            }
        )
        .is_err()
    );
    assert!(
        record_storage::decode::<RootedArena<Aligned>>(
            &bytes,
            record_storage::RecordLimits {
                allocation: required,
                ..limits
            }
        )
        .is_ok()
    );
}

#[test]
fn validated_views_keep_their_rows_when_a_fork_retires_and_reuses_slots() {
    let mut original = RootedArena::new();
    let roots = original.insert_many(0..300u32);
    let mut fork = original.clone();
    let view = original.span_or_empty(roots);
    assert!(fork.free(roots.handle_at(129)));
    let reused = fork.insert(900);
    assert_eq!(reused.arena_index(), roots.handle_at(129).arena_index());
    assert_ne!(reused.generation(), roots.start().generation());
    assert!(fork.span(roots).is_none());
    fork.set(roots.handle_at(1), 901);
    assert_eq!(
        view.iter().copied().collect::<Vec<_>>(),
        (0..300u32).collect::<Vec<_>>()
    );
    assert_eq!(view.get(300), None);
}

#[test]
fn extend_shared_shares_pages_and_detaches_only_mutated_slots() {
    let mut rows = RootedArena::new();
    let initial = rows.insert_many(1u32..=10);
    rows.extend_shared(400, 77);
    assert_eq!(rows.len(), 410);
    // Pages 1 and 2 are complete shared pages created in one extend_shared call.
    assert!(Arc::ptr_eq(&rows.associations[1], &rows.associations[2]));
    for slot in 1..=10u32 {
        assert_eq!(*rows.get(Handle::from_parts(slot, 1)), slot);
    }
    for slot in 11..=410u32 {
        assert_eq!(*rows.get(Handle::from_parts(slot, 1)), 77);
    }
    let shared_a = Handle::from_parts(130, 1);
    let shared_b = Handle::from_parts(260, 1);
    let shared_c = Handle::from_parts(410, 1);
    assert!(std::ptr::eq(rows.get(shared_a), rows.get(shared_b)));
    assert!(std::ptr::eq(rows.get(shared_a), rows.get(shared_c)));

    // Mutating one slot via `set` or `get_mut` detaches only that slot and page.
    let fork = rows.clone();
    rows.set(shared_a, 900);
    *rows.get_mut(shared_c) = 901;
    assert_eq!(*rows.get(shared_a), 900);
    assert_eq!(*rows.get(shared_b), 77);
    assert_eq!(*rows.get(shared_c), 901);
    assert_eq!(*fork.get(shared_a), 77);
    assert_eq!(*fork.get(shared_c), 77);
    assert!(Arc::ptr_eq(&rows.associations[2], &fork.associations[2]));

    // Freeing a shared slot and refilling via extend_shared preserves sibling shared rows.
    assert!(rows.free(shared_b));
    assert_eq!(rows.try_get(shared_b), None);
    assert_eq!(*rows.get(Handle::from_parts(261, 1)), 77);
    rows.extend_shared(3, 55);
    assert_eq!(rows.len(), 412);
    assert_eq!(*rows.get(Handle::from_parts(260, 2)), 55);
    assert_eq!(*rows.get(Handle::from_parts(411, 1)), 55);
    assert_eq!(*rows.get(Handle::from_parts(412, 1)), 55);
    assert_eq!(*rows.get(initial.handle_at(0)), 1);

    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&rows, limits).unwrap();
    let decoded: RootedArena<u32> = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(decoded, rows);
}

#[test]
fn eq_shared_and_starts_with_shared_skip_shared_pages_and_catch_mutations() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Clone, Debug)]
    struct Counted {
        value: u32,
        comparisons: Arc<AtomicUsize>,
    }
    impl Default for Counted {
        fn default() -> Self {
            Self {
                value: 0,
                comparisons: Arc::new(AtomicUsize::new(0)),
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
    let mut base = RootedArena::new();
    let base_span = base.insert_many((0..300u32).map(|value| Counted {
        value,
        comparisons: Arc::clone(&comparisons),
    }));

    let mut extended = base.clone();
    assert!(extended.eq_shared(&base));
    assert_eq!(comparisons.load(Ordering::Relaxed), 0);

    extended.append(Counted {
        value: 300,
        comparisons: Arc::clone(&comparisons),
    });
    let extended_span = HandleSpan::from_parts(Handle::from_parts(1, 1), extended.len() as u32);
    assert!(
        extended
            .span_or_empty(extended_span)
            .starts_with_shared(base.span_or_empty(base_span))
    );
    assert_eq!(
        comparisons.load(Ordering::Relaxed),
        0,
        "shared association pages and shared record references must skip element comparisons"
    );

    // Rewriting one slot inside page 1 with the same value only compares that detached slot.
    let detached = base_span.handle_at(150);
    extended.set(
        detached,
        Counted {
            value: 150,
            comparisons: Arc::clone(&comparisons),
        },
    );
    assert!(
        extended
            .span_or_empty(extended_span)
            .starts_with_shared(base.span_or_empty(base_span))
    );
    assert_eq!(comparisons.load(Ordering::Relaxed), 1);

    // Changing a prefix slot's value must be rejected.
    extended.set(
        detached,
        Counted {
            value: 999,
            comparisons: Arc::clone(&comparisons),
        },
    );
    assert!(
        !extended
            .span_or_empty(extended_span)
            .starts_with_shared(base.span_or_empty(base_span))
    );
    assert!(!extended.eq_shared(&base));
}

#[test]
fn shared_projection_keeps_association_pages_shared_and_prefix_skip_is_symmetric() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Clone, Debug)]
    struct Counted {
        value: u32,
        comparisons: Arc<AtomicUsize>,
    }
    impl Default for Counted {
        fn default() -> Self {
            Self {
                value: 0,
                comparisons: Arc::new(AtomicUsize::new(0)),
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

    // Projecting an already-shared extend_shared page must not detach it.
    let mut rows = RootedArena::new();
    rows.extend_shared(256, 42u32);
    let fork = rows.clone();
    let full = HandleSpan::from_parts(Handle::from_parts(1, 1), 256);
    let projected = rows.project(full, |_| true);
    assert_eq!(projected.len(), 256);
    assert!(Arc::ptr_eq(&rows.associations[0], &fork.associations[0]));
    assert!(Arc::ptr_eq(&rows.associations[1], &fork.associations[1]));

    // Symmetric starts_with_shared skips shared pages in both parent->child and child->parent directions.
    let comparisons = Arc::new(AtomicUsize::new(0));
    let mut parent = RootedArena::new();
    let base_span = parent.insert_many((0..260u32).map(|value| Counted {
        value,
        comparisons: Arc::clone(&comparisons),
    }));
    let mut child = parent.clone();
    child.append(Counted {
        value: 260,
        comparisons: Arc::clone(&comparisons),
    });
    assert!(
        parent
            .span_or_empty(base_span)
            .starts_with_shared(child.span_or_empty(base_span))
    );
    assert_eq!(comparisons.load(Ordering::Relaxed), 0);
}

#[test]
fn batched_insert_many_fresh_eq_shared_and_root_rows_nth_fast_paths() {
    let mut rows = RootedArena::new();
    assert!(rows.insert_many(std::iter::empty::<u32>()).is_empty());
    assert!(rows.batches.is_empty());

    // Partial page + multiple full pages + tail page in one batched insert_many.
    let first = rows.insert_many(0u32..10);
    let second = rows.insert_many(10u32..300);
    assert_eq!(rows.len(), 300);
    assert_eq!(first.len(), 10);
    assert_eq!(second.len(), 290);
    assert_eq!(
        rows.span_or_empty(first).to_vec(),
        (0..10).collect::<Vec<_>>()
    );
    assert_eq!(
        rows.span_or_empty(second).to_vec(),
        (10..300).collect::<Vec<_>>()
    );

    // Same-instance and unshared-fresh eq_shared agreement.
    assert!(rows.eq_shared(&rows));
    let mut rebuilt = RootedArena::new();
    rebuilt.insert_many(0u32..300);
    assert!(rows.eq_shared(&rebuilt));
    assert_eq!(rows, rebuilt);

    // RootRowsIter O(1) nth / nth_back and slice starts_with_shared fast paths.
    let view = rows.span_or_empty(second);
    let mut iterator = view.iter();
    assert_eq!(iterator.nth(100), Some(&110));
    assert_eq!(iterator.nth_back(50), Some(&249));
    assert_eq!(iterator.len(), 138);
    assert_eq!(iterator.nth(200), None);
    assert_eq!(iterator.next(), None);

    let slice = [10u32, 20, 30, 40];
    let slice_view = RootRows::from_slice(&slice);
    let prefix_view = RootRows::from_slice(&slice[..2]);
    assert!(slice_view.starts_with(prefix_view));
    assert!(slice_view.starts_with_shared(prefix_view));
    assert_eq!(slice_view.slice(0..2), prefix_view);
}
