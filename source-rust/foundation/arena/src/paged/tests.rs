// Unit tests for `PagedArenaSet`, `OwnedInterner`, and `OwnedTextInterner`.

use std::sync::Arc;

use super::{FIRST_INDEX_WORDS, FIRST_TEXT_PAGE, OwnedInterner, OwnedTextInterner, PagedArenaSet};
use crate::Handle;

#[test]
fn checkpoint_shares_payloads_and_detaches_only_edited_pages() {
    let mut parent = PagedArenaSet::<String>::new();
    let first = parent.insert_many(["original".to_owned(), "neighbor".to_owned()]);
    parent.begin_page(2);
    let second = parent.append("second page".to_owned());
    parent.share_pages();
    let mut child = parent.clone();
    assert_eq!(parent, child);
    assert!(std::ptr::eq(
        parent.get(first.start()),
        child.get(first.start())
    ));
    assert!(std::ptr::eq(parent.get(second), child.get(second)));
    child.begin_page(3);
    let extension = child.append("child only".to_owned());
    assert!(std::ptr::eq(
        parent.get(first.start()),
        child.get(first.start())
    ));
    child.span_mut(first).unwrap()[0].push_str(" changed");
    assert_eq!(parent.get(first.start()), "original");
    assert_eq!(child.get(first.start()), "original changed");
    assert!(std::ptr::eq(parent.get(second), child.get(second)));
    assert!(!parent.is_valid(extension));
    assert!(child.free(second));
    assert_eq!(parent.get(second), "second page");
    drop(parent);
    assert_eq!(child.get(extension), "child only");
}

#[test]
fn workers_hand_back_only_pages_from_their_split_generation() {
    let mut baseline = PagedArenaSet::<String>::new();
    let prefix = baseline.append("prefix".to_owned());
    baseline.begin_page(5);
    let earlier = baseline.append("earlier page".to_owned());
    baseline.share_pages();
    let split = baseline.latest_generation() + 1;
    assert_eq!(split, 6);
    let restored = baseline.current_generation();

    let mut outputs = Vec::new();
    let mut minted = Vec::new();
    for worker in 0..2u32 {
        let mut fork = baseline.clone();
        fork.begin_page(split + worker);
        let handle = fork.append(format!("worker {worker}"));
        assert_eq!(fork.get(prefix), "prefix");
        assert_eq!(fork.get(earlier), "earlier page");
        let pages = fork.take_pages_from(split, restored);
        assert_eq!(fork, baseline);
        minted.push(handle);
        outputs.push(pages);
    }
    let mut owner = baseline.clone();
    for pages in outputs {
        owner.adopt_additional_pages(pages);
    }
    assert_eq!(owner.get(prefix), "prefix");
    assert_eq!(owner.get(earlier), "earlier page");
    assert_eq!(owner.get(minted[0]), "worker 0");
    assert_eq!(owner.get(minted[1]), "worker 1");
    assert_eq!(
        owner
            .iter()
            .map(|(_, row)| row.as_str())
            .collect::<Vec<_>>(),
        ["prefix", "earlier page", "worker 0", "worker 1"]
    );
    assert_eq!(owner.len(), 4);
}

#[test]
fn late_page_directory_spans_only_additional_pages() {
    let mut set = PagedArenaSet::<String>::new();
    set.begin_page(90_000);
    let late = set.append("late".to_owned());
    assert_eq!(set.page_positions.len(), 1);
    set.begin_page(90_002);
    let later = set.append("later".to_owned());
    assert_eq!(set.page_positions.len(), 3);
    set.begin_page(80_000);
    let earlier = set.append("earlier".to_owned());
    assert_eq!(set.page_positions.len(), 10_003);
    assert_eq!(set.get(late), "late");
    assert_eq!(set.get(later), "later");
    assert_eq!(set.get(earlier), "earlier");
    assert!(!set.is_valid(Handle::<String>::from_parts(1, 90_001)));
    let taken = set.take_additional_pages();
    assert!(set.page_positions.is_empty());
    set.begin_page(95_000);
    let next = set.append("next".to_owned());
    assert_eq!(set.page_positions.len(), 1);
    assert_eq!(set.get(next), "next");
    set.adopt_additional_pages(taken);
    assert_eq!(set.get(late), "late");
    assert_eq!(set.get(earlier), "earlier");
    assert_eq!(set.get(next), "next");
}

#[test]
fn high_generation_page_has_no_empty_prefix() {
    let mut page = PagedArenaSet::<String>::with_generation(100_000);
    let value = page.append("value".to_owned());

    assert!(page.additional_pages.is_empty());
    assert_eq!(page.first_generation, 100_000);
    assert_eq!(page.get(value), "value");
}

#[test]
fn adopts_dense_pages_without_remapping_handles() {
    let mut first = PagedArenaSet::<String>::with_generation(1);
    let alpha = first.append("alpha".to_owned());
    let mut second = PagedArenaSet::<String>::with_generation(2);
    let beta = second.append("beta".to_owned());
    first.adopt(second);

    assert_eq!(first.get(alpha), "alpha");
    assert_eq!(first.get(beta), "beta");
    assert_eq!(first.len(), 2);
    assert_eq!(first.page_count(), 2);
}

#[test]
fn relocating_a_span_moves_only_that_small_roster_to_the_extension_page() {
    let mut first = PagedArenaSet::<String>::with_generation(1);
    let mut names = first.insert_many(["alpha".to_owned(), "beta".to_owned()]);
    first.begin_page(2);
    first.append_to_span(&mut names, "gamma".to_owned());

    assert_eq!(names.start().generation(), 2);
    assert_eq!(first.span_or_empty(names), ["alpha", "beta", "gamma"]);
}

#[test]
fn span_since_names_rows_appended_after_a_frontier_on_any_page() {
    let mut set = PagedArenaSet::<String>::new();
    set.append("before".to_owned());
    let same_page = set.frontier();
    set.append("first".to_owned());
    set.append("second".to_owned());
    assert_eq!(
        set.span_or_empty(set.span_since(same_page)),
        ["first", "second"]
    );
    assert!(set.span_since(set.frontier()).is_empty());

    let earlier_page = set.frontier();
    set.begin_page(2);
    set.append("later".to_owned());
    let span_after_page_change = set.span_since(earlier_page);
    assert_eq!(set.span_or_empty(span_after_page_change), ["later"]);
    assert!(earlier_page.contains(span_after_page_change.start()));

    // A frontier from a newer page must yield an empty span against an earlier
    // current generation (for example after resetting back to the first page).
    let newer_page_frontier = set.frontier();
    set.reset_retain_capacity();
    set.append("fresh".to_owned());
    assert!(set.span_since(newer_page_frontier).is_empty());
}

#[test]
fn revision_grows_with_every_mutation_and_page() {
    let mut set = PagedArenaSet::<String>::new();
    let empty = set.revision();
    let handle = set.append("value".to_owned());
    let appended = set.revision();
    set.get_mut(handle).push('!');
    let rewritten = set.revision();
    set.begin_page(2);
    let paged = set.revision();
    assert!(empty < appended && appended < rewritten && rewritten < paged);
}

#[test]
fn revision_distinguishes_page_contents_from_selected_generation() {
    let mut original = PagedArenaSet::<u64>::new();
    original.append(10);
    let original_revision = original.revision();
    let mut replacement = PagedArenaSet::<u64>::new();
    replacement.append(20);
    let replacement_revision = replacement.revision();

    // Selecting a later, still empty page must not disguise different contents
    // as the epoch of replacement storage retained by the same parent index.
    let generation = u32::try_from(replacement_revision - original_revision + 1)
        .expect("this test's two queries fit one generation gap");
    original.begin_page(generation);
    assert_ne!(original.revision(), replacement.revision());
    assert_eq!(
        replacement
            .iter()
            .map(|(_, value)| *value)
            .collect::<Vec<_>>(),
        [20]
    );
    assert_eq!(
        original.iter().map(|(_, value)| *value).collect::<Vec<_>>(),
        [10]
    );
}

#[test]
fn revision_tracks_paged_mutation_and_transfer_routes() {
    let mut rows = PagedArenaSet::<u64>::new();
    let first = rows.insert_many([10, 20]);
    let mut previous = rows.revision();
    rows.share_pages();
    let mut copy = rows.clone();
    assert_eq!(rows.revision(), previous);
    assert_eq!(copy.revision(), previous);
    let mut changed = |rows: &PagedArenaSet<u64>| {
        let current = rows.revision();
        assert_ne!(current, previous);
        assert_eq!(rows.revision(), current);
        previous = current;
    };
    *rows.get_mut(first.start()) += 1;
    changed(&rows);
    rows.span_mut(first).expect("first span")[1] += 1;
    changed(&rows);
    rows.for_each_mut(|_, value| *value += 1);
    changed(&rows);
    let frontier = rows.frontier();
    rows.append(30);
    changed(&rows);
    rows.rewind_appended(frontier);
    changed(&rows);
    rows.begin_page(2);
    changed(&rows);
    let second = rows.append(40);
    changed(&rows);
    rows.span_mut_or_empty(crate::HandleSpan::from_parts(second, 1))[0] += 1;
    changed(&rows);
    assert!(rows.free(second));
    changed(&rows);
    let taken = rows.take_additional_pages();
    changed(&rows);
    rows.adopt_additional_pages(taken);
    changed(&rows);
    let taken = rows.take_pages_from(2, 1);
    changed(&rows);
    rows.adopt_additional_pages(taken);
    changed(&rows);
    copy.clone_from(&rows);
    assert_eq!(copy.revision(), rows.revision());
    assert_eq!(copy, rows);
    rows.reset_retain_capacity();
    changed(&rows);
    let mut supplied = PagedArenaSet::with_generation(3);
    supplied.append(50);
    rows.adopt(supplied);
    changed(&rows);
    let mut moved = PagedArenaSet::new();
    moved.append(60);
    let before_relocation = moved.revision();
    moved
        .relocate_single_page(4, |_| {})
        .expect("fresh single page");
    assert_ne!(moved.revision(), before_relocation);
}

#[test]
fn relocating_a_stale_tail_span_counts_every_copied_row() {
    let mut set = PagedArenaSet::<String>::new();
    let mut stale = set.insert_many(["alpha".to_owned(), "beta".to_owned()]);
    set.append("tail".to_owned());
    set.append_to_span(&mut stale, "gamma".to_owned());
    assert_eq!(set.span_or_empty(stale), ["alpha", "beta", "gamma"]);
    assert_eq!(set.len(), set.iter().count());
}

#[test]
fn reset_returns_to_an_empty_first_page() {
    let mut set = PagedArenaSet::<String>::new();
    set.append("alpha".to_owned());
    set.begin_page(2);
    set.append("beta".to_owned());
    set.reset_retain_capacity();
    assert!(set.is_empty());
    assert_eq!(set.page_count(), 1);
    let handle = set.append("gamma".to_owned());
    assert_eq!((handle.generation(), handle.arena_index()), (1, 1));
}

#[test]
fn additional_pages_store_high_generations_without_empty_prefix() {
    let mut worker = PagedArenaSet::<u32>::new();
    worker.begin_page(4_000);
    let high_handle = worker.append(4_000);
    let taken = worker.take_additional_pages();
    assert_eq!(taken.additional_pages.len(), 1);
    assert_eq!(*taken.get(high_handle), 4_000);

    let mut merged = PagedArenaSet::<u32>::new();
    let mut handles = Vec::new();
    for generation in (2..=25).rev() {
        let mut single = PagedArenaSet::<u32>::new();
        single.begin_page(generation);
        handles.push((generation, single.append(generation * 10)));
        merged.adopt_additional_pages(single.take_additional_pages());
    }
    merged.adopt_additional_pages(taken);
    assert_eq!(merged.additional_pages.len(), 25);
    assert_eq!(merged.page_count(), 4_000);
    assert_eq!(*merged.get(high_handle), 4_000);
    for (generation, handle) in handles {
        assert_eq!(handle.generation(), generation);
        assert_eq!(*merged.get(handle), generation * 10);
    }
    assert!(!merged.is_valid(Handle::from_parts(1, 26)));
    assert!(!merged.is_valid(Handle::from_parts(1, 3_999)));
    assert!(!merged.is_valid(Handle::from_parts(1, 4_001)));
}

#[test]
fn retained_sparse_pages_preserve_holes_and_a_lazy_append_frontier() {
    let mut original = PagedArenaSet::<String>::with_generation(7);
    let first = original.append("first".into());
    original.begin_page(4_000);
    let retired = original.append("retired".into());
    let high = original.append("high".into());
    assert!(original.free(retired));
    original.share_pages();
    original.begin_page(12);
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&original, limits).unwrap();
    let mut restored: PagedArenaSet<String> = record_storage::decode(&bytes, limits).unwrap();

    assert_eq!(restored, original);
    assert!(!restored.is_valid(retired));
    assert_eq!(restored.get(first), "first");
    assert_eq!(restored.get(high), "high");
    let appended = restored.append("later".into());
    assert_eq!((appended.generation(), appended.arena_index()), (12, 1));
    assert_eq!(restored.get(appended), "later");
    assert_eq!(restored.len(), 3);
    assert_eq!(original.len(), 2);
    assert_eq!(restored.get(high), "high");
}

#[test]
fn retained_pages_refuse_inconsistent_generation_and_live_row_metadata() {
    let mut original = PagedArenaSet::<u32>::with_generation(7);
    original.append(10);
    original.begin_page(12);
    original.append(20);
    original.begin_page(4_000);
    original.append(30);
    let limits = record_storage::RecordLimits::default();
    let mut malformed = Vec::new();
    let mut duplicate = original.clone();
    duplicate.additional_pages[1].0 = 12;
    malformed.push(duplicate);
    let mut unordered = original.clone();
    unordered.additional_pages.swap(0, 1);
    malformed.push(unordered);
    let mut mismatched_page = original.clone();
    mismatched_page.additional_pages[1].0 = 4_001;
    malformed.push(mismatched_page);
    let mut wrong_count = original.clone();
    wrong_count.active_count += 1;
    malformed.push(wrong_count);
    let mut invalid_frontier = original;
    invalid_frontier.current_generation = 0;
    malformed.push(invalid_frontier);
    for value in malformed {
        let bytes = record_storage::encode(&value, limits).unwrap();
        assert!(record_storage::decode::<PagedArenaSet<u32>>(&bytes, limits).is_err());
    }
}

#[test]
#[should_panic(expected = "arena get received an unresolved handle")]
fn paged_set_get_refuses_a_handle_from_an_unknown_page() {
    let mut set = PagedArenaSet::<u32>::new();
    let value = set.insert(1);
    let _ = set.get(Handle::from_parts(
        value.arena_index(),
        value.generation() + 7,
    ));
}

#[test]
#[should_panic(expected = "arena get_mut received an unresolved handle")]
fn paged_set_get_mut_refuses_handle_zero() {
    let mut set = PagedArenaSet::<u32>::new();
    set.insert(1);
    *set.get_mut(Handle::invalid()) = 5;
}

#[test]
fn interned_keys_survive_clone_and_later_interning() {
    let interner = OwnedInterner::<Vec<&str>>::default();
    let first = interner.with_mut(|table| {
        table.push("writer");
        table.len() - 1
    });
    let copy = interner.clone();
    interner.with_mut(|table| table.push("record"));
    assert_eq!(interner.with(|table| table[first]), "writer");
    assert_eq!(copy.with(|table| table[first]), "writer");
}

#[test]
fn interner_equality_compares_the_values_at_each_live_slot() {
    let left = OwnedInterner::<Vec<u32>>::default();
    left.with_mut(|rows| rows.extend([5, 8]));
    let right = left.clone();
    assert_eq!(left, right);
    right.with_mut(|rows| rows[1] = 9);
    assert_ne!(left, right);

    let texts = OwnedTextInterner::default();
    texts.intern("alpha");
    let fork = texts.clone();
    assert_eq!(texts, fork);
    assert_eq!(texts.intern("beta"), fork.intern("other"));
    assert_ne!(texts, fork);
    let reordered = OwnedTextInterner::default();
    reordered.intern("beta");
    reordered.intern("alpha");
    assert_ne!(texts, reordered);
}

#[test]
fn parallel_text_interning_mints_each_key_once() {
    let interner = OwnedTextInterner::default();
    let keys = (0..(FIRST_TEXT_PAGE + FIRST_INDEX_WORDS) * 4)
        .map(|index| format!("key{index}"))
        .collect::<Vec<_>>();
    let seen = std::thread::scope(|scope| {
        let workers = (0..8)
            .map(|worker| {
                let (interner, keys) = (&interner, &keys);
                scope.spawn(move || {
                    let mut order = keys.iter().collect::<Vec<_>>();
                    order.rotate_left(worker * 97);
                    order
                        .into_iter()
                        .map(|key| (key.clone(), interner.intern(key)))
                        .collect::<std::collections::BTreeMap<_, _>>()
                })
            })
            .collect::<Vec<_>>();
        workers
            .into_iter()
            .map(|worker| worker.join().unwrap())
            .collect::<Vec<_>>()
    });
    assert!(seen.windows(2).all(|pair| pair[0] == pair[1]));
    assert_eq!(interner.len(), keys.len());
    let copy = interner.clone();
    let decoded: OwnedTextInterner = record_storage::decode(
        &record_storage::encode(&interner, Default::default()).unwrap(),
        Default::default(),
    )
    .unwrap();
    for (key, slot) in &seen[0] {
        assert_eq!(interner.text(*slot), Some(key.as_str()));
        assert_eq!(interner.slot(key), Some(*slot));
        assert_eq!(copy.text(*slot), Some(key.as_str()));
        assert_eq!(decoded.slot(key), Some(*slot));
    }
    assert_eq!(interner.slot("never interned"), None);
    assert_eq!(interner.text(keys.len()), None);
}

#[test]
fn text_forks_share_prefixes_but_number_and_append_independently() {
    let parent = OwnedTextInterner::default();
    for ordinal in 0..(FIRST_TEXT_PAGE * 3) {
        assert_eq!(parent.intern(&format!("prefix-{ordinal}")), ordinal);
    }
    let first = parent.clone();
    assert!(first.local.indexes[0].get().is_none());
    assert!(Arc::ptr_eq(&first.prefixes[0].storage, &parent.local));
    let prefix_text = first.text(0).unwrap().as_ptr();
    let prefix_index = first.prefixes[0].storage.current_index().words.as_ptr();
    let boundary = first.len();
    assert_eq!(parent.intern("parent-only"), boundary);
    assert_eq!(first.slot("parent-only"), None);
    assert_eq!(first.text(boundary), None);
    assert_eq!(first.intern("child-only"), boundary);
    // A key added later in the shared ancestor must not mask a local key.
    assert_eq!(parent.intern("child-only"), boundary + 1);
    assert_eq!(first.intern("child-only"), boundary);
    assert_eq!(parent.slot("child-only"), Some(boundary + 1));
    assert_eq!(first.text(0).unwrap().as_ptr(), prefix_text);
    assert_eq!(
        first.prefixes[0].storage.current_index().words.as_ptr(),
        prefix_index
    );
    assert_eq!(parent.slot("child-only"), Some(boundary + 1));

    let mut descendant = first;
    for generation in 0..24 {
        let child = descendant.clone();
        let boundary = child.len();
        let hidden = format!("ancestor-{generation}");
        descendant.intern(&hidden);
        assert_eq!(child.slot(&hidden), None);
        assert_eq!(child.text(boundary), None);
        assert_eq!(child.intern(&format!("descendant-{generation}")), boundary);
        assert_eq!(child.text(0).unwrap().as_ptr(), prefix_text);
        descendant = child;
    }
    drop(parent);
    assert_eq!(descendant.text(0), Some("prefix-0"));
    assert_eq!(descendant.text(usize::MAX), None);
    let bytes = record_storage::encode(&descendant, Default::default()).unwrap();
    let decoded: OwnedTextInterner = record_storage::decode(&bytes, Default::default()).unwrap();
    assert_eq!(decoded.texts_in_order(), descendant.texts_in_order());
    assert_eq!(
        record_storage::encode(&decoded, Default::default()).unwrap(),
        bytes
    );
}

#[test]
fn text_decoder_charges_storage_and_refuses_duplicate_or_invalid_text() {
    let mut limits = record_storage::RecordLimits::default();
    let interner = OwnedTextInterner::default();
    interner.intern("owned");
    let bytes = record_storage::encode(&interner, limits).unwrap();
    assert_eq!(
        bytes,
        record_storage::encode(&vec!["owned".to_owned()], limits).unwrap()
    );
    let required = record_storage::shared_allocation_bytes(std::alloc::Layout::new::<
        super::TextInternerStorage,
    >())
    .unwrap()
        + FIRST_TEXT_PAGE * std::mem::size_of::<std::sync::OnceLock<Box<str>>>()
        + FIRST_INDEX_WORDS * std::mem::size_of::<u64>()
        + "owned".len();
    limits.allocation = required;
    limits.depth = 1;
    assert!(record_storage::decode::<OwnedTextInterner>(&bytes, limits).is_ok());
    limits.depth = 0;
    assert!(record_storage::decode::<OwnedTextInterner>(&bytes, limits).is_err());
    limits.depth = 1;
    limits.allocation -= 1;
    assert!(record_storage::decode::<OwnedTextInterner>(&bytes, limits).is_err());
    limits.allocation = FIRST_INDEX_WORDS * std::mem::size_of::<u64>();
    assert!(record_storage::decode::<OwnedTextInterner>(&bytes, limits).is_err());
    let duplicate = record_storage::encode(
        &vec!["same".to_owned(), "same".to_owned()],
        Default::default(),
    )
    .unwrap();
    let error =
        record_storage::decode::<OwnedTextInterner>(&duplicate, Default::default()).unwrap_err();
    assert!(error.to_string().contains("duplicate interned text"));
    let mut invalid = bytes;
    *invalid.last_mut().unwrap() = 0xff;
    let error =
        record_storage::decode::<OwnedTextInterner>(&invalid, Default::default()).unwrap_err();
    assert!(error.to_string().contains("invalid UTF-8"));
}

#[test]
fn text_capacity_refusal_leaves_the_storage_unchanged() {
    let storage = super::TextInternerStorage::default();
    assert_eq!(storage.intern("first", 1), 0);
    assert!(std::panic::catch_unwind(|| storage.intern("second", 1)).is_err());
    assert_eq!(storage.len(), 1);
    assert_eq!(storage.slot("second"), None);
    assert_eq!(storage.intern("first", 1), 0);
    assert_eq!(storage.intern("second", 2), 1);
}

#[test]
fn parallel_text_interning_in_a_fork_keeps_one_private_number_per_key() {
    let parent = OwnedTextInterner::default();
    parent.intern("prefix");
    let child = parent.clone();
    parent.intern("hidden");
    std::thread::scope(|scope| {
        for _ in 0..8 {
            let child = &child;
            scope.spawn(move || {
                for ordinal in 0..300 {
                    let text = format!("new-{ordinal}");
                    let slot = child.intern(&text);
                    assert_eq!(child.slot(&text), Some(slot));
                    assert_eq!(child.text(slot), Some(text.as_str()));
                    assert_eq!(child.intern("prefix"), 0);
                    assert_eq!(child.slot("hidden"), None);
                }
            });
        }
    });
    assert_eq!(child.len(), 301);
    assert_eq!(parent.len(), 2);
    assert_eq!(parent.slot("new-0"), None);
}

#[test]
fn copy_span_pair_and_renumbered_text_encoding_preserve_exact_values() {
    let mut set = PagedArenaSet::<u32>::new();
    let first = set.insert_many([10, 20]);
    set.begin_page(4);
    let second = set.insert_many([30, 40, 50]);
    set.begin_page(9);
    let combined = set.copy_span_pair(first, second);
    assert_eq!(combined.start().generation(), 9);
    assert_eq!(set.span_or_empty(combined), &[10, 20, 30, 40, 50]);
    let taken = set.take_pages_from(4, 1);
    assert_eq!(taken.span_or_empty(second), &[30, 40, 50]);
    assert_eq!(taken.span_or_empty(combined), &[10, 20, 30, 40, 50]);

    let parent = OwnedTextInterner::default();
    parent.intern("charlie");
    parent.intern("alpha");
    let fork_a = parent.clone();
    let fork_b = parent.clone();
    assert_eq!(parent, fork_a);
    assert_eq!(fork_a, fork_b);
    parent.intern("beta");
    fork_a.intern("beta");
    fork_b.intern("delta");
    assert_eq!(parent, fork_a);
    assert_ne!(fork_a, fork_b);

    let numbers = parent.sorted_numbering();
    assert_eq!(numbers, vec![2, 0, 1]);
    let limits = record_storage::RecordLimits::default();
    let mut writer = record_storage::RecordWriter::new(limits);
    parent.write_renumbered(&mut writer, &numbers).unwrap();
    let bytes = writer.finish();
    let decoded: OwnedTextInterner = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(decoded.texts_in_order(), vec!["alpha", "beta", "charlie"]);

    let mut bad_writer = record_storage::RecordWriter::new(limits);
    assert!(parent.write_renumbered(&mut bad_writer, &[0, 1]).is_err());
    let mut oob_writer = record_storage::RecordWriter::new(limits);
    assert!(
        parent
            .write_renumbered(&mut oob_writer, &[0, 1, 9])
            .is_err()
    );
    let mut dup_writer = record_storage::RecordWriter::new(limits);
    assert!(
        parent
            .write_renumbered(&mut dup_writer, &[0, 1, 1])
            .is_err()
    );
}

#[test]
fn large_text_decode_presizes_one_index_and_identity_renumbering_fast_paths() {
    let limits = record_storage::RecordLimits::default();
    let interner = OwnedTextInterner::default();
    // 600 sorted strings cross FIRST_INDEX_WORDS / 2 (512) so decode pre-sizes to 2048 words.
    for ordinal in 0..600usize {
        assert_eq!(interner.intern(&format!("key-{ordinal:04}")), ordinal);
    }
    let identity_numbers = interner.sorted_numbering();
    assert_eq!(identity_numbers, (0..600u32).collect::<Vec<_>>());

    let plain_bytes = record_storage::encode(&interner, limits).unwrap();
    let mut writer = record_storage::RecordWriter::new(limits);
    interner
        .write_renumbered(&mut writer, &identity_numbers)
        .unwrap();
    assert_eq!(writer.finish(), plain_bytes);

    let decoded: OwnedTextInterner = record_storage::decode(&plain_bytes, limits).unwrap();
    assert_eq!(decoded.len(), 600);
    assert_eq!(
        decoded.local.current_index().words.len(),
        FIRST_INDEX_WORDS * 2
    );
    assert!(decoded.local.indexes[1].get().is_none());
    for ordinal in 0..600usize {
        let key = format!("key-{ordinal:04}");
        assert_eq!(decoded.slot(&key), Some(ordinal));
        assert_eq!(decoded.text(ordinal), Some(key.as_str()));
    }
    // Subsequent growth after pre-sized decode advances smoothly to generation 1.
    for ordinal in 600..1100usize {
        assert_eq!(decoded.intern(&format!("key-{ordinal:04}")), ordinal);
    }
    assert!(decoded.local.indexes[1].get().is_some());
    assert_eq!(decoded.slot("key-1099"), Some(1099));
}

#[test]
fn paged_iter_exact_double_ended_and_split_adopt_fast_paths() {
    let mut set = PagedArenaSet::<u32>::new();
    let h1 = set.append(10);
    let h2 = set.append(20);
    set.begin_page(4);
    let h3 = set.append(30);
    set.begin_page(6); // empty page between live pages
    let _empty_gen = set.current_generation();
    set.begin_page(9);
    let h4 = set.append(40);
    let h5 = set.append(50);

    // Exact size_hint and double-ended interleaved iteration across empty/non-empty pages.
    {
        let mut iter = set.iter();
        assert_eq!(iter.len(), 5);
        assert_eq!(iter.size_hint(), (5, Some(5)));
        assert_eq!(iter.next(), Some((h1, &10)));
        assert_eq!(iter.next_back(), Some((h5, &50)));
        assert_eq!(iter.len(), 3);
        assert_eq!(iter.next_back(), Some((h4, &40)));
        assert_eq!(iter.next(), Some((h2, &20)));
        assert_eq!(iter.next_back(), Some((h3, &30)));
        assert_eq!(iter.len(), 0);
        assert_eq!(iter.next(), None);
        assert_eq!(iter.next_back(), None);
    }

    // Reverse collect agrees with forward reverse.
    let forward: Vec<_> = set.iter().map(|(h, &v)| (h, v)).collect();
    let mut backward: Vec<_> = set.iter().rev().map(|(h, &v)| (h, v)).collect();
    backward.reverse();
    assert_eq!(forward, backward);

    // Empty split (past highest page) leaves page_positions intact.
    let empty_split = set.take_pages_from(20, 9);
    assert!(empty_split.is_empty());
    assert_eq!(set.len(), 5);
    assert_eq!(*set.get(h4), 40);

    // Partial split truncates kept page_positions in O(1).
    let tail = set.take_pages_from(9, 4);
    assert_eq!(set.len(), 3);
    assert_eq!(set.page_positions.len(), 1);
    assert_eq!(*set.get(h3), 30);
    assert!(!set.is_valid(h4));
    assert_eq!(tail.len(), 2);
    assert_eq!(*tail.get(h4), 40);
    assert_eq!(*tail.get(h5), 50);

    // Full split (split == 0) transfers additional_pages and directory directly.
    let rest = set.take_pages_from(2, 1);
    assert_eq!(set.len(), 2);
    assert!(set.page_positions.is_empty());
    assert_eq!(rest.len(), 1);
    assert_eq!(*rest.get(h3), 30);

    // Fast-path adopt into empty additional_pages + clone_from shared-page identity skip.
    set.adopt_additional_pages(rest);
    set.adopt_additional_pages(tail);
    assert_eq!(set.len(), 5);
    set.share_pages();
    let mut cloned = set.clone();
    cloned.clone_from(&set);
    assert_eq!(cloned, set);
    assert!(std::ptr::eq(cloned.get(h1), set.get(h1)));
    assert!(std::ptr::eq(cloned.get(h4), set.get(h4)));
}

#[test]
fn eq_shared_nth_and_cross_page_append_skip_redundant_work() {
    use std::cell::Cell;

    #[derive(Clone, Default, Debug)]
    struct Counted {
        value: u32,
        comparisons: std::rc::Rc<Cell<usize>>,
    }

    impl PartialEq for Counted {
        fn eq(&self, other: &Self) -> bool {
            self.comparisons.set(self.comparisons.get() + 1);
            self.value == other.value
        }
    }
    impl Eq for Counted {}

    let comparisons = std::rc::Rc::new(Cell::new(0));
    let item = |value: u32| Counted {
        value,
        comparisons: comparisons.clone(),
    };

    let mut base = PagedArenaSet::<Counted>::new();
    for value in 0..20 {
        base.append(item(value));
    }
    base.begin_page(3);
    for value in 20..40 {
        base.append(item(value));
    }
    base.share_pages();

    let mut fork = base.clone();
    comparisons.set(0);
    assert!(base.eq_shared(&fork));
    // Shared pages skip every element comparison across both pages.
    assert_eq!(comparisons.get(), 0);

    // Mutating one item on page 3 detaches only page 3; page 1 stays shared and is still skipped.
    let page3_handle = Handle::from_parts(1, 3);
    fork.get_mut(page3_handle).value = 999;
    comparisons.set(0);
    assert!(!base.eq_shared(&fork));
    assert_eq!(comparisons.get(), 1);

    // Editing one page in `fork` compares only that detached page, skipping the shared page.
    let mut cross_span = base.insert_many([item(100), item(101)]);
    base.begin_page(5);
    let appended = base.append_to_span(&mut cross_span, item(102));
    assert_eq!(base.get(appended).value, 102);
    assert_eq!(
        base.span_or_empty(cross_span)
            .iter()
            .map(|entry| entry.value)
            .collect::<Vec<_>>(),
        [100, 101, 102]
    );

    // Empty `copy_span_pair` returns empty without inserting rows.
    let before_len = fork.len();
    assert!(
        fork.copy_span_pair(crate::HandleSpan::empty(), crate::HandleSpan::empty())
            .is_empty()
    );
    assert_eq!(fork.len(), before_len);

    // Page-skipping `nth` and `nth_back` across non-empty, empty, and holed pages.
    let mut set = PagedArenaSet::<u32>::new();
    let a = set.append(1);
    let b = set.append(2);
    let c = set.append(3);
    assert!(set.free(b));
    set.begin_page(4);
    let _empty = set.current_generation();
    set.begin_page(7);
    let d = set.append(4);
    let e = set.append(5);
    let f = set.append(6);
    set.begin_page(10);
    let g = set.append(7);
    let expected = [(a, 1), (c, 3), (d, 4), (e, 5), (f, 6), (g, 7)];

    for index in 0..expected.len() {
        let mut iter = set.iter();
        let got = iter.nth(index).map(|(h, &v)| (h, v));
        assert_eq!(got, Some(expected[index]));
        assert_eq!(iter.len(), expected.len() - index - 1);

        let mut rev = set.iter();
        let got_back = rev.nth_back(index).map(|(h, &v)| (h, v));
        assert_eq!(got_back, Some(expected[expected.len() - 1 - index]));
        assert_eq!(rev.len(), expected.len() - index - 1);
    }

    // Interleaved nth / nth_back meeting in the middle + out-of-bounds exhaustion.
    let mut mixed = set.iter();
    assert_eq!(mixed.nth(1).map(|(h, &v)| (h, v)), Some((c, 3)));
    assert_eq!(mixed.nth_back(1).map(|(h, &v)| (h, v)), Some((f, 6)));
    assert_eq!(mixed.len(), 2);
    assert_eq!(mixed.nth_back(0).map(|(h, &v)| (h, v)), Some((e, 5)));
    #[allow(clippy::iter_nth_zero)]
    let next_item = mixed.nth(0).map(|(h, &v)| (h, v));
    assert_eq!(next_item, Some((d, 4)));
    assert_eq!(mixed.len(), 0);
    #[allow(clippy::iter_nth_zero)]
    let exhausted_item = mixed.nth(0);
    assert_eq!(exhausted_item, None);
    assert_eq!(mixed.nth_back(0), None);

    let mut exhausted = set.iter();
    assert_eq!(exhausted.nth(expected.len()), None);
    assert_eq!(exhausted.len(), 0);
    assert_eq!(exhausted.next_back(), None);
}

#[test]
#[should_panic(expected = "append rewind requires an unretired arena")]
fn rewind_appended_refuses_a_retired_page_even_when_live_count_matches_frontier() {
    let mut set = PagedArenaSet::<u32>::new();
    let first = set.append(10);
    let frontier = set.frontier();
    let _second = set.append(20);
    assert!(set.free(first));
    assert_eq!(set.len(), 1);
    // Live row count matches `frontier`, but physical storage has a retired slot
    // and a live row past `frontier`; rewinding must fail instead of succeeding silently.
    set.rewind_appended(frontier);
}

#[test]
fn rewind_appended_on_unmaterialized_page_keeps_lazy_page_and_rewinds_fresh_rows() {
    let mut set = PagedArenaSet::<u32>::new();
    let base = set.append(1);
    set.begin_page(4);
    let empty_frontier = set.frontier();
    set.rewind_appended(empty_frontier);
    assert!(set.additional_pages.is_empty());
    let kept = set.append(2);
    let after_kept = set.frontier();
    let dropped = set.append(3);
    set.rewind_appended(after_kept);
    assert_eq!(*set.get(base), 1);
    assert_eq!(*set.get(kept), 2);
    assert!(!set.is_valid(dropped));
    assert_eq!(set.len(), 2);
}

#[test]
fn parallel_text_interning_publishes_length_before_returning_slots() {
    let interner = Arc::new(OwnedTextInterner::default());
    let keys: Arc<Vec<String>> =
        Arc::new((0..1_200).map(|index| format!("symbol_{index}")).collect());
    let barrier = Arc::new(std::sync::Barrier::new(4));
    let mut handles = Vec::new();
    for worker in 0..4usize {
        let interner = Arc::clone(&interner);
        let keys = Arc::clone(&keys);
        let barrier = Arc::clone(&barrier);
        handles.push(std::thread::spawn(move || {
            barrier.wait();
            for round in 0..keys.len() {
                let key = &keys[(round + worker * 7) % keys.len()];
                let slot = interner.intern(key);
                assert!(
                    slot < interner.len(),
                    "intern returned unpublished slot {slot} >= len {}",
                    interner.len()
                );
                assert_eq!(interner.text(slot), Some(key.as_str()));
                assert_eq!(interner.slot(key), Some(slot));
            }
        }));
    }
    for handle in handles {
        handle.join().unwrap();
    }
    assert_eq!(interner.len(), keys.len());
}

#[test]
fn set_if_changed_preserves_shared_pages_and_updates_owned_pages() {
    let mut base = PagedArenaSet::<u32>::new();
    let first = base.append(10);
    let second = base.append(20);
    base.set_if_changed(first, 11);
    assert_eq!(*base.get(first), 11);

    base.share_pages();
    let mut fork = base.clone();
    assert!(std::ptr::eq(base.get(first), fork.get(first)));

    // Unchanged write on a shared page keeps the shared Arc intact.
    fork.set_if_changed(first, 11);
    assert!(std::ptr::eq(base.get(first), fork.get(first)));

    // Changed write on a shared page detaches only the fork.
    fork.set_if_changed(second, 25);
    assert_eq!(*base.get(second), 20);
    assert_eq!(*fork.get(second), 25);
    assert!(!std::ptr::eq(base.get(first), fork.get(first)));
}

#[test]
fn reset_retain_capacity_with_generation_recycles_storage_and_rejects_old_handles() {
    let mut set = PagedArenaSet::<u32>::with_generation(1);
    set.reserve(64);
    let old = set.append(42);
    set.begin_page(2);
    let _page2 = set.append(99);
    assert_eq!(set.len(), 2);

    set.reset_retain_capacity_with_generation(7);
    assert!(set.is_empty());
    assert_eq!(set.first_generation(), 7);
    assert_eq!(set.current_generation(), 7);
    assert!(!set.is_valid(old));

    let fresh = set.append(100);
    assert_eq!(fresh.generation(), 7);
    assert_eq!(fresh.arena_index(), 1);
    assert_eq!(*set.get(fresh), 100);
}
