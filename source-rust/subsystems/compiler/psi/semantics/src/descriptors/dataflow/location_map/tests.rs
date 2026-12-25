use super::*;
use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;
use semantic_vocabulary::{PlaceId, StructuralFieldId};
use std::sync::atomic::{AtomicUsize, Ordering};

fn root(id: u64) -> DescriptorLocation {
    DescriptorLocation::whole(PlaceId::new(id).unwrap())
}

fn field(id: u64, f: u64) -> DescriptorLocation {
    let mut loc = root(id);
    loc.path.push(DescriptorPathSegment::Field(
        StructuralFieldId::new(f).unwrap(),
    ));
    loc
}

#[test]
fn historical_maps_share_untouched_directory_branches() {
    let before: LocationMap<_> = (1..=4096).map(|id| (root(id), id)).collect();
    let mut after = before.clone();
    after.insert(root(1), 17);
    assert_eq!(before.get(&root(1)), Some(&1));
    assert_eq!(after.get(&root(1)), Some(&17));
    // An edit on the first page must not even copy distant page handles.
    let last = before.pages.len() - 1;
    assert!(std::ptr::eq(&before.pages[last], &after.pages[last]));
    assert_eq!(after.get(&root(4096)), Some(&4096));
}

#[test]
fn sparse_directory_preserves_order_through_growth_and_removal() {
    let mut map = LocationMap::new();
    let mut keys = Vec::new();
    for step in 0..192u64 {
        let id = 1 + 4 * ((step * 73) % 192);
        for key in [id, u64::MAX - id] {
            assert_eq!(map.insert(root(key), key), None);
            keys.push(key);
        }
    }
    let saved = map.clone();
    for key in keys.iter().copied().step_by(2) {
        assert_eq!(map.remove(&root(key)), Some(key));
        assert_eq!(saved.get(&root(key)), Some(&key));
    }
    keys.sort_unstable();
    let sorted: Vec<_> = keys.into_iter().map(|key| (root(key), key)).collect();
    assert_eq!(saved.clone().into_iter().collect::<Vec<_>>(), sorted);
    let mut retained = saved;
    retained.retain(|location, _| location.root.get() > 1024);
    assert_eq!(map, retained);
    for (key, value) in retained {
        assert_eq!(map.remove(&key), Some(value));
    }
    assert!(map.is_empty());
}

#[test]
fn whole_root_finds_projected_rows_without_a_whole_root_entry() {
    let child = |id| {
        let mut location = root(id);
        location.path.push(DescriptorPathSegment::FixedIndex(0));
        location
    };
    let rows: LocationMap<_> = [1, 2, 3, 5, u64::MAX]
        .map(|id| (child(id), id))
        .into_iter()
        .collect();
    for id in [1, 2, 3, 5, u64::MAX] {
        assert_eq!(
            rows.descendants(root(id)).collect::<Vec<_>>(),
            [(&child(id), &id)]
        );
    }
    for missing in [4, 6, 9] {
        assert!(rows.descendants(root(missing)).next().is_none());
        assert_eq!(rows.get_whole(PlaceId::new(missing).unwrap()), None);
    }
    assert_eq!(rows.get_whole(PlaceId::new(1).unwrap()), None);
    let mut with_whole = rows.clone();
    with_whole.insert(root(1), 100);
    with_whole.insert(root(5), 500);
    assert_eq!(with_whole.get_whole(PlaceId::new(1).unwrap()), Some(&100));
    assert_eq!(with_whole.get_whole(PlaceId::new(5).unwrap()), Some(&500));
    assert_eq!(with_whole.get_whole(PlaceId::new(2).unwrap()), None);
    assert_eq!(with_whole.get(&child(1)), Some(&1));
}

#[derive(Debug)]
struct Counted {
    value: u64,
    copies: Arc<AtomicUsize>,
}

impl Clone for Counted {
    fn clone(&self) -> Self {
        self.copies.fetch_add(1, Ordering::Relaxed);
        Self {
            value: self.value,
            copies: Arc::clone(&self.copies),
        }
    }
}

impl PartialEq for Counted {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

fn counted_roots(
    ids: std::ops::RangeInclusive<u64>,
    copies: &Arc<AtomicUsize>,
) -> LocationMap<Counted> {
    ids.map(|id| {
        (
            root(id),
            Counted {
                value: id,
                copies: Arc::clone(copies),
            },
        )
    })
    .collect()
}

#[test]
fn rewriting_a_held_value_keeps_the_saved_page_shared() {
    let page = ROOTS_PER_PAGE;
    let held = page + 2;
    let copies = Arc::new(AtomicUsize::new(0));
    let before = counted_roots(1..=2 * page, &copies);
    let mut after = before.clone();
    after.insert(
        root(held),
        Counted {
            value: held,
            copies: Arc::clone(&copies),
        },
    );
    assert_eq!(copies.load(Ordering::Relaxed), 0);
    assert!(Arc::ptr_eq(&before.pages[1].1, &after.pages[1].1));
    // A different value still copies only its own page.
    after.insert(
        root(held),
        Counted {
            value: 7,
            copies: Arc::clone(&copies),
        },
    );
    assert_eq!(copies.load(Ordering::Relaxed), page as usize);
    assert!(Arc::ptr_eq(&before.pages[0].1, &after.pages[0].1));
    assert_eq!(before.get(&root(held)).unwrap().value, held);
    assert_eq!(after.get(&root(held)).unwrap().value, 7);
}

#[test]
fn retaining_from_a_saved_state_copies_only_the_rows_that_stay() {
    let page = ROOTS_PER_PAGE;
    let copies = Arc::new(AtomicUsize::new(0));
    let before = counted_roots(1..=3 * page, &copies);
    let mut after = before.clone();
    let mut asked = Vec::new();
    // Page 0 keeps every row, page 1 loses its odd roots and page 2 empties.
    after.retain(|location, _| {
        let id = location.root.get();
        asked.push(id);
        id <= page || (id <= 2 * page && id % 2 == 0)
    });
    assert_eq!(
        asked,
        (1..=3 * page).collect::<Vec<_>>(),
        "each row is asked once, in order"
    );
    let halved = (page / 2) as usize;
    assert_eq!(copies.load(Ordering::Relaxed), halved);
    assert!(Arc::ptr_eq(&before.pages[0].1, &after.pages[0].1));
    assert_eq!(after.pages.len(), 2);
    assert_eq!(
        after.keys().map(|key| key.root.get()).collect::<Vec<_>>(),
        (1..=page)
            .chain((page + 2..=2 * page).step_by(2))
            .collect::<Vec<_>>()
    );
    assert_eq!(before.iter().count(), 3 * page as usize);
    // `before` still holds page 0, so dropping root 2 copies its other rows.
    after.retain(|location, _| location.root.get() != 2);
    let rest = page as usize - 1;
    assert_eq!(copies.load(Ordering::Relaxed), halved + rest);
    // Once no saved state holds a page, retain filters it in place.
    drop(before);
    after.retain(|location, _| location.root.get() > page);
    assert_eq!(copies.load(Ordering::Relaxed), halved + rest);
    assert_eq!(after.pages.len(), 1);
}

#[test]
fn changing_one_snapshot_keeps_history_without_copying_every_root() {
    let copies = Arc::new(AtomicUsize::new(0));
    let before = (1..=1024)
        .map(|id| {
            (
                root(id),
                Counted {
                    value: id,
                    copies: Arc::clone(&copies),
                },
            )
        })
        .collect::<LocationMap<_>>();
    let mut after = before.clone();
    assert_eq!(copies.load(Ordering::Relaxed), 0);
    after.get_mut(&root(65)).unwrap().value = 700;
    assert_eq!(copies.load(Ordering::Relaxed), ROOTS_PER_PAGE as usize);
    let mut differences = Vec::new();
    after.for_each_difference(&before, |key, a, b| {
        differences.push((key.clone(), a.unwrap().value, b.unwrap().value));
    });
    assert_eq!(differences, [(root(65), 700, 65)]);
    assert_eq!(before.get(&root(65)).unwrap().value, 65);
    assert_eq!(after.get(&root(65)).unwrap().value, 700);
    assert_eq!(after.get(&root(64)).unwrap().value, 64);
    assert!(Arc::ptr_eq(&before.pages[0].1, &after.pages[0].1));
    assert!(Arc::ptr_eq(&before.pages[2].1, &after.pages[2].1));
    // Saving another state lets a field change without changing the whole
    // root beside it or either earlier state.
    let mut projected = root(65);
    projected.path.push(DescriptorPathSegment::Field(
        StructuralFieldId::new(1).unwrap(),
    ));
    let mut last = after.clone();
    last.insert(
        projected.clone(),
        Counted {
            value: 9,
            copies: Arc::clone(&copies),
        },
    );
    assert!(before.get(&projected).is_none());
    assert!(after.get(&projected).is_none());
    assert_eq!(last.get(&projected).unwrap().value, 9);
    assert_eq!(last.get(&root(65)).unwrap().value, 700);
}

#[test]
fn replace_subtree_drains_strict_descendants_and_keeps_siblings() {
    let mut deep = field(1, 1);
    deep.path.push(DescriptorPathSegment::FixedIndex(0));
    let mut deeper = field(1, 1);
    deeper.path.push(DescriptorPathSegment::FixedIndex(1));
    let sibling = field(1, 2);

    let mut map = LocationMap::from([
        (root(1), 10),
        (field(1, 1), 11),
        (deep.clone(), 110),
        (deeper.clone(), 111),
        (sibling.clone(), 12),
    ]);
    let before = map.clone();
    let pruned = SubtreeChange {
        inserted_root: false,
        removed_descendants: true,
    };
    assert_eq!(map.replace_subtree(field(1, 1), 99), pruned);
    assert_eq!(map.get(&root(1)), Some(&10));
    assert_eq!(map.get(&field(1, 1)), Some(&99));
    assert_eq!(map.get(&deep), None);
    assert_eq!(map.get(&deeper), None);
    assert_eq!(map.get(&sibling), Some(&12));
    assert_eq!(map.replace_subtree(root(1), 77), pruned);
    assert_eq!(map.get_whole(PlaceId::new(1).unwrap()), Some(&77));
    assert!(
        map.projected_rows(PlaceId::new(1).unwrap())
            .next()
            .is_none()
    );
    assert_eq!(before.get(&deep), Some(&110));
    assert_eq!(before.get(&sibling), Some(&12));
}

#[test]
fn sparse_roots_and_removal_keep_canonical_contents() {
    let mut locations = LocationMap::from([
        (root(u64::MAX), Some(7)),
        (root(65), None),
        (root(1), Some(9)),
    ]);
    assert_eq!(locations.pages.len(), 3);
    let before = locations.clone();
    locations.retain(|location, _| location.root.get() != 65);
    assert_eq!(before.get(&root(65)), Some(&None));
    assert_eq!(locations.get(&root(65)), None);
    let mut differences = Vec::new();
    before.for_each_difference(&locations, |key, a, b| {
        differences.push((key.clone(), a.copied(), b.copied()));
    });
    assert_eq!(differences, [(root(65), Some(None), None)]);
    assert_eq!(
        locations
            .iter()
            .map(|(key, value)| (key.root.get(), *value))
            .collect::<Vec<_>>(),
        [(1, Some(9)), (u64::MAX, Some(7))]
    );
    locations.retain(|_, _| false);
    assert_eq!(locations, LocationMap::new());
    assert_eq!(
        before
            .into_iter()
            .map(|(key, value)| (key.root.get(), value))
            .collect::<Vec<_>>(),
        [(1, Some(9)), (65, None), (u64::MAX, Some(7))]
    );
}

#[test]
fn update_compaction_keeps_the_last_write_per_exact_location() {
    let mut nested = field(1, 2);
    nested.path.push(DescriptorPathSegment::FixedIndex(1));
    let mut updates = vec![
        (root(3), 10),
        (nested.clone(), 20),
        (field(1, 2), 30),
        (root(1), 40),
        (root(3), 50),
        (field(1, 2), 60),
        (field(1, 1), 70),
        (nested.clone(), 80),
        (root(3), 90),
    ];
    let buffer = updates.as_ptr();
    let expected = [
        (root(1), 40),
        (field(1, 1), 70),
        (field(1, 2), 60),
        (nested, 80),
        (root(3), 90),
    ];
    sort_and_dedup_last_wins(&mut updates);
    assert_eq!(updates, expected);
    assert_eq!(updates.as_ptr(), buffer);
    sort_and_dedup_last_wins(&mut updates);
    assert_eq!(updates, expected);

    updates.extend([(root(3), 100), (root(3), 110)]);
    sort_and_dedup_last_wins(&mut updates);
    assert_eq!(updates.len(), expected.len());
    assert_eq!(updates.last(), Some(&(root(3), 110)));
}

#[test]
fn sorted_batches_reuse_single_page_storage_and_keep_every_row() {
    let mut initial = Vec::with_capacity(16);
    initial.extend((1..=8).map(|number| (field(1, number), number)));
    let mut locations = LocationMap::new();
    locations.extend_sorted(initial);
    let page = Arc::as_ptr(&locations.pages[0].1);
    locations.extend_sorted((9..=16).map(|number| (field(1, number), number)).collect());
    assert_eq!(Arc::as_ptr(&locations.pages[0].1), page);
    let PageData::Flat(rows) = locations.pages[0].1.as_ref() else {
        panic!("sixteen rows fit on a flat page");
    };
    assert_eq!(rows.len(), 16);
    for number in 1..=16 {
        assert_eq!(locations.get(&field(1, number)), Some(&number));
    }

    let saved = locations.clone();
    locations.extend_sorted(
        (8..=18)
            .map(|number| (field(1, number), number + 100))
            .collect(),
    );
    let common = saved.intersect_with(&locations, |left, right| left | right);
    for number in 1..=16 {
        assert_eq!(saved.get(&field(1, number)), Some(&number));
        let current = if number < 8 { number } else { number + 100 };
        assert_eq!(locations.get(&field(1, number)), Some(&current));
        assert_eq!(common.get(&field(1, number)), Some(&(number | current)));
    }
    assert_eq!(locations.get(&field(1, 18)), Some(&118));
    assert_eq!(common.get(&field(1, 17)), None);
}

#[test]
fn extend_sorted_matches_sequential_insert_and_preserves_shared_pages() {
    let mut base = LocationMap::new();
    for i in 1..=12u64 {
        base.insert(field(1, i), i);
    }
    let saved = base.clone();
    // Re-inserting identical values across >4 entries keeps the shared page untouched.
    let identical: Vec<_> = (2..=8u64).map(|i| (field(1, i), i)).collect();
    base.extend_sorted(identical);
    assert!(Arc::ptr_eq(&base.pages[0].1, &saved.pages[0].1));

    // Updating existing keys, inserting new keys across multiple pages, and
    // deduplicating via `Extend` must agree with sequential `insert`.
    let updates: Vec<_> = vec![
        (field(1, 2), 200),
        (field(1, 13), 130),
        (field(1, 2), 201),
        (field(5, 1), 51),
        (field(5, 2), 52),
        (field(9, 1), 91),
        (field(9, 2), 92),
    ];
    let mut expected = saved.clone();
    for (loc, val) in &updates {
        expected.insert(loc.clone(), *val);
    }
    base.extend(updates);
    assert_eq!(base, expected);
    assert_eq!(saved.get(&field(1, 2)), Some(&2));
}

#[test]
fn replace_subtrees_sorted_matches_sequential_replace_subtree() {
    let indexed = |r: u64, f: u64, idx: u64| {
        let mut loc = field(r, f);
        loc.path.push(DescriptorPathSegment::FixedIndex(idx));
        loc
    };
    let mut base = LocationMap::new();
    for r in [1u64, 5] {
        base.insert(root(r), r * 1000);
        for f in 1..=4u64 {
            base.insert(field(r, f), r * 100 + f);
            for idx in 0..3u64 {
                base.insert(indexed(r, f, idx), r * 100 + f * 10 + idx);
            }
        }
    }
    let saved = base.clone();
    let replacements = vec![
        (field(1, 1), 901),
        (field(1, 3), 903),
        (indexed(1, 3, 1), 9031),
        (field(5, 2), 952),
        (field(5, 4), 954),
        (field(9, 1), 991),
    ];
    let mut expected = saved.clone();
    for (loc, val) in &replacements {
        expected.replace_subtree(loc.clone(), *val);
    }
    base.replace_subtrees_sorted(replacements);
    assert_eq!(base, expected);
    assert_eq!(saved.get(&indexed(1, 1, 0)), Some(&110));

    // Unchanged leaf replacements on a shared page keep the page Arc shared.
    let shared_copy = base.clone();
    base.replace_subtrees_sorted(vec![(field(1, 1), 901), (field(5, 2), 952)]);
    assert_eq!(base, shared_copy);
    assert!(Arc::ptr_eq(&base.pages[0].1, &shared_copy.pages[0].1));
    assert!(Arc::ptr_eq(&base.pages[1].1, &shared_copy.pages[1].1));
}

#[test]
fn retain_for_roots_matches_retain_and_preserves_untouched_pages() {
    let mut map = LocationMap::new();
    for r in [1u64, 2, 5, 9] {
        map.insert(root(r), r * 10);
        map.insert(field(r, 1), r * 10 + 1);
        map.insert(field(r, 2), r * 10 + 2);
    }
    assert_eq!(map.rows_for_root(PlaceId::new(2).unwrap()).count(), 3);
    assert!(map.rows_for_root(PlaceId::new(3).unwrap()).next().is_none());

    let saved = map.clone();
    let target_roots = [PlaceId::new(2).unwrap(), PlaceId::new(9).unwrap()];
    let mut expected = saved.clone();
    expected.retain(|loc, val| !target_roots.contains(&loc.root) || *val % 2 == 0);
    map.retain_for_roots(&target_roots, |_, val| *val % 2 == 0);
    assert_eq!(map, expected);
    // Page for root 5 (page index 1) was untouched and stays Arc-shared.
    assert!(Arc::ptr_eq(&map.pages[1].1, &saved.pages[1].1));

    // Chunked page: untouched chunks stay Arc-shared and rows_for_root spans chunks.
    let p1 = PlaceId::new(1).unwrap();
    let p2 = PlaceId::new(2).unwrap();
    let p3 = PlaceId::new(3).unwrap();
    let large_projected: Vec<_> = (1..=200u64).map(|f| (field(2, f), f)).collect();
    let mut chunked = LocationMap::from_sorted_root_entries(vec![
        (p1, Some(10), Vec::new()),
        (p2, Some(20), large_projected),
        (p3, Some(30), Vec::new()),
    ]);
    assert!(matches!(chunked.pages[0].1.as_ref(), PageData::Chunked(_)));
    assert_eq!(chunked.rows_for_root(p2).count(), 201);
    let chunked_saved = chunked.clone();
    let mut chunked_expected = chunked_saved.clone();
    chunked_expected.retain(|loc, val| loc.root != p1 || *val % 2 != 0);
    chunked.retain_for_roots(&[p1], |_, val| *val % 2 != 0);
    assert_eq!(chunked, chunked_expected);
    if let (PageData::Chunked(after_chunks), PageData::Chunked(before_chunks)) = (
        chunked.pages[0].1.as_ref(),
        chunked_saved.pages[0].1.as_ref(),
    ) {
        assert!(Arc::ptr_eq(
            after_chunks.last().unwrap(),
            before_chunks.last().unwrap()
        ));
    }
}

#[test]
fn chunked_large_aggregate_isolates_neighbor_and_single_slot_writes() {
    let copies = Arc::new(AtomicUsize::new(0));
    let make = |v: u64| Counted {
        value: v,
        copies: Arc::clone(&copies),
    };
    let p1 = PlaceId::new(1).unwrap();
    let p2 = PlaceId::new(2).unwrap();
    let p3 = PlaceId::new(3).unwrap();
    let large_projected: Vec<_> = (1..=200u64).map(|f| (field(2, f), make(f))).collect();
    let before = LocationMap::from_sorted_root_entries(vec![
        (p1, Some(make(10)), Vec::new()),
        (p2, Some(make(20)), large_projected),
        (p3, Some(make(30)), Vec::new()),
    ]);
    assert!(matches!(before.pages[0].1.as_ref(), PageData::Chunked(_)));
    copies.store(0, Ordering::Relaxed);

    // Mutating scalar neighbor `p1` on the same 4-root page copies only `p1`'s
    // tiny chunk (1 row), never touching `p2`'s 200 projected slots.
    let mut after_neighbor = before.clone();
    after_neighbor.insert(root(1), make(11));
    assert_eq!(copies.load(Ordering::Relaxed), 1);
    assert_eq!(after_neighbor.get_whole(p1).unwrap().value, 11);
    assert_eq!(after_neighbor.get(&field(2, 150)).unwrap().value, 150);

    // Mutating 1 slot inside `p2` copies only one ~16-row chunk, not all 201 rows.
    copies.store(0, Ordering::Relaxed);
    let mut after_slot = before.clone();
    after_slot.insert(field(2, 123), make(999));
    let copied = copies.load(Ordering::Relaxed);
    assert!(
        copied <= CHUNK_SPLIT_THRESHOLD,
        "expected single-chunk copy <= {CHUNK_SPLIT_THRESHOLD}, got {copied}"
    );
    assert_eq!(after_slot.get(&field(2, 123)).unwrap().value, 999);
    assert_eq!(before.get(&field(2, 123)).unwrap().value, 123);

    // `for_each_difference` reports only the single changed slot across chunked pages.
    let mut diffs = Vec::new();
    after_slot.for_each_difference(&before, |k, a, b| {
        diffs.push((k.clone(), a.unwrap().value, b.unwrap().value));
    });
    assert_eq!(diffs, [(field(2, 123), 999, 123)]);

    // `projected_rows`, `projected_rows_starting_with`, and `descendants`
    // traverse chunk boundaries in order.
    assert_eq!(before.projected_rows(p2).count(), 200);
    assert_eq!(
        before
            .projected_rows_starting_with(
                p2,
                Some(DescriptorPathSegment::Field(
                    StructuralFieldId::new(123).unwrap()
                ))
            )
            .count(),
        1
    );
    assert_eq!(before.descendants(root(2)).count(), 201);
    assert_eq!(before.projected_rows(p1).count(), 0);
}

#[test]
fn subtree_coverage_crosses_chunks_and_expires_at_siblings_and_new_roots() {
    let indexed = |place, index| {
        let mut key = field(place, 1);
        key.path.push(DescriptorPathSegment::FixedIndex(index));
        key
    };
    let make_map = || {
        let mut map = LocationMap::new();
        for place in 1..=3 {
            for index in 0..96 {
                map.insert(indexed(place, index), index);
            }
            map.insert(field(place, 2), 100);
        }
        map
    };
    let replacements = vec![
        (field(1, 1), 200),
        (indexed(1, 25), 201),
        (indexed(1, 78), 202),
        (root(2), 300),
        (indexed(2, 36), 301),
        (indexed(3, 2), 400),
    ];
    let mut expected = make_map();
    for (key, value) in &replacements {
        expected.replace_subtree(key.clone(), *value);
    }
    for shared in [false, true] {
        let mut actual = make_map();
        let saved = shared.then(|| actual.clone());
        actual.replace_subtrees_sorted(replacements.clone());
        assert_eq!(actual, expected);
        assert_eq!(actual.get(&indexed(1, 25)), Some(&201));
        assert_eq!(actual.get(&indexed(1, 77)), None);
        assert_eq!(actual.get(&field(1, 2)), Some(&100));
        assert_eq!(actual.get(&field(2, 2)), None);
        assert_eq!(actual.get(&indexed(3, 0)), Some(&0));
        if let Some(snapshot) = saved {
            assert_eq!(snapshot, make_map());
        }
    }
}

#[test]
fn chunked_replace_subtree_and_batch_ops_agree_with_reference_map() {
    let indexed = |r: u64, f: u64, idx: u64| {
        let mut loc = field(r, f);
        loc.path.push(DescriptorPathSegment::FixedIndex(idx));
        loc
    };
    let mut map = LocationMap::new();
    let mut reference = std::collections::BTreeMap::new();
    for r in [1u64, 2, 3] {
        map.insert(root(r), r * 10_000);
        reference.insert(root(r), r * 10_000);
        for f in 1..=12u64 {
            map.insert(field(r, f), r * 1000 + f);
            reference.insert(field(r, f), r * 1000 + f);
            for idx in 0..5u64 {
                map.insert(indexed(r, f, idx), r * 1000 + f * 10 + idx);
                reference.insert(indexed(r, f, idx), r * 1000 + f * 10 + idx);
            }
        }
    }
    assert!(matches!(map.pages[0].1.as_ref(), PageData::Chunked(_)));

    // Whole-root replacement drains multiple full chunks on root 2.
    let saved = map.clone();
    assert!(map.replace_subtree(root(2), 42).removed_descendants);
    reference.retain(|k, _| !root(2).contains(k));
    reference.insert(root(2), 42);
    let actual: Vec<_> = map.iter().map(|(k, v)| (k.clone(), *v)).collect();
    let expected: Vec<_> = reference.iter().map(|(k, v)| (k.clone(), *v)).collect();
    assert_eq!(actual, expected);

    // Batch `replace_subtrees_sorted` across chunks matches sequential replacement.
    let mut batch_map = saved.clone();
    let mut seq_map = saved.clone();
    let replacements = vec![
        (field(1, 2), 701),
        (field(1, 9), 702),
        (root(2), 703),
        (field(3, 1), 704),
        (indexed(3, 6, 2), 705),
    ];
    batch_map.replace_subtrees_sorted(replacements.clone());
    for (k, v) in replacements {
        seq_map.replace_subtree(k, v);
    }
    assert_eq!(batch_map, seq_map);

    // No-op `replace_subtrees_sorted` preserves shared page pointer.
    let saved_after = batch_map.clone();
    batch_map.replace_subtrees_sorted(vec![(field(1, 2), 701), (root(2), 703)]);
    assert!(Arc::ptr_eq(&batch_map.pages[0].1, &saved_after.pages[0].1));

    // `intersect_with` assumes idempotent `merge` (matching `Arc::ptr_eq` reuse)
    // and agrees with key-by-key intersection across differing chunk layouts.
    let merged = saved.intersect_with(&batch_map, |a, b| (*a).min(*b));
    let mut expected_intersect = Vec::new();
    for (k, av) in saved.iter() {
        if let Some(bv) = batch_map.get(k) {
            expected_intersect.push((k.clone(), (*av).min(*bv)));
        }
    }
    let actual_intersect: Vec<_> = merged.iter().map(|(k, v)| (k.clone(), *v)).collect();
    assert_eq!(actual_intersect, expected_intersect);

    // `retain` across chunked pages preserves remaining order and empties removed chunks.
    let mut retained = saved.clone();
    retained.retain(|k, _| k.root.get() != 2);
    let expected_retained: Vec<_> = saved
        .iter()
        .filter(|(k, _)| k.root.get() != 2)
        .map(|(k, v)| (k.clone(), *v))
        .collect();
    assert_eq!(
        retained
            .iter()
            .map(|(k, v)| (k.clone(), *v))
            .collect::<Vec<_>>(),
        expected_retained
    );

    // `get_by_parts` matches `get` across flat and chunked pages, including
    // misses before the first entry, between entries, and after the last.
    let mut flat = LocationMap::new();
    flat.insert(field(2, 2), 22);
    flat.insert(indexed(2, 2, 1), 221);
    for target in [
        root(1),
        root(2),
        field(2, 1),
        field(2, 2),
        indexed(2, 2, 1),
        field(2, 3),
        root(5),
    ] {
        assert_eq!(
            flat.get_by_parts(target.root, &target.path),
            flat.get(&target)
        );
    }
    for (k, v) in saved.iter() {
        assert_eq!(saved.get_by_parts(k.root, &k.path), Some(v));
    }
    for miss in [
        root(4),
        field(1, 99),
        indexed(2, 5, 99),
        field(3, 99),
        root(99),
    ] {
        assert_eq!(saved.get_by_parts(miss.root, &miss.path), saved.get(&miss));
    }
}

#[test]
fn chunked_batch_extend_and_replace_match_oracle_for_unique_and_shared_pages() {
    let indexed = |id: u64, f: u64, idx: u64| DescriptorLocation {
        root: PlaceId::new(id).expect("non-zero place"),
        path: vec![
            DescriptorPathSegment::Field(
                semantic_vocabulary::StructuralFieldId::new(f).expect("non-zero field"),
            ),
            DescriptorPathSegment::FixedIndex(idx),
        ],
    };
    let to_vec =
        |m: &LocationMap<usize>| -> Vec<_> { m.iter().map(|(k, v)| (k.clone(), *v)).collect() };
    let mut base = LocationMap::new();
    let mut oracle = std::collections::BTreeMap::new();
    for f in 1..=8u64 {
        for idx in 0..24u64 {
            let loc = indexed(1, f, idx);
            let val = (f * 100 + idx) as usize;
            base.insert(loc.clone(), val);
            oracle.insert(loc, val);
        }
    }
    assert!(matches!(base.pages[0].1.as_ref(), PageData::Chunked(_)));
    for batch in [
        vec![(indexed(1, 1, 0), 9001), (indexed(1, 1, 1), 9002)],
        vec![(indexed(1, 4, 10), 9003), (indexed(1, 5, 2), 9004)],
        vec![(indexed(1, 8, 20), 9005), (indexed(1, 8, 99), 9006)],
    ] {
        for (k, v) in &batch {
            oracle.insert(k.clone(), *v);
        }
        let snap = base.clone();
        let mut shared = snap.clone();
        shared.extend_sorted(batch.clone());
        let mut unique = LocationMap::from_iter(to_vec(&snap));
        unique.extend_sorted(batch.clone());
        base = shared.clone();
        let expected: Vec<_> = oracle.iter().map(|(k, v)| (k.clone(), *v)).collect();
        assert_eq!(to_vec(&shared), expected);
        assert_eq!(to_vec(&unique), expected);
        let before_noop = base.clone();
        base.extend_sorted(batch);
        assert!(Arc::ptr_eq(&base.pages[0].1, &before_noop.pages[0].1));
    }
    let replace_batch = vec![
        (field(1, 2), 5555),
        (field(1, 5), 6666),
        (indexed(1, 8, 20), 7777),
    ];
    for (k, v) in &replace_batch {
        oracle.retain(|existing, _| !k.contains(existing));
        oracle.insert(k.clone(), *v);
    }
    let snap = base.clone();
    let mut shared = snap.clone();
    shared.replace_subtrees_sorted(replace_batch.clone());
    let mut unique = LocationMap::from_iter(to_vec(&snap));
    unique.replace_subtrees_sorted(replace_batch.clone());
    let expected: Vec<_> = oracle.iter().map(|(k, v)| (k.clone(), *v)).collect();
    assert_eq!(to_vec(&shared), expected);
    assert_eq!(to_vec(&unique), expected);
    let after_replace = shared.clone();
    shared.replace_subtrees_sorted(replace_batch);
    assert!(Arc::ptr_eq(&shared.pages[0].1, &after_replace.pages[0].1));
}
