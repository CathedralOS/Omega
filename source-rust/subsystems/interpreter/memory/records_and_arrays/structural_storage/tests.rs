// Unit tests for subtree selection and pruning across both field namespaces and u64 identity extremes.

use super::*;
use crate::boundary::values::StructuralFieldNamespace;
use terminal_psi::StructuralPathSegment;
#[test]
fn byte_cells_keep_both_namespaces_under_empty_root() {
    let root = StructuralRuntimePlace::identity_start(u64::MAX);
    let mut map = FlatOrderedMap::new();
    for namespace in [
        StructuralFieldNamespace::Member,
        StructuralFieldNamespace::CasePayload,
    ] {
        map.insert(
            StructuralByteSequenceRuntimeField {
                parent: root.clone(),
                namespace,
                field: StructuralFieldId::new(1).unwrap(),
            },
            namespace,
        );
    }
    assert_eq!(cells(&map, &root).count(), 2);
    prune(&mut map, &root);
    assert!(map.is_empty());
}
#[test]
fn selects_and_prunes_only_the_exact_subtree_at_identity_extremes() {
    let field = StructuralFieldId::new(1).unwrap();
    for identity in [0, u64::MAX] {
        let root = StructuralRuntimePlace {
            opaque_identity: identity,
            path: vec![StructuralPathSegment::FixedIndex(0)],
        };
        let sibling = StructuralRuntimePlace {
            opaque_identity: identity,
            path: vec![],
        };
        let unrelated = StructuralRuntimePlace {
            opaque_identity: if identity == 0 { 1 } else { u64::MAX - 1 },
            path: root.path.clone(),
        };
        let mut map = FlatOrderedMap::new();
        map.insert(StructuralScalarRuntimeField::member(root.clone(), field), 1);
        map.insert(
            StructuralScalarRuntimeField {
                parent: root.clone(),
                namespace: StructuralFieldNamespace::CasePayload,
                field,
            },
            2,
        );
        map.insert(StructuralScalarRuntimeField::member(sibling, field), 3);
        map.insert(StructuralScalarRuntimeField::member(unrelated, field), 4);
        assert_eq!(
            cells(&map, &root)
                .map(|(_, value)| *value)
                .collect::<Vec<_>>(),
            vec![1, 2]
        );
        prune(&mut map, &root);
        assert_eq!(
            map.values()
                .copied()
                .collect::<std::collections::BTreeSet<_>>(),
            [3, 4].into_iter().collect()
        );
    }
}

#[test]
fn prune_rows_handles_empty_root_single_and_multi_child_subtrees() {
    let field = StructuralFieldId::new(1).unwrap();
    let mut rows = crate::storage::runtime_rows::RuntimeRows::new(None);
    let root_empty = StructuralRuntimePlace::identity_start(42);
    prune_rows(&mut rows, &root_empty);
    assert!(rows.is_empty());

    let child_zero = StructuralRuntimePlace {
        opaque_identity: 42,
        path: vec![StructuralPathSegment::FixedIndex(0)],
    };
    let child_one = StructuralRuntimePlace {
        opaque_identity: 42,
        path: vec![StructuralPathSegment::FixedIndex(1)],
    };
    let other_identity = StructuralRuntimePlace {
        opaque_identity: 43,
        path: vec![StructuralPathSegment::FixedIndex(0)],
    };

    rows.insert(
        StructuralScalarRuntimeField::member(child_zero.clone(), field),
        10u32,
    )
    .unwrap();
    rows.insert(
        StructuralScalarRuntimeField {
            parent: child_zero.clone(),
            namespace: StructuralFieldNamespace::CasePayload,
            field,
        },
        11,
    )
    .unwrap();
    rows.insert(
        StructuralScalarRuntimeField::member(child_one.clone(), field),
        20,
    )
    .unwrap();
    rows.insert(
        StructuralScalarRuntimeField::member(other_identity.clone(), field),
        30,
    )
    .unwrap();

    // Multi-child subtree prune under non-empty path preserves sibling and other identity.
    prune_rows(&mut rows, &child_zero);
    assert_eq!(rows.len(), 2);
    assert_eq!(
        rows.get(&StructuralScalarRuntimeField::member(
            child_one.clone(),
            field
        )),
        Some(&20)
    );
    assert_eq!(
        rows.get(&StructuralScalarRuntimeField::member(
            other_identity.clone(),
            field
        )),
        Some(&30)
    );

    // Single-child subtree prune under non-empty path.
    prune_rows(&mut rows, &child_one);
    assert_eq!(rows.len(), 1);

    // Root-path prune uses direct range extraction and leaves other identities untouched.
    rows.insert(
        StructuralScalarRuntimeField::member(child_zero.clone(), field),
        99,
    )
    .unwrap();
    prune_rows(&mut rows, &root_empty);
    assert_eq!(rows.len(), 1);
    assert_eq!(
        rows.get(&StructuralScalarRuntimeField::member(other_identity, field)),
        Some(&30)
    );
}

#[test]
fn sweep_visits_each_present_identity_once_across_gaps_and_extremes() {
    let field = StructuralFieldId::new(1).unwrap();
    let mut rows = crate::storage::runtime_rows::RuntimeRows::new(None);
    let identities = [0, 1, 800, u64::MAX - 1, u64::MAX];
    for opaque_identity in identities {
        for index in 0..128 {
            for namespace in [
                StructuralFieldNamespace::Member,
                StructuralFieldNamespace::CasePayload,
            ] {
                let parent = StructuralRuntimePlace {
                    opaque_identity,
                    path: vec![StructuralPathSegment::FixedIndex(index)],
                };
                rows.insert(
                    StructuralScalarRuntimeField {
                        parent,
                        namespace,
                        field,
                    },
                    index,
                )
                .unwrap();
            }
        }
    }
    let mut visited = Vec::new();
    retain_identities(&mut rows, |identity, _| {
        visited.push(identity);
        matches!(identity, 1 | 800 | u64::MAX)
    });
    assert_eq!(visited, identities);
    assert_eq!(rows.len(), 3 * 256);
    for identity in identities {
        let expected = if matches!(identity, 1 | 800 | u64::MAX) {
            256
        } else {
            0
        };
        assert_eq!(identity_cells(&rows, identity).count(), expected);
    }
    let live = [0, 1, 2, 799, 801, u64::MAX].into_iter().collect();
    retain_rooted(&mut rows, &live);
    assert_eq!(rows.len(), 512);
    assert_eq!(identity_cells(&rows, 1).count(), 256);
    assert_eq!(identity_cells(&rows, 800).count(), 0);
    assert_eq!(identity_cells(&rows, u64::MAX).count(), 256);
    retain_rooted(&mut rows, &crate::SortedIdSet::new());
    assert!(rows.is_empty());
}
