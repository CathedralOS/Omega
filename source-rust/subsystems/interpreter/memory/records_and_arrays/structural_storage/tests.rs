use super::*;
use crate::boundary::values::StructuralFieldNamespace;
use terminal_psi::StructuralPathSegment;
#[test]
fn byte_cells_keep_both_namespaces_under_empty_root() {
    let root = StructuralRuntimePlace::identity_start(u64::MAX);
    let mut map = BTreeMap::new();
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
        let mut map = BTreeMap::new();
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
