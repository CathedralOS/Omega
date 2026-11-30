use super::*;
use register_model::RegisterViewId;
use selected_instructions::MachineEncodedEffects;

fn footprint(view: u16) -> SelectedFormDecodedFootprint {
    SelectedFormDecodedFootprint {
        register_reads: vec![RegisterViewId(view)],
        register_writes: vec![],
        implicit_defs: vec![],
        implicit_clobbers: vec![],
        encoded: MachineEncodedEffects::fallthrough_v1(vec![0], vec![]),
    }
}

#[test]
fn shared_rows_and_cloned_encodings_mutate_independently() {
    let mut store = SharedFootprints::default();
    let first = store.intern(footprint(1));
    let second = store.intern(footprint(1));
    assert_ne!(first, second);
    assert!(Arc::ptr_eq(&store.rows[first], &store.rows[second]));
    let original = store.clone();
    store.get_mut(first).unwrap().register_reads[0] = RegisterViewId(2);
    assert_eq!(store.get(first), Some(&footprint(2)));
    assert_eq!(store.get(second), Some(&footprint(1)));
    assert_eq!(original.get(first), Some(&footprint(1)));
}

#[test]
fn digest_collision_does_not_identify_different_evidence() {
    let mut store = SharedFootprints::default();
    let first = store.intern_in_bucket(footprint(1), [0; 32]);
    let second = store.intern_in_bucket(footprint(2), [0; 32]);
    let repeated = store.intern_in_bucket(footprint(1), [0; 32]);
    assert_eq!(store.get(first), Some(&footprint(1)));
    assert_eq!(store.get(second), Some(&footprint(2)));
    assert!(Arc::ptr_eq(&store.rows[first], &store.rows[repeated]));
    assert!(!Arc::ptr_eq(&store.rows[first], &store.rows[second]));
}

#[test]
fn mutated_unique_row_cannot_poison_its_old_content_bucket() {
    let mut store = SharedFootprints::default();
    let changed = store.intern(footprint(1));
    store.get_mut(changed).unwrap().register_reads[0] = RegisterViewId(2);
    let original = store.intern(footprint(1));
    assert_eq!(store.get(changed), Some(&footprint(2)));
    assert_eq!(store.get(original), Some(&footprint(1)));
}
