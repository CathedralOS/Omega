use super::*;

#[test]
fn overlapping_windows_and_duplicate_loans_retire_by_exact_region() {
    let mut life = StorageLifetimes::default();
    let window = |start, end| Region::Elements {
        collection: place(7, &[2]),
        start,
        end,
        path: Vec::new(),
    };
    life.acquire_region(&window(1, 4));
    life.acquire_region(&window(1, 4));
    life.acquire_region(&window(1, 3));
    life.acquire_region(&window(2, 4));
    life.release_region(window(1, 4));
    life.release_region(window(1, 3));
    assert!(
        life.allocations
            .get(&7)
            .unwrap()
            .covers(&place(7, &[2, 1]), false)
    );
    life.release_region(window(1, 4));
    let allocation = life.allocations.get(&7).unwrap();
    assert!(!allocation.covers(&place(7, &[2, 1]), false));
    assert!(allocation.covers(&place(7, &[2, 2]), false));
    life.release_region(window(2, 4));
    assert!(life.allocations.get(&7).unwrap().ended());
}

fn place(opaque_identity: u64, indices: &[u64]) -> StructuralRuntimePlace {
    StructuralRuntimePlace {
        opaque_identity,
        path: indices
            .iter()
            .copied()
            .map(StructuralPathSegment::FixedIndex)
            .collect(),
    }
}

#[test]
fn suspended_owner_and_disjoint_loans_retire_independently() {
    let mut life = StorageLifetimes::default();
    let mut owner = StorageLoans::default();
    owner.place_ref(&place(0, &[]));
    life.frame(0, owner);
    let mut first = StorageLoans::default();
    first.place_ref(&place(0, &[1]));
    let mut second = StorageLoans::default();
    second.place_ref(&place(0, &[2]));
    life.frame(1, first);
    life.frame(2, second);
    life.frame(0, StorageLoans::default());
    life.frame(1, StorageLoans::default());
    let allocation = life.allocations.get(&0).unwrap();
    assert!(!allocation.covers(&place(0, &[1]), false));
    assert!(allocation.covers(&place(0, &[2, 3]), false));
    life.frame(2, StorageLoans::default());
    assert!(life.allocations.get(&0).unwrap().ended());
}

#[test]
fn replacing_a_field_releases_only_the_previous_loan() {
    let mut life = StorageLifetimes::default();
    let mut frame = StorageLoans::default();
    frame.place_ref(&place(42, &[]));
    life.frame(0, frame);
    for id in [11, 12] {
        let mut fields = StorageLoans::default();
        fields.place_ref(&place(id, &[]));
        fields.place_ref(&place(42, &[0]));
        life.transfer_fields(42, fields);
    }
    assert!(life.allocations.get(&11).unwrap().ended());
    assert!(!life.allocations.get(&12).unwrap().ended());
    life.frame(0, StorageLoans::default());
    assert!(life.allocations.get(&42).unwrap().ended());
}

#[test]
fn view_byte_and_mutable_byte_bindings_retain_backing_storage() {
    use crate::boundary::values::{
        StructuralByteSequenceRuntimeField, StructuralFieldNamespace, TerminalStructuralValue,
    };
    use crate::storage::byte_sequences::{
        ByteSequenceView, OriginalByteArrayWindow,
        binding::{ByteOwnerHome, ByteSequenceBinding},
        storage::ByteSequenceStorage,
    };
    use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralTypeId};

    let mut retained = StorageLoans::default();
    let array_place = PlaceId::new(3).unwrap();
    let array_type = StructuralTypeId::new(1).unwrap();
    let array_referent = place(101, &[2]);
    let array = ArrayStorage {
        referent: array_referent.clone(),
        home: ArrayStorageHome::Frame {
            depth: 1,
            place: array_place,
            structural_type: array_type,
        },
    };
    let storage = ByteSequenceStorage::copy(&[1, 2, 3, 4], None).unwrap();
    let bytes = ByteSequenceView::new(storage).with_original_array(OriginalByteArrayWindow {
        array,
        array_type,
        offset: 0,
        length: 4,
    });
    retained.primitive_endpoint(&PrimitiveStorageEndpoint::ViewByte { bytes, index: 1 });
    assert!(retained.arrays.contains(&(1, array_place)));
    assert!(
        retained
            .regions
            .iter()
            .any(|r| r.selected_suffix(&array_referent) == Some(&[]))
    );

    let field_parent = place(202, &[0]);
    let dummy_referent = TerminalStructuralValue {
        structural_type: StructuralTypeId::new(2).unwrap(),
        opaque_identity: 999,
        path: Vec::new(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    retained.byte_binding(&ByteSequenceBinding::MutableField {
        field: StructuralByteSequenceRuntimeField {
            parent: field_parent.clone(),
            namespace: StructuralFieldNamespace::Member,
            field: StructuralFieldId::new(1).unwrap(),
        },
        capacity: 16,
        parent_type: StructuralTypeId::new(2).unwrap(),
        referent: dummy_referent.clone(),
        descriptor_home: None,
    });
    assert!(
        retained
            .regions
            .iter()
            .any(|r| r.selected_suffix(&field_parent) == Some(&[]))
    );

    let storage_owner = place(303, &[]);
    retained.byte_binding(&ByteSequenceBinding::MutableOwner {
        home: ByteOwnerHome::Storage(storage_owner.clone()),
        capacity: 16,
        referent: dummy_referent,
        descriptor_home: None,
    });

    assert!(
        retained
            .regions
            .iter()
            .any(|r| r.selected_suffix(&storage_owner) == Some(&[]))
    );
}

#[test]
fn core_resident_cells_retain_structural_and_scalar_identities() {
    use crate::storage::provider_storage::core_resident::{
        CoreResidentPayload, CoreResidentStorage,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};

    let mut core_residents = CoreResidentStorage::default();
    let structural_val = TerminalStructuralValue {
        structural_type: StructuralTypeId::new(1).unwrap(),
        opaque_identity: 501,
        path: Vec::new(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    let scalar_home = place(502, &[]);
    core_residents
        .insert_cell(
            0x1000,
            CoreResidentPayload::Structural {
                value: structural_val,
                structural_type: StructuralTypeId::new(1).unwrap(),
            },
        )
        .unwrap();
    core_residents
        .insert_cell(
            0x1040,
            CoreResidentPayload::Scalar {
                home: scalar_home.clone(),
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
            },
        )
        .unwrap();

    assert_eq!(
        core_residents.ownership_transfers().collect::<Vec<_>>(),
        [(501, true), (502, true)]
    );
    core_residents.clear_cells_in_range(0x1000, 0x40).unwrap();
    assert_eq!(
        core_residents.ownership_transfers().collect::<Vec<_>>(),
        [(501, false)]
    );
}

#[test]
fn final_owner_releases_a_chain_of_descriptor_loans_without_recursing() {
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::byte_sequences::binding::ByteOwnerHome;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};

    let mut execution =
        TerminalExecution::start_with_program(empty_program(), &[], Default::default(), None, None)
            .unwrap();
    let value = |opaque_identity| TerminalStructuralValue {
        structural_type: StructuralTypeId::new(1).unwrap(),
        opaque_identity,
        path: Vec::new(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    let binding = PlaceId::new(1).unwrap();
    let mut head = execution.local_structural_identities.allocate().unwrap();
    for _ in 0..4096 {
        let next = execution.local_structural_identities.allocate().unwrap();
        execution
            .structural_byte_descriptors
            .insert(
                place(next, &[]),
                ByteSequenceBinding::MutableOwner {
                    home: ByteOwnerHome::Storage(place(head, &[])),
                    capacity: 1,
                    referent: value(head),
                    descriptor_home: None,
                },
            )
            .unwrap();
        head = next;
    }
    execution
        .structural_values
        .insert(binding, value(head))
        .unwrap();
    execution.settle_storage_transfers();
    assert_eq!(execution.structural_byte_descriptors.len(), 4096);
    assert_eq!(execution.storage_lifetimes.allocations.len(), 4097);
    // A write can change the last loan without issuing any new identity.
    assert!(!execution.has_pending_storage_transfers());
    execution
        .structural_byte_descriptors
        .remove(&place(head, &[]));
    assert!(execution.has_pending_storage_transfers());
    execution.settle_storage_transfers();
    assert_eq!(execution.storage_lifetimes.allocations.len(), 1);
    assert!(execution.structural_byte_descriptors.is_empty());
    execution.structural_values.remove(&binding);
    execution.settle_storage_transfers();
    assert!(execution.structural_byte_descriptors.is_empty());
    assert!(execution.storage_lifetimes.allocations.is_empty());
    assert!(execution.storage_lifetimes.frames.is_empty());
}

#[test]
fn published_alias_or_projection_on_either_root_prevents_a_local_move() {
    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};

    let mut execution =
        TerminalExecution::start_with_program(empty_program(), &[], Default::default(), None, None)
            .unwrap();
    let mut bind = |slot| {
        let place = PlaceId::new(slot).unwrap();
        let id = execution.local_structural_identities.allocate().unwrap();
        execution
            .structural_values
            .insert(
                place,
                TerminalStructuralValue::minted(id, StructuralTypeId::new(1).unwrap(), Vec::new()),
            )
            .unwrap();
        (place, id)
    };
    let (source, from) = bind(1);
    let (destination, to) = bind(2);
    // Newly issued temporaries have no published rows yet.
    assert!(execution.exclusive_move_roots(source, from, destination, to));
    execution.settle_storage_transfers();
    assert!(execution.exclusive_move_roots(source, from, destination, to));
    for id in [from, to] {
        for path in [&[][..], &[1][..]] {
            let mut loan = StorageLoans::default();
            loan.place_ref(&place(id, path));
            execution.storage_lifetimes.frame(1, loan);
            assert!(!execution.exclusive_move_roots(source, from, destination, to));
            execution
                .storage_lifetimes
                .frame(1, StorageLoans::default());
            assert!(execution.exclusive_move_roots(source, from, destination, to));
        }
    }
    // Once published, a missing owner must force the checked store.
    execution.storage_lifetimes.allocations.remove(&from);
    assert!(!execution.exclusive_move_roots(source, from, destination, to));
}

#[test]
fn live_activation_claim_owner_survives_storage_transfer_until_released() {
    use crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::byte_sequences::{ByteSequenceView, storage::ByteSequenceStorage};
    use semantic_vocabulary::StructuralTypeId;

    let mut execution =
        TerminalExecution::start_with_program(empty_program(), &[], Default::default(), None, None)
            .unwrap();
    let backing_type = StructuralTypeId::new(1).unwrap();
    let owner = TerminalStructuralValue::minted(
        execution.local_structural_identities.allocate().unwrap(),
        backing_type,
        Vec::new(),
    );
    let home = StructuralRuntimePlace::from(&owner);
    let bytes = ByteSequenceStorage::zeroed(8, None).unwrap();
    execution
        .structural_byte_storage
        .insert(
            home.clone(),
            StructuralByteArrayStorage::new(backing_type, ByteSequenceView::new(bytes), None),
        )
        .unwrap();
    execution
        .activation_storage
        .owners
        .insert(home.clone(), owner)
        .unwrap();

    // Settling storage transfers must keep the backing byte storage alive while
    // the activation claim remains owned, even when no frame value names `home`.
    execution.settle_storage_transfers();
    assert!(execution.structural_byte_storage.contains_key(&home));

    // Once the activation claim releases its owner, transfer releases the allocation.
    execution.activation_storage.owners.remove(&home);
    execution.settle_storage_transfers();
    assert!(!execution.structural_byte_storage.contains_key(&home));
    assert!(execution.storage_lifetimes.allocations.is_empty());
}
