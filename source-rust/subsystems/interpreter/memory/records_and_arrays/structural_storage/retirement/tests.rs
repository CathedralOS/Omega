use super::*;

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
