/*
Semantic judgments for activation storage, arrival storage, borrowed storage projections, and
storage dependency tracking across `TerminalMachine` blocks.
*/

#[path = "storage/native_borrows/native_borrows.rs"]
pub mod native_borrows;
pub mod place_paths;
pub mod type_graph;

#[path = "storage/activation_storage/activation_storage.rs"]
pub mod activation_storage;
pub(crate) mod arrival_storage;
#[path = "storage/borrowed_storage/borrowed_storage.rs"]
pub mod borrowed_storage;
pub(crate) mod calling_storage;
#[path = "storage/collections/backing.rs"]
pub(crate) mod collection_backing;
#[path = "storage/collections/element_representation.rs"]
pub(crate) mod element_representation;
#[path = "storage/collections/representation_regions.rs"]
pub(crate) mod representation_regions;
pub(crate) mod run_custody;
pub(crate) mod storage_dependencies;
pub(crate) mod storage_regions;
pub(crate) mod structural_locals;
pub(crate) mod zero_valid_storage;

pub(crate) fn storage_use_root(
    used: terminal_psi::StructuralStorageUse<'_>,
) -> Option<semantic_vocabulary::PlaceId> {
    use terminal_psi::StructuralStorageUse;
    match used {
        StructuralStorageUse::Place(root)
        | StructuralStorageUse::Canonical { root, .. }
        | StructuralStorageUse::ObservedField { root, .. } => Some(root),
        StructuralStorageUse::Projection(projection) => Some(projection.root),
        StructuralStorageUse::Element { descriptor, .. } => Some(descriptor.root),
        StructuralStorageUse::Type(_) => None,
    }
}

#[path = "storage/collections/owned_sequence_bounds.rs"]
pub(crate) mod owned_sequence_bounds;
#[path = "storage/plain_affine/plain_affine.rs"]
pub mod plain_affine;
pub mod program_storage_entry;
#[path = "storage/synchronization/synchronization.rs"]
pub mod synchronization;
