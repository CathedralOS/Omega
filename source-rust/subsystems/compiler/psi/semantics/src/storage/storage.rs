// Semantic judgments for activation storage, arrival storage, borrowed storage
// projections, collection backing, plain-affine ownership, and synchronization
// progress across `TerminalMachine` blocks.
//
// Each concern lives in its own submodule grouped by domain: `activation/`
// tracks stack and call-boundary storage custody; `regions/` tracks borrowed
// projections, native borrows, and storage dependencies; `collections/` tracks
// sequence backing and element representations; `plain_affine/` tracks plain
// affine cleanup; and `synchronization/` checks lock order, spin waits,
// interrupt preemption, and private-cell progress.

#[path = "regions/native_borrows/native_borrows.rs"]
pub mod native_borrows;
pub mod place_paths;
pub mod type_graph;

#[path = "activation/activation_storage/activation_storage.rs"]
pub mod activation_storage;
#[path = "activation/arrival_storage.rs"]
pub(crate) mod arrival_storage;
#[path = "regions/borrowed_storage/borrowed_storage.rs"]
pub mod borrowed_storage;
#[path = "activation/calling_storage/calling_storage.rs"]
pub(crate) mod calling_storage;
#[path = "collections/backing.rs"]
pub(crate) mod collection_backing;
#[path = "collections/element_representation.rs"]
pub(crate) mod element_representation;
#[path = "collections/representation_regions.rs"]
pub(crate) mod representation_regions;
#[path = "regions/storage_dependencies.rs"]
pub(crate) mod storage_dependencies;
#[path = "regions/storage_regions.rs"]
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

#[path = "collections/owned_sequence_bounds.rs"]
pub(crate) mod owned_sequence_bounds;
#[path = "plain_affine/plain_affine.rs"]
pub mod plain_affine;
#[path = "synchronization/synchronization.rs"]
pub mod synchronization;

pub(crate) fn purge_thread_local_scratch() {
    plain_affine::purge_thread_local_scratch();
    synchronization::purge_thread_local_scratch();
}
