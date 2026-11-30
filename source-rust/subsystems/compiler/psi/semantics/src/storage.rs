/*
Semantic judgments for activation storage, arrival storage, borrowed storage projections, and
storage dependency tracking across `TerminalMachine` blocks.
*/

pub mod native_borrows;
pub mod place_paths;
pub mod type_graph;

pub mod activation_storage;
pub(crate) mod arrival_storage;
pub mod borrowed_storage;
pub(crate) mod calling_storage;
pub(crate) mod collection_backing;
pub(crate) mod element_representation;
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

pub(crate) mod owned_sequence_bounds;
pub mod plain_affine;
pub mod program_storage_entry;
pub mod synchronization;
