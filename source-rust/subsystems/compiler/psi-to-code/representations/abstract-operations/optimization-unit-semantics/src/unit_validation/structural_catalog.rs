// Groups structural path resolution and borrowed-storage projection queries.

mod paths;
mod storage_projection;

pub use storage_projection::{
    StructuralStorageProjection, structural_borrowed_storage_projection,
    structural_borrowed_storage_projection_expected,
};

pub(crate) use paths::resolve_structural_path;
