mod paths;
mod storage_projection;

pub use storage_projection::{StructuralStorageProjection, structural_borrowed_storage_projection};

pub(crate) use paths::resolve_structural_path;
