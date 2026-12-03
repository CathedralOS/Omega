//! Type references, their canonical identities and substitutions.

pub mod boundary_values;
pub mod constant_arguments;
pub mod data_applications;
mod integer_families;
pub mod opaque_representations;
mod package_witness_size;
pub(crate) mod source_type_applications;
#[path = "type_identity/type_identity.rs"]
pub mod type_identity;
pub mod type_system;
