//! Canonical wire codecs for modules, blocks, structural types, terms, packages, and service schemas.

#[path = "block_wire/block_wire.rs"]
pub(crate) mod block_wire;
#[path = "module_wire/module_wire.rs"]
pub(crate) mod module_wire;
pub(crate) mod package_wire;
pub(crate) mod service_schema_wire;
pub(crate) mod structural_wire;
pub(crate) mod term_wire;
pub(crate) mod wire_fields;
