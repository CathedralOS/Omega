// Canonical wire codecs for modules, blocks, structural types, terms, packages,
// and service schemas. Each submodule owns the byte layout for one slice of the
// published Psi artifact and builds on the shared primitives in `wire_fields`
// (`Field`, `wire_record!`, `wire_enum!`, and `delegated_fields!`).
//
// `module_wire` drives the top-level `TerminalModule` section order; `block_wire`
// encodes basic-block operations and terminators; the sibling modules cover
// structural types, terms, package catalogs, and service schemas.

// Scope boundary: these codecs own deterministic byte encoding, tag dispatch,
// and structural well-formedness on decode (valid tags, canonical encodings,
// bounded counts, in-range arena spans). Semantic checking and cross-section
// canonical-order validation live outside `codecs`.

#[path = "block_wire/block_wire.rs"]
pub(crate) mod block_wire;
#[path = "module_wire/module_wire.rs"]
pub(crate) mod module_wire;
pub(crate) mod package_wire;
pub(crate) mod service_schema_wire;
pub(crate) mod structural_wire;
pub(crate) mod term_wire;
pub(crate) mod wire_fields;
