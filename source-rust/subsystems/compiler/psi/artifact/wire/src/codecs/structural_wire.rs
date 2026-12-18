// Wire encoders and decoders for structural type declarations, fields, places, paths,
// operation results, and machine structural signatures. Submodules pair local `wire_record!` /
// `wire_enum!` definitions with shared declaration codecs re-exported from
// `psi_declaration_encoding` so declaration headers and module bodies share one wire layout.

// This module owns binary framing, retired-tag refusals, and local structural checks such as
// validating reference-result sources against formal ingresses. Whole-module cross-reference
// and proof-scope validation live in `foundation_validation`.

pub(crate) use crate::semantic_module::*;

pub(crate) mod structural_field_wire;

pub(crate) mod structural_place_wire;

pub(crate) mod structural_result_wire;

pub(crate) mod structural_signature_wire;

pub(crate) mod structural_type_wire;
