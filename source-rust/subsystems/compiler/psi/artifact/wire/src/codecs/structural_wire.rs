/*
Canonical wire encoders and decoders for structural type declarations, fields, places, paths,
operation results, and machine structural signatures.
*/

pub(crate) use crate::semantic_module::*;

pub(crate) mod structural_field_wire;

pub(crate) mod structural_place_wire;

pub(crate) mod structural_result_wire;

pub(crate) mod structural_signature_wire;

pub(crate) mod structural_type_wire;
