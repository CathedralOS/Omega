// Extraction orchestration modules for Stage 05 (`prepared-typed-trees-to-chi`).

use super::*;

pub(in crate::side_table_lowering) mod callbacks_and_closed_reach;
#[path = "declaration_forms/declaration_forms.rs"]
pub(in crate::side_table_lowering) mod declaration_forms;
pub(in crate::side_table_lowering) mod post_storage;
#[path = "roots_lowering/roots_lowering.rs"]
pub(in crate::side_table_lowering) mod roots_lowering;

pub(in crate::side_table_lowering) use callbacks_and_closed_reach::{
    core_marker_revision, storage_location_operand,
};
#[cfg(test)]
pub(in crate::side_table_lowering) use roots_lowering::boundary_method_operands;
pub(in crate::side_table_lowering) use roots_lowering::{
    SideTableLoweringContext, SideTableRootSelections, boundary_boolean_identity,
    extract_side_table_bodies_internal,
};
