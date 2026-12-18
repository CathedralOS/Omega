//! Input projections for byte concatenations, owners, and views.

// This module validates and resolves byte-sequence inputs for instruction
// selection: bounded owned byte concatenations (`byte_concatenation_input`),
// bounded byte owners passed as borrowed descriptors (`byte_owner_input`), and
// established byte or element view descriptors (`established_view_input`).
// Each query checks the legalized instruction against `NativeFunction` and
// `NativeGeometry` and fails closed with `None` if types, capacities, or
// borrow authorities disagree.

// Scope boundary: these queries only inspect and validate descriptor geometry
// and provenance; they do not emit copies, subslices, or descriptor stores.

pub(crate) mod byte_concatenation_input;
pub(crate) mod byte_owner_input;
#[path = "established_view_input/established_view_input.rs"]
pub(crate) mod established_view_input;
