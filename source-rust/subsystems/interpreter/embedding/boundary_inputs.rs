/*
    Host-supplied structural entry inputs and their pre-execution validation
    and binding into Terminal Psi runtime storage.

    We bind complete structural contents, scalar and boolean fields, fixed byte
    arrays, case memberships, and established access-view referents before
    committing invocation custody.
*/

pub(crate) mod access_views;
#[path = "boundary_inputs/byte_arrays/byte_arrays.rs"]
pub(crate) mod byte_arrays;
pub(crate) mod case_membership;
pub(crate) mod contents;
pub(crate) mod initialization;
pub(crate) mod scalar_fields;

use crate::boundary::structural_inputs::access_views::TerminalAccessViewEstablishment;
use crate::boundary::structural_inputs::byte_arrays::TerminalStructuralByteArrayValue;
use crate::boundary::structural_inputs::scalar_fields::TerminalStructuralScalarFieldValue;
use crate::boundary::values::{
    TerminalStructuralBooleanFieldValue, TerminalStructuralPrimitiveValue, TerminalStructuralValue,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalEstablishedErasedField {
    pub argument_index: u32,
    pub field_path: Vec<String>,
    pub carrier_type_identity: String,
}

/// Host-issued value for an empty packed record at a borrowed root or inline field.
/// The issued value is separate from its replaceable guest storage home.
/// The host must own that value; binding checks local shape and identity
/// separation, and does not establish the host's external ownership.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalProjectedHostAtom {
    pub argument_index: u32,
    pub path: Vec<terminal_psi::StructuralPathSegment>,
    pub value: TerminalStructuralValue,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct TerminalStructuralInputs<'input> {
    pub arguments: &'input [TerminalStructuralValue],
    pub projected_host_atoms: &'input [TerminalProjectedHostAtom],
    pub contents: &'input [contents::TerminalStructuralContents],
    pub zero_initialized_arguments: &'input [u32],
    pub zero_initialized_scalar_overrides: &'input [TerminalStructuralScalarFieldValue],
    pub established_erased_fields: &'input [TerminalEstablishedErasedField],
    pub scalar_fields: &'input [TerminalStructuralScalarFieldValue],
    pub boolean_fields: &'input [TerminalStructuralBooleanFieldValue],
    pub primitive_values: &'input [TerminalStructuralPrimitiveValue],
    pub byte_arrays: &'input [TerminalStructuralByteArrayValue],
    pub access_view_establishments: &'input [TerminalAccessViewEstablishment],
    pub private_entry_ram: &'input [psi_entry_memory::CheckedPrivateEntryRamRecipe],
}
