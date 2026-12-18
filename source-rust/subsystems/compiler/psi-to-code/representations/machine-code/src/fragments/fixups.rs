// Function-relative internal-machine, normalized-foreign, and callback-address fixup records for unplaced fragments.

use super::*;

pub type FunctionFragmentInternalMachineFixupKind = SelectedFormInternalMachineFixupKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionFragmentInternalMachineFixupState {
    UnresolvedZeroFieldV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionFragmentInternalMachineFixup {
    pub kind: FunctionFragmentInternalMachineFixupKind,
    pub state: FunctionFragmentInternalMachineFixupState,
    pub callee: MachineId,
    pub opcode_function_offset: u64, // Function-relative byte offsets; shifted to section coordinates during placement.
    pub patch_function_offset: u64,
    pub reference_function_offset: u64, // Address from which relative displacement is measured (next instruction on x86-64, opcode on AArch64).
    pub patch_byte_width: u8,
    pub addend: i64,
}

pub type FunctionFragmentNormalizedForeignCallFixupKind =
    SelectedFormNormalizedForeignCallFixupKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionFragmentNormalizedForeignCallFixupState {
    UnresolvedFixedActivationFieldV1,
    UnresolvedImportFieldV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionFragmentCallbackMaterializationEncoding {
    X86_64Relative32 {
        patch_function_offset: u64,
    },
    Aarch64PageAddress {
        page_patch_function_offset: u64,
        page_offset_patch_function_offset: u64,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFragmentCallbackMaterialization {
    pub destination: crate::CallbackAddressDestination,
    pub code_function_offset: u64,
    pub code_byte_count: u64,
    pub encoding: FunctionFragmentCallbackMaterializationEncoding,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFragmentNormalizedForeignCallFixup {
    pub kind: FunctionFragmentNormalizedForeignCallFixupKind,
    pub state: FunctionFragmentNormalizedForeignCallFixupState,
    pub boundary: BoundaryMachineId,
    pub ordinal: u32,
    pub opcode_function_offset: u64,
    pub patch_function_offset: u64,
    pub reference_function_offset: u64,
    pub patch_byte_width: u8,
    pub addend: i64,
    pub callbacks: Vec<FunctionFragmentCallbackMaterialization>,
}
