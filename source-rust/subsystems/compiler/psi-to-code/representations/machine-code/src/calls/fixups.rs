// Row-relative unresolved call and callback fixups emitted during layout-independent selected-form encoding.

use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedFormInternalMachineFixupKind {
    X86Relative32FromNextInstructionToInternalMachineV1,
    X86JumpRelative32FromNextInstructionToInternalMachineV1,
    Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1,
    Aarch64BranchImmediate26FromInstructionToInternalMachineV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedFormInternalMachineFixupState {
    UnresolvedZeroFieldV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SelectedFormInternalMachineFixup {
    pub kind: SelectedFormInternalMachineFixupKind,
    pub state: SelectedFormInternalMachineFixupState,
    pub callee: MachineId,
    pub opcode_row_offset: u16, // Byte offset of the call/jump opcode from the start of its encoding row.
    pub patch_row_offset: u16, // Byte offset of the displacement field to patch, relative to the row start.
    pub reference_row_offset: u16, // Byte offset of the PC reference point (next instruction on x86, instruction itself on AArch64).
    pub patch_byte_width: u8,
    pub addend: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedFormNormalizedForeignCallFixupKind {
    X86Relative32FromNextInstructionToNormalizedForeignImportV1,
    Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedFormNormalizedForeignCallFixupState {
    UnresolvedFixedActivationFieldV1,
    UnresolvedImportFieldV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedFormCallbackMaterializationEncoding {
    X86_64Relative32 {
        patch_row_offset: u16, // Row-relative byte offset of the 32-bit displacement field.
    },
    Aarch64PageAddress {
        page_patch_row_offset: u16, // Row-relative byte offset of the `adrp` instruction.
        page_offset_patch_row_offset: u16, // Row-relative byte offset of the paired `add` instruction.
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedFormCallbackMaterialization {
    pub destination: crate::CallbackAddressDestination,
    pub code_row_offset: u16, // Byte offset of the callback materialization sequence within the call row.
    pub code_byte_count: u16,
    pub encoding: SelectedFormCallbackMaterializationEncoding,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedFormNormalizedForeignCallFixup {
    pub kind: SelectedFormNormalizedForeignCallFixupKind,
    pub state: SelectedFormNormalizedForeignCallFixupState,
    pub boundary: BoundaryMachineId,
    pub ordinal: u32,
    pub opcode_row_offset: u16, // Row-relative byte offset of the call opcode.
    pub patch_row_offset: u16,  // Row-relative byte offset of the displacement field to patch.
    pub reference_row_offset: u16, // Row-relative byte offset of the PC reference point.
    pub patch_byte_width: u8,
    pub addend: i64,
    pub callbacks: Vec<SelectedFormCallbackMaterialization>,
}
