// Symbolic materialization records for compiler-private callback addresses passed to foreign calls.

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallbackAddressDestination {
    Register(target_vocabulary::MachineRegister),
    OutgoingStack {
        byte_offset: u32, // Byte offset within the caller's outgoing argument area.
    },
    RecordField {
        root_register: target_vocabulary::MachineRegister,
        placements: calling_conventions::PrivateCallbackPlacements,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallbackAddressEncoding {
    X86_64Relative32 {
        relocation_offset: usize, // Function-relative byte offset of the 32-bit RIP-relative displacement field.
    },
    Aarch64PageAddress {
        page_relocation_offset: usize, // Function-relative byte offset of the `adrp` instruction.
        page_offset_relocation_offset: usize, // Function-relative byte offset of the paired `add` low-12-bit instruction.
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallbackAddressMaterialization {
    pub target: target_vocabulary::TargetNativeCallbackArgument,
    pub destination: CallbackAddressDestination,
    pub code_offset: usize, // Function-relative byte offset where this materialization sequence starts.
    pub byte_count: usize,  // Total byte length of the materialization sequence.
    pub encoding: CallbackAddressEncoding,
}
