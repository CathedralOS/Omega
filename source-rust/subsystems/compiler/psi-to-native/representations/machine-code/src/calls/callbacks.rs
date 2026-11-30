#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallbackAddressDestination {
    Register(target_vocabulary::MachineRegister),
    OutgoingStack {
        byte_offset: u32,
    },
    RecordField {
        root_register: target_vocabulary::MachineRegister,
        placements: calling_conventions::PrivateCallbackPlacements,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallbackAddressEncoding {
    X86_64Relative32 {
        relocation_offset: usize,
    },
    Aarch64PageAddress {
        page_relocation_offset: usize,
        page_offset_relocation_offset: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallbackAddressMaterialization {
    pub target: target_vocabulary::TargetNativeCallbackArgument,
    pub destination: CallbackAddressDestination,
    pub code_offset: usize,
    pub byte_count: usize,
    pub encoding: CallbackAddressEncoding,
}
