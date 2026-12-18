// Stable wire-code enums for x86 segment reloads and segment registers used by
// descriptor-table operations.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum SegmentReload {
    Code,
    Data,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum SegmentRegister {
    Code,
    Data,
    Extra,
    Stack,
    Fs,
    Gs,
}

// @Volatile: numeric codes below are persisted in serialized Psi records and
// must stay in sync with the Psi wire codec.
impl SegmentReload {
    pub const fn code(self) -> u8 {
        match self {
            Self::Code => 0,
            Self::Data => 1,
        }
    }
    pub const fn from_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(Self::Code),
            1 => Some(Self::Data),
            _ => None,
        }
    }
}

impl SegmentRegister {
    pub const fn code(self) -> u8 {
        match self {
            Self::Code => 0,
            Self::Data => 1,
            Self::Extra => 2,
            Self::Stack => 3,
            Self::Fs => 4,
            Self::Gs => 5,
        }
    }
    pub const fn from_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(Self::Code),
            1 => Some(Self::Data),
            2 => Some(Self::Extra),
            3 => Some(Self::Stack),
            4 => Some(Self::Fs),
            5 => Some(Self::Gs),
            _ => None,
        }
    }
}
