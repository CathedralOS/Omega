// Non-power-of-two sub-word transfer widths (3, 5, 6, 7 bytes) used by `LoadPacked` and `StorePacked`.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedByteWidth {
    Three,
    Five,
    Six,
    Seven,
}

impl PackedByteWidth {
    pub const fn byte_size(self) -> u8 {
        match self {
            Self::Three => 3,
            Self::Five => 5,
            Self::Six => 6,
            Self::Seven => 7,
        }
    }

    pub const fn from_byte_size(bytes: u8) -> Option<Self> {
        match bytes {
            3 => Some(Self::Three),
            5 => Some(Self::Five),
            6 => Some(Self::Six),
            7 => Some(Self::Seven),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
