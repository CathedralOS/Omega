// Support encoder/decoder in `packed_integer` for unmasked EVEX AVX-512 ZMM
// and AVX-512 VL/VNNI YMM instruction forms.

use super::Instruction;

// EVEX.512.66.W0 register operations. Each pair identifies the opcode map
// (0F or 0F38) and opcode. All pack operations are local to 128-bit lanes.
macro_rules! register_opcodes {
    ($name:ident { $($variant:ident => ($map:literal, $opcode:literal)),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub enum $name { $($variant),+ }

        impl $name {
            const fn encoding(self) -> (u8, u8) {
                match self { $(Self::$variant => ($map, $opcode)),+ }
            }

            const fn decode(first: u8, second: u8) -> Option<Self> {
                match (first, second) {
                    $(($map, $opcode) => Some(Self::$variant),)+
                    _ => None,
                }
            }

            #[cfg(test)]
            pub(super) const ALL: &[Self] = &[$(Self::$variant),+];
        }
    };
}

register_opcodes!(ZmmBinary {
    AddByte => (1, 0xfc),
    SubByte => (1, 0xf8),
    AddWord => (1, 0xfd),
    SubWord => (1, 0xf9),
    AddDword => (1, 0xfe),
    SubDword => (1, 0xfa),
    AddUnsignedByteSaturating => (1, 0xdc),
    SubUnsignedByteSaturating => (1, 0xd8),
    AddSignedWordSaturating => (1, 0xed),
    SubSignedWordSaturating => (1, 0xe9),
    MinUnsignedByte => (1, 0xda),
    MaxUnsignedByte => (1, 0xde),
    AverageUnsignedByte => (1, 0xe0),
    MinSignedWord => (1, 0xea),
    MaxSignedWord => (1, 0xee),
    MinSignedDword => (2, 0x39),
    MaxSignedDword => (2, 0x3d),
    MulLowWord => (1, 0xd5),
    MulLowDword => (2, 0x40),
    MulHighRoundScaleWord => (2, 0x0b),
    MulAddWords => (1, 0xf5),
    MulAddBytesSaturating => (2, 0x04),
    PackUnsignedBytes => (1, 0x67),
    PackSignedWords => (1, 0x6b),
    And => (1, 0xdb),
    AndNot => (1, 0xdf),
    Or => (1, 0xeb),
    Xor => (1, 0xef),
});

register_opcodes!(ZmmUnary {
    AbsByte => (2, 0x1c),
    AbsWord => (2, 0x1d),
    AbsDword => (2, 0x1e),
    BroadcastByte => (2, 0x78),
    BroadcastWord => (2, 0x79),
    BroadcastDword => (2, 0x58),
    WidenUnsignedBytes => (2, 0x30),
});

// Immediate shifts put the opcode extension in ModRM.reg and destination
// in EVEX.vvvv/V'. The tuple is (opcode, extension).
register_opcodes!(ZmmShift {
    LeftWord => (0x71, 6),
    RightWord => (0x71, 2),
    RightArithmeticWord => (0x71, 4),
    LeftDword => (0x72, 6),
    RightDword => (0x72, 2),
    RightArithmeticDword => (0x72, 4),
});

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ZmmLane {
    Byte,
    Word,
    Dword,
}

impl ZmmLane {
    const fn prefix(self) -> u8 {
        match self {
            Self::Byte => 3,
            Self::Word => 0x83,
            Self::Dword => 2,
        }
    }
}

impl Instruction {
    pub(super) const fn encode_evex(self) -> Option<([u8; 15], u8)> {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        let mut immediate = None;
        #[allow(clippy::wildcard_enum_match_arm)]
        let (register, first_source, operand, map, prefix, opcode, memory) = match self {
            Self::BroadcastGprZmm {
                lane,
                destination_zmm,
                source_gpr,
            } => {
                if source_gpr >= 16 {
                    return None;
                }
                let opcode = match lane {
                    ZmmLane::Byte => 0x7a,
                    ZmmLane::Word => 0x7b,
                    ZmmLane::Dword => 0x7c,
                };
                (destination_zmm, 0, source_gpr, 2, 1, opcode, false)
            }
            Self::BinaryZmm {
                operation,
                destination_zmm,
                left_zmm,
                right_zmm,
            } => {
                let (map, opcode) = operation.encoding();
                (destination_zmm, left_zmm, right_zmm, map, 1, opcode, false)
            }
            Self::UnaryZmm {
                operation,
                destination_zmm,
                source,
            } => {
                let (map, opcode) = operation.encoding();
                (destination_zmm, 0, source, map, 1, opcode, false)
            }
            Self::ShiftZmm {
                operation,
                destination_zmm,
                source_zmm,
                count,
            } => {
                let (opcode, extension) = operation.encoding();
                immediate = Some(count);
                (extension, destination_zmm, source_zmm, 1, 1, opcode, false)
            }
            Self::InsertI64x4 {
                destination_zmm,
                low_zmm,
                high_ymm,
            } => {
                immediate = Some(1);
                (destination_zmm, low_zmm, high_ymm, 3, 0x81, 0x3a, false)
            }
            Self::ExtractI64x4 {
                destination_ymm,
                source_zmm,
                high,
            } => {
                immediate = Some(high as u8);
                (source_zmm, 0, destination_ymm, 3, 0x81, 0x3b, false)
            }
            Self::LoadIntegerZmm {
                lane,
                destination_zmm,
                base,
                ..
            } => (destination_zmm, 0, base, 1, lane.prefix(), 0x6f, true),
            Self::StoreIntegerZmm {
                lane,
                source_zmm,
                base,
                ..
            } => (source_zmm, 0, base, 1, lane.prefix(), 0x7f, true),
            Self::Vfmadd231psZmm {
                accumulator_zmm,
                left_zmm,
                right_zmm,
            } => (accumulator_zmm, left_zmm, right_zmm, 2, 1, 0xb8, false),
            Self::EvexVpdpbusdYmm {
                accumulator_ymm,
                unsigned_bytes_ymm,
                signed_bytes_ymm,
            } => (
                accumulator_ymm,
                unsigned_bytes_ymm,
                signed_bytes_ymm,
                2,
                1,
                0x50,
                false,
            ),
            Self::VpdpbusdZmm {
                accumulator_zmm,
                unsigned_bytes_zmm,
                signed_bytes_zmm,
            } => (
                accumulator_zmm,
                unsigned_bytes_zmm,
                signed_bytes_zmm,
                2,
                1,
                0x50,
                false,
            ),
            Self::VaddpsZmm {
                destination_zmm,
                left_zmm,
                right_zmm,
            } => (destination_zmm, left_zmm, right_zmm, 1, 0, 0x58, false),
            Self::VmulpsZmm {
                destination_zmm,
                left_zmm,
                right_zmm,
            } => (destination_zmm, left_zmm, right_zmm, 1, 0, 0x59, false),
            Self::VmovupsZmm {
                destination_zmm,
                source_zmm,
            } => (destination_zmm, 0, source_zmm, 1, 0, 0x10, false),
            Self::VmovupsLoadZmm {
                destination_zmm,
                base,
                ..
            } => (destination_zmm, 0, base, 1, 0, 0x10, true),
            Self::VmovupsStoreZmm {
                source_zmm, base, ..
            } => (source_zmm, 0, base, 1, 0, 0x11, true),
            _ => return None,
        };
        let vector_limit = if matches!(self, Self::EvexVpdpbusdYmm { .. }) {
            16
        } else {
            32
        };
        if register >= vector_limit
            || first_source >= vector_limit
            || operand >= if memory { 16 } else { vector_limit }
        {
            return None;
        }
        let mut bytes = [0; 15];
        bytes[0] = 0x62;
        bytes[1] = (0xf0 | map)
            ^ ((register & 8) << 4)
            ^ ((operand & 8) << 2)
            ^ (register & 16)
            ^ ((operand & 16) << 2);
        bytes[2] = (0x7c | prefix) ^ ((first_source & 15) << 3);
        bytes[3] = if matches!(self, Self::EvexVpdpbusdYmm { .. }) {
            0x28
        } else {
            0x48 ^ ((first_source & 16) >> 1)
        };
        bytes[4] = opcode;
        bytes[5] = ((register & 7) << 3) | (operand & 7);
        let mut length = 6;
        if !memory {
            bytes[5] |= 0xc0;
        } else {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let displacement = match self {
                Self::VmovupsLoadZmm { displacement, .. }
                | Self::VmovupsStoreZmm { displacement, .. }
                | Self::LoadIntegerZmm { displacement, .. }
                | Self::StoreIntegerZmm { displacement, .. } => displacement,
                _ => return None,
            };
            if operand & 7 == 4 {
                bytes[6] = 0x24;
                length = 7;
            }
            if displacement != 0 {
                bytes[5] |= 0x80;
                let encoded = displacement.to_le_bytes();
                let mut index = 0;
                while index < 4 {
                    bytes[length as usize + index] = encoded[index];
                    index += 1;
                }
                length += 4;
            } else if operand & 7 == 5 {
                bytes[5] |= 0x40;
                length = 7;
            }
        }
        if let Some(value) = immediate {
            bytes[length as usize] = value;
            length += 1;
        }
        Some((bytes, length))
    }

    pub(super) fn decode_evex(bytes: &[u8]) -> Option<(Self, &[u8])> {
        let [
            0x62,
            extensions,
            source,
            vector_control @ (0x28 | 0x40 | 0x48),
            opcode,
            operands,
            ..,
        ] = *bytes
        else {
            return None;
        };
        let register = (!extensions & 16) | ((!extensions >> 4) & 8) | ((operands >> 3) & 7);
        let first_source = ((!source >> 3) & 15) | ((!vector_control & 8) << 1);
        let operand = ((!extensions >> 2) & 16) | ((!extensions >> 2) & 8) | (operands & 7);
        let displacement = if operands >> 6 == 2 {
            let start = if operand & 7 == 4 { 7 } else { 6 };
            i32::from_le_bytes(bytes.get(start..start + 4)?.try_into().ok()?)
        } else {
            0
        };
        let map = extensions & 7;
        let instruction = if let Some(operation) = ZmmBinary::decode(map, opcode) {
            Self::BinaryZmm {
                operation,
                destination_zmm: register,
                left_zmm: first_source,
                right_zmm: operand,
            }
        } else if let Some(operation) = ZmmUnary::decode(map, opcode) {
            Self::UnaryZmm {
                operation,
                destination_zmm: register,
                source: operand,
            }
        } else if let Some(operation) = ZmmShift::decode(opcode, register) {
            Self::ShiftZmm {
                operation,
                destination_zmm: first_source,
                source_zmm: operand,
                count: *bytes.get(6)?,
            }
        } else {
            match opcode {
                0x7a..=0x7c => Self::BroadcastGprZmm {
                    lane: match opcode {
                        0x7a => ZmmLane::Byte,
                        0x7b => ZmmLane::Word,
                        0x7c => ZmmLane::Dword,
                        _ => return None,
                    },
                    destination_zmm: register,
                    source_gpr: operand,
                },
                0x3a => Self::InsertI64x4 {
                    destination_zmm: register,
                    low_zmm: first_source,
                    high_ymm: operand,
                },
                0x3b => Self::ExtractI64x4 {
                    destination_ymm: operand,
                    source_zmm: register,
                    high: *bytes.get(6)? == 1,
                },
                0x6f | 0x7f => {
                    let lane = match source & 0x83 {
                        3 => ZmmLane::Byte,
                        0x83 => ZmmLane::Word,
                        2 => ZmmLane::Dword,
                        _ => return None,
                    };
                    if opcode == 0x6f {
                        Self::LoadIntegerZmm {
                            lane,
                            destination_zmm: register,
                            base: operand,
                            displacement,
                        }
                    } else {
                        Self::StoreIntegerZmm {
                            lane,
                            source_zmm: register,
                            base: operand,
                            displacement,
                        }
                    }
                }
                0xb8 => Self::Vfmadd231psZmm {
                    accumulator_zmm: register,
                    left_zmm: first_source,
                    right_zmm: operand,
                },
                0x50 if vector_control == 0x28 => Self::EvexVpdpbusdYmm {
                    accumulator_ymm: register,
                    unsigned_bytes_ymm: first_source,
                    signed_bytes_ymm: operand,
                },
                0x50 => Self::VpdpbusdZmm {
                    accumulator_zmm: register,
                    unsigned_bytes_zmm: first_source,
                    signed_bytes_zmm: operand,
                },
                0x58 => Self::VaddpsZmm {
                    destination_zmm: register,
                    left_zmm: first_source,
                    right_zmm: operand,
                },
                0x59 => Self::VmulpsZmm {
                    destination_zmm: register,
                    left_zmm: first_source,
                    right_zmm: operand,
                },
                0x10 if operands >> 6 == 3 => Self::VmovupsZmm {
                    destination_zmm: register,
                    source_zmm: operand,
                },
                0x10 => Self::VmovupsLoadZmm {
                    destination_zmm: register,
                    base: operand,
                    displacement,
                },
                0x11 => Self::VmovupsStoreZmm {
                    source_zmm: register,
                    base: operand,
                    displacement,
                },
                _ => return None,
            }
        };
        // Re-encode and match the exact prefix so any non-canonical EVEX bit,
        // masking/broadcast bit, or overlong displacement is rejected in one place.
        let (canonical, length) = instruction.encode_evex()?;
        Some((
            instruction,
            bytes.strip_prefix(&canonical[..usize::from(length)])?,
        ))
    }
}
