// Support encoder/decoder in `packed_integer` for unmasked EVEX AVX-512 ZMM
// and AVX-512 VL/VNNI YMM instruction forms.

use super::Instruction;

impl Instruction {
    pub(super) const fn encode_evex(self) -> Option<([u8; 15], u8)> {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        let (register, first_source, operand, map, prefix, opcode, memory) = match self {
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
                | Self::VmovupsStoreZmm { displacement, .. } => displacement,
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
        let instruction = match opcode {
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
