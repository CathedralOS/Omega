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
    AddUnsignedWordSaturating => (1, 0xdd),
    SubUnsignedWordSaturating => (1, 0xd9),
    MinUnsignedWord => (2, 0x3a),
    MaxUnsignedWord => (2, 0x3e),
    AddQword => (1, 0xd4),
    SubQword => (1, 0xfb),
    AddSignedByteSaturating => (1, 0xec),
    SubSignedByteSaturating => (1, 0xe8),
    MinSignedByte => (2, 0x38),
    MaxSignedByte => (2, 0x3c),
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

register_opcodes!(ZmmCompare {
    EqualByte => (1, 0x74),
    GreaterSignedByte => (1, 0x64),
    EqualWord => (1, 0x75),
    GreaterSignedWord => (1, 0x65),
    EqualDword => (1, 0x76),
    GreaterSignedDword => (1, 0x66),
    EqualQword => (2, 0x29),
    GreaterSignedQword => (2, 0x37),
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
    Qword,
}

impl ZmmLane {
    const fn prefix(self) -> u8 {
        match self {
            Self::Byte => 3,
            Self::Word => 0x83,
            Self::Dword => 2,
            Self::Qword => 0x82,
        }
    }
}

// EVEX.VL forms with the same operand semantics as their VEX forms.
// Compare-to-mask, permute and multi-instruction sequences must not enter
// through this table. Keep the shorter original encoding for low operands.
macro_rules! vl_binary {
    ($destination:ident, $left:ident, $right:ident,
     $encode:ident, $decode:ident, { $($variant:ident => ($map:literal, $prefix:literal, $opcode:literal)),+ $(,)? }) => {
        impl Instruction {
            #[allow(clippy::wildcard_enum_match_arm)]
            const fn $encode(self) -> Option<(u8, u8, u8, u8, u8, u8)> {
                match self {
                    $(Self::$variant { $destination, $left, $right }
                        if ($destination | $left | $right) >= 16 =>
                            Some(($destination, $left, $right, $map, $prefix, $opcode)),)+
                    _ => None,
                }
            }

            fn $decode(map: u8, prefix: u8, opcode: u8, destination: u8, left: u8, right: u8) -> Option<Self> {
                match (map, prefix, opcode) {
                    $(($map, $prefix, $opcode) => Some(Self::$variant {
                        $destination: destination, $left: left, $right: right,
                    }),)+
                    _ => None,
                }
            }
        }
    };
}

vl_binary!(destination_xmm, left_xmm, right_xmm, encode_xmm, decode_xmm, {
    Vpaddb => (1, 0x01, 0xfc),
    Vpsubb => (1, 0x01, 0xf8),
    Vpaddw => (1, 0x01, 0xfd),
    Vpsubw => (1, 0x01, 0xf9),
    Vpaddd => (1, 0x01, 0xfe),
    Vpsubd => (1, 0x01, 0xfa),
    Vpaddusb => (1, 0x01, 0xdc),
    Vpsubusb => (1, 0x01, 0xd8),
    Vpaddsb => (1, 0x01, 0xec),
    Vpsubsb => (1, 0x01, 0xe8),
    Vpaddsw => (1, 0x01, 0xed),
    Vpsubsw => (1, 0x01, 0xe9),
    Vpaddusw => (1, 0x01, 0xdd),
    Vpsubusw => (1, 0x01, 0xd9),
    Vpminub => (1, 0x01, 0xda),
    Vpmaxub => (1, 0x01, 0xde),
    Vpavgb => (1, 0x01, 0xe0),
    Vpavgw => (1, 0x01, 0xe3),
    Vpminsw => (1, 0x01, 0xea),
    Vpmaxsw => (1, 0x01, 0xee),
    Vpminsd => (2, 0x01, 0x39),
    Vpmaxsd => (2, 0x01, 0x3d),
    Vpminud => (2, 0x01, 0x3b),
    Vpmaxud => (2, 0x01, 0x3f),
    Vpminuw => (2, 0x01, 0x3a),
    Vpmaxuw => (2, 0x01, 0x3e),
    Vpminsb => (2, 0x01, 0x38),
    Vpmaxsb => (2, 0x01, 0x3c),
    Vpmullw => (1, 0x01, 0xd5),
    Vpmulhw => (1, 0x01, 0xe5),
    Vpmulhuw => (1, 0x01, 0xe4),
    Vpmulld => (2, 0x01, 0x40),
    Vpmulhrsw => (2, 0x01, 0x0b),
    Vpmaddwd => (1, 0x01, 0xf5),
    Vpmaddubsw => (2, 0x01, 0x04),
    Vpackuswb => (1, 0x01, 0x67),
    Vpackssdw => (1, 0x01, 0x6b),
    Vpand => (1, 0x01, 0xdb),
    Vpandn => (1, 0x01, 0xdf),
    Vpor => (1, 0x01, 0xeb),
    Vpxor => (1, 0x01, 0xef),
    Vpshufb => (2, 0x01, 0x00),
    Vpunpcklbw => (1, 0x01, 0x60),
    Vpunpckhbw => (1, 0x01, 0x68),
    Vpunpcklwd => (1, 0x01, 0x61),
    Vpunpckhwd => (1, 0x01, 0x69),
    Vpunpckldq => (1, 0x01, 0x62),
    Vpunpckhdq => (1, 0x01, 0x6a),
    Vpunpcklqdq => (1, 0x81, 0x6c),
    Vpunpckhqdq => (1, 0x81, 0x6d),
    Vpaddq => (1, 0x81, 0xd4),
    Vpsubq => (1, 0x81, 0xfb),
    Vaddps => (1, 0x00, 0x58),
    Vmulps => (1, 0x00, 0x59),
    Vsubps => (1, 0x00, 0x5c),
    Vdivps => (1, 0x00, 0x5e),
    Vaddpd => (1, 0x81, 0x58),
    Vmulpd => (1, 0x81, 0x59),
    Vsubpd => (1, 0x81, 0x5c),
    Vdivpd => (1, 0x81, 0x5e),
});

vl_binary!(destination_ymm, left_ymm, right_ymm, encode_ymm, decode_ymm, {
    VpaddbYmm => (1, 0x01, 0xfc),
    VpsubbYmm => (1, 0x01, 0xf8),
    VpaddwYmm => (1, 0x01, 0xfd),
    VpsubwYmm => (1, 0x01, 0xf9),
    VpadddYmm => (1, 0x01, 0xfe),
    VpsubdYmm => (1, 0x01, 0xfa),
    VpaddusbYmm => (1, 0x01, 0xdc),
    VpsubusbYmm => (1, 0x01, 0xd8),
    VpaddswYmm => (1, 0x01, 0xed),
    VpsubswYmm => (1, 0x01, 0xe9),
    VpminubYmm => (1, 0x01, 0xda),
    VpmaxubYmm => (1, 0x01, 0xde),
    VpminswYmm => (1, 0x01, 0xea),
    VpmaxswYmm => (1, 0x01, 0xee),
    VpminsdYmm => (2, 0x01, 0x39),
    VpmaxsdYmm => (2, 0x01, 0x3d),
    VpminudYmm => (2, 0x01, 0x3b),
    VpmaxudYmm => (2, 0x01, 0x3f),
    VpminuwYmm => (2, 0x01, 0x3a),
    VpmaxuwYmm => (2, 0x01, 0x3e),
    VpmullwYmm => (1, 0x01, 0xd5),
    VpmulhwYmm => (1, 0x01, 0xe5),
    VpmulldYmm => (2, 0x01, 0x40),
    VpmulhrswYmm => (2, 0x01, 0x0b),
    VpmaddwdYmm => (1, 0x01, 0xf5),
    VpmaddubswYmm => (2, 0x01, 0x04),
    VpackuswbYmm => (1, 0x01, 0x67),
    VpackssdwYmm => (1, 0x01, 0x6b),
    VpandYmm => (1, 0x01, 0xdb),
    VpandnYmm => (1, 0x01, 0xdf),
    VporYmm => (1, 0x01, 0xeb),
    VpxorYmm => (1, 0x01, 0xef),
    VpshufbYmm => (2, 0x01, 0x00),
    VpsadbwYmm => (1, 0x01, 0xf6),
    VpunpcklbwYmm => (1, 0x01, 0x60),
    VpunpckhbwYmm => (1, 0x01, 0x68),
    VpunpcklwdYmm => (1, 0x01, 0x61),
    VpunpckhwdYmm => (1, 0x01, 0x69),
    VpunpckldqYmm => (1, 0x01, 0x62),
    VpunpckhdqYmm => (1, 0x01, 0x6a),
    VpunpcklqdqYmm => (1, 0x81, 0x6c),
    VpunpckhqdqYmm => (1, 0x81, 0x6d),
    VaddpsYmm => (1, 0x00, 0x58),
    VmulpsYmm => (1, 0x00, 0x59),
    VsubpsYmm => (1, 0x00, 0x5c),
});

impl Instruction {
    pub(super) const fn encode_evex(self) -> Option<([u8; 15], u8)> {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        let mut immediate = None;
        let mut control = 0x48;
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
                    ZmmLane::Dword | ZmmLane::Qword => 0x7c,
                };
                let prefix = if matches!(lane, ZmmLane::Qword) {
                    0x81
                } else {
                    1
                };
                (destination_zmm, 0, source_gpr, 2, prefix, opcode, false)
            }
            Self::BinaryZmm {
                operation,
                destination_zmm,
                left_zmm,
                right_zmm,
            } => {
                let (map, opcode) = operation.encoding();
                // EVEX.W selects VPANDNQ over VPANDND.
                let prefix = if matches!(
                    operation,
                    ZmmBinary::AndNot | ZmmBinary::AddQword | ZmmBinary::SubQword
                ) {
                    0x81
                } else {
                    1
                };
                (
                    destination_zmm,
                    left_zmm,
                    right_zmm,
                    map,
                    prefix,
                    opcode,
                    false,
                )
            }
            Self::CompareZmmToMask {
                operation,
                destination_k,
                left_zmm,
                right_zmm,
            } => {
                if destination_k >= 8 {
                    return None;
                }
                let (map, opcode) = operation.encoding();
                let prefix = if matches!(
                    operation,
                    ZmmCompare::EqualQword | ZmmCompare::GreaterSignedQword
                ) {
                    0x81
                } else {
                    0x01
                };
                (
                    destination_k,
                    left_zmm,
                    right_zmm,
                    map,
                    prefix,
                    opcode,
                    false,
                )
            }
            Self::MaskToZmm {
                lane,
                destination_zmm,
                source_k,
            } => {
                if source_k >= 8 {
                    return None;
                }
                let (prefix, opcode) = match lane {
                    ZmmLane::Byte => (0x02, 0x28),
                    ZmmLane::Word => (0x82, 0x28),
                    ZmmLane::Dword => (0x02, 0x38),
                    ZmmLane::Qword => (0x82, 0x38),
                };
                (destination_zmm, 0, source_k, 2, prefix, opcode, false)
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
            Self::Vpternlogd {
                length_code,
                destination,
                left,
                right,
                imm8,
            } => {
                if length_code > 2 {
                    return None;
                }
                control = 8 | (length_code << 5);
                immediate = Some(imm8);
                (destination, left, right, 3, 1, 0x25, false)
            }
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
            Self::VmovdquLoad {
                destination_xmm,
                base,
                ..
            } if destination_xmm >= 16 => {
                control = 0x08;
                (destination_xmm, 0, base, 1, 2, 0x6f, true)
            }
            Self::VmovdquStore {
                source_xmm, base, ..
            } if source_xmm >= 16 => {
                control = 0x08;
                (source_xmm, 0, base, 1, 2, 0x7f, true)
            }
            Self::VmovupsYmmLoad {
                destination_ymm,
                base,
                ..
            } if destination_ymm >= 16 => {
                control = 0x28;
                (destination_ymm, 0, base, 1, 2, 0x6f, true)
            }
            Self::VmovupsYmmStore {
                source_ymm, base, ..
            } if source_ymm >= 16 => {
                control = 0x28;
                (source_ymm, 0, base, 1, 2, 0x7f, true)
            }
            Self::CopyPacked {
                destination_xmm,
                source_xmm,
            } if (destination_xmm | source_xmm) >= 16 => {
                control = 0x08;
                (destination_xmm, 0, source_xmm, 1, 2, 0x6f, false)
            }
            Self::VmovapsYmmReg {
                destination_ymm,
                source_ymm,
            } if (destination_ymm | source_ymm) >= 16 => {
                control = 0x28;
                (destination_ymm, 0, source_ymm, 1, 0, 0x28, false)
            }
            _ => {
                let fields = if let Some(fields) = self.encode_xmm() {
                    control = 0x08;
                    fields
                } else if let Some(fields) = self.encode_ymm() {
                    control = 0x28;
                    fields
                } else {
                    return None;
                };
                (
                    fields.0, fields.1, fields.2, fields.3, fields.4, fields.5, false,
                )
            }
        };
        if register >= 32 || first_source >= 32 || operand >= if memory { 16 } else { 32 } {
            return None;
        }
        let mut bytes = [0; 15];
        bytes[0] = 0x62;
        // Inverted R and R' extend ModRM.reg. B extends r/m or the
        // address base. X is r/m bit 4 only in register mode (no index
        // in these memory forms). V' extends vvvv independently of LL.
        bytes[1] = (0xf0 | map)
            ^ ((register & 8) << 4)
            ^ ((operand & 8) << 2)
            ^ (register & 16)
            ^ ((operand & 16) << 2);
        bytes[2] = (0x7c | prefix) ^ ((first_source & 15) << 3);
        if matches!(self, Self::EvexVpdpbusdYmm { .. }) {
            control = 0x28;
        }
        bytes[3] = control ^ ((first_source & 16) >> 1);
        bytes[4] = opcode;
        bytes[5] = ((register & 7) << 3) | (operand & 7);
        let mut length = 6;
        if !memory {
            bytes[5] |= 0xc0;
        } else {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let displacement = match self {
                Self::VmovdquLoad { disp, .. }
                | Self::VmovdquStore { disp, .. }
                | Self::VmovupsYmmLoad { disp, .. }
                | Self::VmovupsYmmStore { disp, .. } => disp,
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
            // Full-vector tuples compress only exact signed multiples of the vector size.
            let scale = 16 << (control >> 5);
            let quotient = displacement / scale;
            if displacement != 0 && displacement % scale == 0 && quotient >= -128 && quotient <= 127
            {
                bytes[5] |= 0x40;
                bytes[length as usize] = quotient as u8;
                length += 1;
            } else if displacement != 0 {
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
            vector_control @ (0x00 | 0x08 | 0x20 | 0x28 | 0x40 | 0x48),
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
        let start = if operand & 7 == 4 { 7 } else { 6 };
        let displacement = match operands >> 6 {
            1 => i32::from(*bytes.get(start)? as i8) * (16 << (vector_control >> 5)),
            2 => i32::from_le_bytes(bytes.get(start..start + 4)?.try_into().ok()?),
            _ => 0,
        };
        let map = extensions & 7;
        let instruction = if map == 3 && opcode == 0x25 && operands >> 6 == 3 {
            Self::Vpternlogd {
                length_code: vector_control >> 5,
                destination: register,
                left: first_source,
                right: operand,
                imm8: *bytes.get(6)?,
            }
        } else if vector_control < 0x40 {
            let ymm = vector_control & 0x20 != 0;
            let prefix = source & 0x83;
            match (ymm, opcode, operands >> 6) {
                (false, 0x6f, 3) => Self::CopyPacked {
                    destination_xmm: register,
                    source_xmm: operand,
                },
                (true, 0x28, 3) => Self::VmovapsYmmReg {
                    destination_ymm: register,
                    source_ymm: operand,
                },
                (true, 0x50, 3) => Self::EvexVpdpbusdYmm {
                    accumulator_ymm: register,
                    unsigned_bytes_ymm: first_source,
                    signed_bytes_ymm: operand,
                },
                (true, _, 3) => {
                    Self::decode_ymm(map, prefix, opcode, register, first_source, operand)?
                }
                (false, _, 3) => {
                    Self::decode_xmm(map, prefix, opcode, register, first_source, operand)?
                }
                (false, 0x6f, _) => Self::VmovdquLoad {
                    destination_xmm: register,
                    base: operand,
                    disp: displacement,
                },
                (false, 0x7f, _) => Self::VmovdquStore {
                    source_xmm: register,
                    base: operand,
                    disp: displacement,
                },
                (true, 0x6f, _) => Self::VmovupsYmmLoad {
                    destination_ymm: register,
                    base: operand,
                    disp: displacement,
                },
                (true, 0x7f, _) => Self::VmovupsYmmStore {
                    source_ymm: register,
                    base: operand,
                    disp: displacement,
                },
                _ => return None,
            }
        } else if map == 2
            && (source & 3) == 2
            && (opcode == 0x28 || opcode == 0x38)
            && operands >> 6 == 3
        {
            let lane = match (opcode, source & 0x80 != 0) {
                (0x28, false) => ZmmLane::Byte,
                (0x28, true) => ZmmLane::Word,
                (0x38, false) => ZmmLane::Dword,
                (0x38, true) => ZmmLane::Qword,
                _ => return None,
            };
            Self::MaskToZmm {
                lane,
                destination_zmm: register,
                source_k: operand,
            }
        } else if let Some(operation) = ZmmCompare::decode(map, opcode) {
            Self::CompareZmmToMask {
                operation,
                destination_k: register,
                left_zmm: first_source,
                right_zmm: operand,
            }
        } else if let Some(operation) = ZmmBinary::decode(map, opcode) {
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
                        0x7c if source & 0x80 != 0 => ZmmLane::Qword,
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
                        0x82 => ZmmLane::Qword,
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
