// Support encoder/decoder in `packed_integer` for legacy SSE2/SSSE3/SSE4.1
// forms plus top-level dispatch to EVEX, VEX, and crypto encoders/decoders.

use super::Instruction;

impl Instruction {
    /// Append one instruction. Invalid register numbers or immediates leave the output intact.
    pub fn encode(self, output: &mut Vec<u8>) -> Option<()> {
        let (instruction_bytes, encoded_byte_count) = self.encode_fixed()?;
        output.extend_from_slice(&instruction_bytes[..usize::from(encoded_byte_count)]);
        Some(())
    }

    /// Encode one instruction into a fixed 15-byte stack buffer (x86-64 max length) and byte count.
    pub const fn encode_fixed(self) -> Option<([u8; 15], u8)> {
        if let Some(encoded) = self.encode_evex() {
            return Some(encoded);
        }
        if let Self::Crypto(instruction) = self {
            return instruction.encode_fixed();
        }
        if matches!(self, Self::Vzeroupper) {
            let mut instruction_bytes = [0_u8; 15];
            instruction_bytes[0] = 0xc5;
            instruction_bytes[1] = 0xf8;
            instruction_bytes[2] = 0x77;
            return Some((instruction_bytes, 3));
        }
        if let Self::MovabsGprImm64 {
            destination_gpr,
            immediate,
        } = self
        {
            if destination_gpr >= 16 {
                return None;
            }
            let [b0, b1, b2, b3, b4, b5, b6, b7] = immediate.to_le_bytes();
            let instruction_bytes = [
                0x48 | (destination_gpr >> 3),
                0xb8 | (destination_gpr & 7),
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
                0,
                0,
                0,
                0,
                0,
            ];
            return Some((instruction_bytes, 10));
        }
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        match self {
            Self::VpgatherddYmm {
                destination_ymm,
                base_gpr,
                indices_ymm,
                mask_ymm,
            } => {
                return Self::encode_gather(0x90, destination_ymm, base_gpr, indices_ymm, mask_ymm);
            }
            Self::VgatherdpsYmm {
                destination_ymm,
                base_gpr,
                indices_ymm,
                mask_ymm,
            } => {
                return Self::encode_gather(0x92, destination_ymm, base_gpr, indices_ymm, mask_ymm);
            }
            _ => {}
        }
        if let Some(vex) = self.vex_spec() {
            return Self::encode_vex_fixed(vex);
        }
        if let Self::StoreDwordFromGpr { base, source_gpr } = self {
            if base >= 16 || source_gpr >= 16 {
                return None;
            }
            let mut instruction_bytes = [0_u8; 15];
            let mut encoded_byte_count: usize = 0;
            let rex = 0x40 | ((source_gpr >> 3) << 2) | (base >> 3);
            if rex != 0x40 {
                instruction_bytes[encoded_byte_count] = rex;
                encoded_byte_count += 1;
            }
            let low_rm = base & 7;
            let mode = if low_rm == 5 { 1_u8 } else { 0_u8 };
            instruction_bytes[encoded_byte_count] = 0x89;
            instruction_bytes[encoded_byte_count + 1] =
                (mode << 6) | ((source_gpr & 7) << 3) | low_rm;
            encoded_byte_count += 2;
            match low_rm {
                4 => {
                    instruction_bytes[encoded_byte_count] = 0x24;
                    encoded_byte_count += 1;
                }
                5 => {
                    instruction_bytes[encoded_byte_count] = 0;
                    encoded_byte_count += 1;
                }
                _ => {}
            }
            return Some((instruction_bytes, encoded_byte_count as u8));
        }
        if let Self::AddFloat32 {
            destination_xmm,
            source_xmm,
        }
        | Self::SubFloat32 {
            destination_xmm,
            source_xmm,
        }
        | Self::MulFloat32 {
            destination_xmm,
            source_xmm,
        } = self
        {
            if destination_xmm >= 16 || source_xmm >= 16 {
                return None;
            }
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let opcode = match self {
                Self::AddFloat32 { .. } => 0x58,
                Self::MulFloat32 { .. } => 0x59,
                Self::SubFloat32 { .. } => 0x5c,
                _ => unreachable!(),
            };
            let mut instruction_bytes = [0_u8; 15];
            let mut encoded_byte_count: usize = 0;
            let rex = 0x40 | ((destination_xmm >> 3) << 2) | (source_xmm >> 3);
            if rex != 0x40 {
                instruction_bytes[encoded_byte_count] = rex;
                encoded_byte_count += 1;
            }
            instruction_bytes[encoded_byte_count] = 0x0f;
            instruction_bytes[encoded_byte_count + 1] = opcode;
            instruction_bytes[encoded_byte_count + 2] =
                0xc0 | ((destination_xmm & 7) << 3) | (source_xmm & 7);
            encoded_byte_count += 3;
            return Some((instruction_bytes, encoded_byte_count as u8));
        }
        if let Self::AbsWordsSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::AbsDoublewordsSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::SignExtendWordsToDoublewords {
            destination_xmm,
            source_xmm,
        }
        | Self::ZeroExtendBytesToWords {
            destination_xmm,
            source_xmm,
        }
        | Self::ZeroExtendBytesToDoublewords {
            destination_xmm,
            source_xmm,
        }
        | Self::MulHighRoundScaleWords {
            destination_xmm,
            source_xmm,
        }
        | Self::MulLowDoublewords {
            destination_xmm,
            source_xmm,
        }
        | Self::MinBytesSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MaxBytesSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MinWordsUnsigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MaxWordsUnsigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MinDoublewordsSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MaxDoublewordsSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MinDoublewordsUnsigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MaxDoublewordsUnsigned {
            destination_xmm,
            source_xmm,
        }
        | Self::CompareEqualQuadwords {
            destination_xmm,
            source_xmm,
        }
        | Self::CompareGreaterQuadwordsSigned {
            destination_xmm,
            source_xmm,
        } = self
        {
            if destination_xmm >= 16 || source_xmm >= 16 {
                return None;
            }
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let op3 = match self {
                Self::AbsWordsSigned { .. } => 0x1d,
                Self::AbsDoublewordsSigned { .. } => 0x1e,
                Self::SignExtendWordsToDoublewords { .. } => 0x23,
                Self::ZeroExtendBytesToWords { .. } => 0x30,
                Self::ZeroExtendBytesToDoublewords { .. } => 0x31,
                Self::MulHighRoundScaleWords { .. } => 0x0b,
                Self::MulLowDoublewords { .. } => 0x40,
                Self::CompareEqualQuadwords { .. } => 0x29,
                Self::CompareGreaterQuadwordsSigned { .. } => 0x37,
                Self::MinBytesSigned { .. } => 0x38,
                Self::MinDoublewordsSigned { .. } => 0x39,
                Self::MinWordsUnsigned { .. } => 0x3a,
                Self::MinDoublewordsUnsigned { .. } => 0x3b,
                Self::MaxBytesSigned { .. } => 0x3c,
                Self::MaxDoublewordsSigned { .. } => 0x3d,
                Self::MaxWordsUnsigned { .. } => 0x3e,
                Self::MaxDoublewordsUnsigned { .. } => 0x3f,
                _ => unreachable!(),
            };
            let mut instruction_bytes = [0_u8; 15];
            let mut encoded_byte_count: usize = 0;
            instruction_bytes[encoded_byte_count] = 0x66;
            encoded_byte_count += 1;
            let rex = 0x40 | ((destination_xmm >> 3) << 2) | (source_xmm >> 3);
            if rex != 0x40 {
                instruction_bytes[encoded_byte_count] = rex;
                encoded_byte_count += 1;
            }
            instruction_bytes[encoded_byte_count] = 0x0f;
            instruction_bytes[encoded_byte_count + 1] = 0x38;
            instruction_bytes[encoded_byte_count + 2] = op3;
            instruction_bytes[encoded_byte_count + 3] =
                0xc0 | ((destination_xmm & 7) << 3) | (source_xmm & 7);
            encoded_byte_count += 4;
            return Some((instruction_bytes, encoded_byte_count as u8));
        }
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        let (prefix, opcode, reg, rm, register_operand, immediate) = match self {
            Self::LoadUnaligned {
                destination_xmm,
                base,
            } => (0xf3, 0x6f, destination_xmm, base, false, None),
            Self::StoreUnaligned { base, source_xmm } => {
                (0xf3, 0x7f, source_xmm, base, false, None)
            }
            Self::LoadQuad {
                destination_xmm,
                base,
            } => (0xf3, 0x7e, destination_xmm, base, false, None),
            Self::StoreQuad { base, source_xmm } => (0x66, 0xd6, source_xmm, base, false, None),
            Self::LoadDword {
                destination_xmm,
                base,
            } => (0x66, 0x6e, destination_xmm, base, false, None),
            Self::StoreDword { base, source_xmm } => (0x66, 0x7e, source_xmm, base, false, None),
            Self::AddWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfd, destination_xmm, source_xmm, true, None),
            Self::SubWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xf9, destination_xmm, source_xmm, true, None),
            Self::MulLowWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xd5, destination_xmm, source_xmm, true, None),
            Self::MulHighWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe5, destination_xmm, source_xmm, true, None),
            Self::CompareEqualWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x75, destination_xmm, source_xmm, true, None),
            Self::AddBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfc, destination_xmm, source_xmm, true, None),
            Self::AddDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfe, destination_xmm, source_xmm, true, None),
            Self::SubDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfa, destination_xmm, source_xmm, true, None),
            Self::AddQuadwords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xd4, destination_xmm, source_xmm, true, None),
            Self::SubQuadwords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfb, destination_xmm, source_xmm, true, None),
            Self::MinWordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xea, destination_xmm, source_xmm, true, None),
            Self::MaxWordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xee, destination_xmm, source_xmm, true, None),
            Self::AddBytesUnsignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xdc, destination_xmm, source_xmm, true, None),
            Self::SubBytesUnsignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xd8, destination_xmm, source_xmm, true, None),
            Self::AddBytesSignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xec, destination_xmm, source_xmm, true, None),
            Self::SubBytesSignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe8, destination_xmm, source_xmm, true, None),
            Self::AddWordsSignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xed, destination_xmm, source_xmm, true, None),
            Self::SubWordsSignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe9, destination_xmm, source_xmm, true, None),
            Self::AddWordsUnsignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xdd, destination_xmm, source_xmm, true, None),
            Self::SubWordsUnsignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xd9, destination_xmm, source_xmm, true, None),
            Self::AvgBytesUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe0, destination_xmm, source_xmm, true, None),
            Self::AvgWordsUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe3, destination_xmm, source_xmm, true, None),
            Self::MulHighWordsUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe4, destination_xmm, source_xmm, true, None),
            Self::MulAddWordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xf5, destination_xmm, source_xmm, true, None),
            Self::CompareGreaterWordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x65, destination_xmm, source_xmm, true, None),
            Self::CompareEqualBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x74, destination_xmm, source_xmm, true, None),
            Self::CompareGreaterBytesSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x64, destination_xmm, source_xmm, true, None),
            Self::SubBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xf8, destination_xmm, source_xmm, true, None),
            Self::MinBytesUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xda, destination_xmm, source_xmm, true, None),
            Self::MaxBytesUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xde, destination_xmm, source_xmm, true, None),
            Self::CompareEqualDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x76, destination_xmm, source_xmm, true, None),
            Self::CompareGreaterDoublewordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x66, destination_xmm, source_xmm, true, None),
            Self::MoveMaskBytes {
                destination_gpr,
                source_xmm,
            } => (0x66, 0xd7, destination_gpr, source_xmm, true, None),
            Self::BitwiseAndPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xdb, destination_xmm, source_xmm, true, None),
            Self::BitwiseAndNotPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xdf, destination_xmm, source_xmm, true, None),
            Self::BitwiseOrPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xeb, destination_xmm, source_xmm, true, None),
            Self::UnpackLowBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x60, destination_xmm, source_xmm, true, None),
            Self::UnpackLowWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x61, destination_xmm, source_xmm, true, None),
            Self::UnpackHighWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x69, destination_xmm, source_xmm, true, None),
            Self::UnpackLowDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x62, destination_xmm, source_xmm, true, None),
            Self::UnpackHighDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x6a, destination_xmm, source_xmm, true, None),
            Self::UnpackLowQuadwords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x6c, destination_xmm, source_xmm, true, None),
            Self::UnpackHighQuadwords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x6d, destination_xmm, source_xmm, true, None),
            Self::XorPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xef, destination_xmm, source_xmm, true, None),
            Self::PackUnsignedSaturatingWordsToBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x67, destination_xmm, source_xmm, true, None),
            Self::ShiftRightArithmeticWords { xmm, count } => {
                if count >= 16 {
                    return None;
                }
                (0x66, 0x71, 4, xmm, true, Some(count))
            }
            Self::ShiftLeftWords { xmm, count } => {
                if count >= 16 {
                    return None;
                }
                (0x66, 0x71, 6, xmm, true, Some(count))
            }
            Self::ShiftLeftWordsUniform {
                destination_xmm,
                count_xmm,
            } => (0x66, 0xf1, destination_xmm, count_xmm, true, None),
            Self::SadUnsignedBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xf6, destination_xmm, source_xmm, true, None),
            Self::MoveDwordToGpr {
                destination_gpr,
                source_xmm,
            } => (0x66, 0x7e, source_xmm, destination_gpr, true, None),
            Self::MoveQuadFromGpr {
                destination_xmm,
                source_gpr,
            } => (0x66, 0x6e, destination_xmm, source_gpr, true, None),
            Self::CopyPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x6f, destination_xmm, source_xmm, true, None),
            Self::CopyLowQuadZeroExtend {
                destination_xmm,
                source_xmm,
            } => (0xf3, 0x7e, destination_xmm, source_xmm, true, None),
            Self::ShuffleLowWords {
                destination_xmm,
                source_xmm,
                control,
            } => (0xf2, 0x70, destination_xmm, source_xmm, true, Some(control)),
            Self::ShuffleHighWords {
                destination_xmm,
                source_xmm,
                control,
            } => (0xf3, 0x70, destination_xmm, source_xmm, true, Some(control)),
            Self::ShuffleDoublewords {
                destination_xmm,
                source_xmm,
                control,
            } => (0x66, 0x70, destination_xmm, source_xmm, true, Some(control)),
            Self::ShiftRightLogicalWords { xmm, count } => {
                if count >= 16 {
                    return None;
                }
                (0x66, 0x71, 2, xmm, true, Some(count))
            }
            Self::ShiftLeftQuadwords { xmm, count } => {
                if count >= 64 {
                    return None;
                }
                (0x66, 0x73, 6, xmm, true, Some(count))
            }
            Self::ShiftRightLogicalQuadwords { xmm, count } => {
                if count >= 64 {
                    return None;
                }
                (0x66, 0x73, 2, xmm, true, Some(count))
            }
            Self::ShiftLeftDoublewords { xmm, count } => {
                if count >= 32 {
                    return None;
                }
                (0x66, 0x72, 6, xmm, true, Some(count))
            }
            Self::ShiftRightArithmeticDoublewords { xmm, count } => {
                if count >= 32 {
                    return None;
                }
                (0x66, 0x72, 4, xmm, true, Some(count))
            }
            Self::ShiftRightLogicalDoublewords { xmm, count } => {
                if count >= 32 {
                    return None;
                }
                (0x66, 0x72, 2, xmm, true, Some(count))
            }
            Self::ExtractWord {
                destination_gpr,
                source_xmm,
                lane,
            } => {
                if lane >= 8 {
                    return None;
                }
                (0x66, 0xc5, destination_gpr, source_xmm, true, Some(lane))
            }
            Self::InsertWord {
                destination_xmm,
                source_gpr,
                lane,
            } => {
                if lane >= 8 {
                    return None;
                }
                (0x66, 0xc4, destination_xmm, source_gpr, true, Some(lane))
            }
            _ => return None,
        };
        if reg >= 16 || rm >= 16 {
            return None;
        }
        let mut instruction_bytes = [0_u8; 15];
        let mut encoded_byte_count: usize = 0;
        instruction_bytes[encoded_byte_count] = prefix;
        encoded_byte_count += 1;
        let wide = matches!(self, Self::MoveQuadFromGpr { .. });
        let rex = 0x40 | ((wide as u8) << 3) | ((reg >> 3) << 2) | (rm >> 3);
        if rex != 0x40 {
            instruction_bytes[encoded_byte_count] = rex;
            encoded_byte_count += 1;
        }
        let low_rm = rm & 7;
        // In memory operands RSP/R12 need a SIB and RBP/R13 need a displacement.
        let mode = if register_operand {
            3
        } else if low_rm == 5 {
            1
        } else {
            0
        };
        instruction_bytes[encoded_byte_count] = 0x0f;
        instruction_bytes[encoded_byte_count + 1] = opcode;
        instruction_bytes[encoded_byte_count + 2] = (mode << 6) | ((reg & 7) << 3) | low_rm;
        encoded_byte_count += 3;
        if !register_operand {
            match low_rm {
                4 => {
                    instruction_bytes[encoded_byte_count] = 0x24;
                    encoded_byte_count += 1;
                }
                5 => {
                    instruction_bytes[encoded_byte_count] = 0;
                    encoded_byte_count += 1;
                }
                _ => {}
            }
        }
        if let Some(imm) = immediate {
            instruction_bytes[encoded_byte_count] = imm;
            encoded_byte_count += 1;
        }
        Some((instruction_bytes, encoded_byte_count as u8))
    }

    /// Decode the canonical selected form and return the bytes left after it.
    pub fn decode(bytes: &[u8]) -> Option<(Self, &[u8])> {
        if let Some((instruction, remaining)) =
            super::super::crypto::CryptoInstruction::decode(bytes)
        {
            return Some((Self::Crypto(instruction), remaining));
        }
        if let Some(decoded) = Self::decode_evex(bytes) {
            return Some(decoded);
        }
        let (&prefix, rest_after_prefix) = bytes.split_first()?;
        if matches!(prefix, 0xc4 | 0xc5) {
            return Self::decode_vex(bytes);
        }
        if matches!(prefix, 0x48 | 0x49) {
            if let [rex @ (0x48 | 0x49), opcode @ 0xb8..=0xbf, imm @ ..] = bytes {
                let (imm_bytes, tail) = imm.split_at_checked(8)?;
                let immediate = u64::from_le_bytes(imm_bytes.try_into().ok()?);
                return Some((
                    Self::MovabsGprImm64 {
                        destination_gpr: ((rex & 1) << 3) | (opcode & 7),
                        immediate,
                    },
                    tail,
                ));
            }
            return None;
        }
        if matches!(prefix, 0x0f | 0x41 | 0x44 | 0x45) {
            let (reg_high, rm_high, rest) = match bytes {
                [rex @ (0x41 | 0x44 | 0x45), rest @ ..] => ((rex & 4) << 1, (rex & 1) << 3, rest),
                _ => (0, 0, bytes),
            };
            if let [0x0f, opcode @ (0x58 | 0x59 | 0x5c), modrm, tail @ ..] = rest
                && (modrm >> 6) == 3
            {
                let destination_xmm = reg_high | ((modrm >> 3) & 7);
                let source_xmm = rm_high | (modrm & 7);
                let insn = match opcode {
                    0x58 => Self::AddFloat32 {
                        destination_xmm,
                        source_xmm,
                    },
                    0x59 => Self::MulFloat32 {
                        destination_xmm,
                        source_xmm,
                    },
                    0x5c => Self::SubFloat32 {
                        destination_xmm,
                        source_xmm,
                    },
                    _ => unreachable!(),
                };
                return Some((insn, tail));
            }
        }
        if matches!(prefix, 0x41 | 0x44 | 0x45 | 0x89) {
            let (reg_high, rm_high, rest) = match bytes {
                [rex @ (0x41 | 0x44 | 0x45), rest @ ..] => ((rex & 4) << 1, (rex & 1) << 3, rest),
                _ => (0, 0, bytes),
            };
            let [0x89, modrm, after_modrm @ ..] = rest else {
                return None;
            };
            let mode = modrm >> 6;
            let source_gpr = reg_high | ((modrm >> 3) & 7);
            let base = rm_high | (modrm & 7);
            let low_rm = base & 7;
            if mode != u8::from(low_rm == 5) {
                return None;
            }
            let tail = match low_rm {
                4 => {
                    let (&sib, tail) = after_modrm.split_first()?;
                    if sib != 0x24 {
                        return None;
                    }
                    tail
                }
                5 => {
                    let (&disp, tail) = after_modrm.split_first()?;
                    if disp != 0 {
                        return None;
                    }
                    tail
                }
                _ => after_modrm,
            };
            return Some((Self::StoreDwordFromGpr { base, source_gpr }, tail));
        }
        let bytes = rest_after_prefix;
        if let [
            rex @ (0x48 | 0x49 | 0x4c | 0x4d),
            0x0f,
            0x6e,
            modrm,
            tail @ ..,
        ] = bytes
            && prefix == 0x66
            && modrm >> 6 == 3
        {
            return Some((
                Self::MoveQuadFromGpr {
                    destination_xmm: ((rex & 4) << 1) | ((modrm >> 3) & 7),
                    source_gpr: ((rex & 1) << 3) | (modrm & 7),
                },
                tail,
            ));
        }
        let (reg_high, rm_high, bytes) = match bytes {
            [rex @ (0x41 | 0x44 | 0x45), rest @ ..] => ((rex & 4) << 1, (rex & 1) << 3, rest),
            _ => (0, 0, bytes),
        };
        if let [
            0x0f,
            0x38,
            op3 @ (0x1d | 0x1e | 0x23 | 0x30 | 0x31 | 0x0b | 0x29 | 0x37 | 0x38 | 0x39 | 0x3a
            | 0x3b | 0x3c | 0x3d | 0x3e | 0x3f | 0x40),
            modrm,
            rest @ ..,
        ] = bytes
        {
            if prefix == 0x66 && (modrm >> 6) == 3 {
                let destination_xmm = reg_high | ((modrm >> 3) & 7);
                let source_xmm = rm_high | (modrm & 7);
                let insn = match op3 {
                    0x1d => Self::AbsWordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x1e => Self::AbsDoublewordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x23 => Self::SignExtendWordsToDoublewords {
                        destination_xmm,
                        source_xmm,
                    },
                    0x30 => Self::ZeroExtendBytesToWords {
                        destination_xmm,
                        source_xmm,
                    },
                    0x31 => Self::ZeroExtendBytesToDoublewords {
                        destination_xmm,
                        source_xmm,
                    },
                    0x0b => Self::MulHighRoundScaleWords {
                        destination_xmm,
                        source_xmm,
                    },
                    0x40 => Self::MulLowDoublewords {
                        destination_xmm,
                        source_xmm,
                    },
                    0x29 => Self::CompareEqualQuadwords {
                        destination_xmm,
                        source_xmm,
                    },
                    0x37 => Self::CompareGreaterQuadwordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x38 => Self::MinBytesSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x39 => Self::MinDoublewordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3a => Self::MinWordsUnsigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3b => Self::MinDoublewordsUnsigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3c => Self::MaxBytesSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3d => Self::MaxDoublewordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3e => Self::MaxWordsUnsigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3f => Self::MaxDoublewordsUnsigned {
                        destination_xmm,
                        source_xmm,
                    },
                    _ => unreachable!(),
                };
                return Some((insn, rest));
            }
            return None;
        }
        let [0x0f, opcode, modrm, rest @ ..] = bytes else {
            return None;
        };
        let reg = reg_high | ((modrm >> 3) & 7);
        let rm = rm_high | (modrm & 7);
        if modrm >> 6 == 3 && *opcode == 0x70 {
            let (&control, tail) = rest.split_first()?;
            let shuffle = match prefix {
                0xf2 => Self::ShuffleLowWords {
                    destination_xmm: reg,
                    source_xmm: rm,
                    control,
                },
                0xf3 => Self::ShuffleHighWords {
                    destination_xmm: reg,
                    source_xmm: rm,
                    control,
                },
                0x66 => Self::ShuffleDoublewords {
                    destination_xmm: reg,
                    source_xmm: rm,
                    control,
                },
                _ => return None,
            };
            return Some((shuffle, tail));
        }
        if (prefix, *opcode, modrm >> 6) == (0xf3, 0x7e, 3) {
            return Some((
                Self::CopyLowQuadZeroExtend {
                    destination_xmm: reg,
                    source_xmm: rm,
                },
                rest,
            ));
        }
        if (prefix, modrm >> 6) == (0x66, 3) {
            return match opcode {
                0x6f => Some((
                    Self::CopyPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xf1 => Some((
                    Self::ShiftLeftWordsUniform {
                        destination_xmm: reg,
                        count_xmm: rm,
                    },
                    rest,
                )),
                0xf6 => Some((
                    Self::SadUnsignedBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x7e => Some((
                    Self::MoveDwordToGpr {
                        destination_gpr: rm,
                        source_xmm: reg,
                    },
                    rest,
                )),
                0xfd => Some((
                    Self::AddWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xf9 => Some((
                    Self::SubWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd5 => Some((
                    Self::MulLowWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe5 => Some((
                    Self::MulHighWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x75 => Some((
                    Self::CompareEqualWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xfc => Some((
                    Self::AddBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xfe => Some((
                    Self::AddDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xfa => Some((
                    Self::SubDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd4 => Some((
                    Self::AddQuadwords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xfb => Some((
                    Self::SubQuadwords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xea => Some((
                    Self::MinWordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xee => Some((
                    Self::MaxWordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xdc => Some((
                    Self::AddBytesUnsignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd8 => Some((
                    Self::SubBytesUnsignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xec => Some((
                    Self::AddBytesSignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe8 => Some((
                    Self::SubBytesSignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xed => Some((
                    Self::AddWordsSignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe9 => Some((
                    Self::SubWordsSignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xdd => Some((
                    Self::AddWordsUnsignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd9 => Some((
                    Self::SubWordsUnsignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe0 => Some((
                    Self::AvgBytesUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe3 => Some((
                    Self::AvgWordsUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe4 => Some((
                    Self::MulHighWordsUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xf5 => Some((
                    Self::MulAddWordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x74 => Some((
                    Self::CompareEqualBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x64 => Some((
                    Self::CompareGreaterBytesSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xf8 => Some((
                    Self::SubBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xda => Some((
                    Self::MinBytesUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xde => Some((
                    Self::MaxBytesUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x76 => Some((
                    Self::CompareEqualDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x66 => Some((
                    Self::CompareGreaterDoublewordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd7 => Some((
                    Self::MoveMaskBytes {
                        destination_gpr: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x65 => Some((
                    Self::CompareGreaterWordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xdb => Some((
                    Self::BitwiseAndPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xdf => Some((
                    Self::BitwiseAndNotPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xeb => Some((
                    Self::BitwiseOrPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x60 => Some((
                    Self::UnpackLowBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x61 => Some((
                    Self::UnpackLowWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x69 => Some((
                    Self::UnpackHighWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x62 => Some((
                    Self::UnpackLowDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x6a => Some((
                    Self::UnpackHighDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x6c => Some((
                    Self::UnpackLowQuadwords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x6d => Some((
                    Self::UnpackHighQuadwords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xef => Some((
                    Self::XorPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x67 => Some((
                    Self::PackUnsignedSaturatingWordsToBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x71 if reg == 4 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 16)
                        .then_some((Self::ShiftRightArithmeticWords { xmm: rm, count }, tail))
                }
                0x71 if reg == 6 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 16).then_some((Self::ShiftLeftWords { xmm: rm, count }, tail))
                }
                0x71 if reg == 2 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 16).then_some((Self::ShiftRightLogicalWords { xmm: rm, count }, tail))
                }
                0x73 if reg == 6 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 64).then_some((Self::ShiftLeftQuadwords { xmm: rm, count }, tail))
                }
                0x73 if reg == 2 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 64)
                        .then_some((Self::ShiftRightLogicalQuadwords { xmm: rm, count }, tail))
                }
                0x72 if reg == 6 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 32).then_some((Self::ShiftLeftDoublewords { xmm: rm, count }, tail))
                }
                0x72 if reg == 4 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 32).then_some((
                        Self::ShiftRightArithmeticDoublewords { xmm: rm, count },
                        tail,
                    ))
                }
                0x72 if reg == 2 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 32)
                        .then_some((Self::ShiftRightLogicalDoublewords { xmm: rm, count }, tail))
                }
                0xc5 => {
                    let (&lane, tail) = rest.split_first()?;
                    (lane < 8).then_some((
                        Self::ExtractWord {
                            destination_gpr: reg,
                            source_xmm: rm,
                            lane,
                        },
                        tail,
                    ))
                }
                0xc4 => {
                    let (&lane, tail) = rest.split_first()?;
                    (lane < 8).then_some((
                        Self::InsertWord {
                            destination_xmm: reg,
                            source_gpr: rm,
                            lane,
                        },
                        tail,
                    ))
                }
                _ => None,
            };
        }
        let rest = match (modrm >> 6, rm & 7, rest) {
            (0, 4, [0x24, tail @ ..]) | (1, 5, [0, tail @ ..]) => tail,
            (0, 0..=3 | 6..=7, tail) => tail,
            _ => return None,
        };
        let instruction = match (prefix, opcode) {
            (0xf3, 0x6f) => Self::LoadUnaligned {
                destination_xmm: reg,
                base: rm,
            },
            (0xf3, 0x7f) => Self::StoreUnaligned {
                base: rm,
                source_xmm: reg,
            },
            (0xf3, 0x7e) => Self::LoadQuad {
                destination_xmm: reg,
                base: rm,
            },
            (0x66, 0xd6) => Self::StoreQuad {
                base: rm,
                source_xmm: reg,
            },
            (0x66, 0x6e) => Self::LoadDword {
                destination_xmm: reg,
                base: rm,
            },
            (0x66, 0x7e) => Self::StoreDword {
                base: rm,
                source_xmm: reg,
            },
            _ => return None,
        };
        Some((instruction, rest))
    }
}
