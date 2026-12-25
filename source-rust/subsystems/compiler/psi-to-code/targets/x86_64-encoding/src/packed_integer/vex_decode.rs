// Support decoder in `packed_integer` for canonical 128-bit and 256-bit VEX
// (AVX/AVX2/FMA/F16C/VSIB gather) instructions.

use super::Instruction;

impl Instruction {
    pub(super) fn decode_vex(bytes: &[u8]) -> Option<(Self, &[u8])> {
        if bytes.starts_with(&[0xc5, 0xf8, 0x77]) {
            return Some((Self::Vzeroupper, &bytes[3..]));
        }
        if let [
            0xc4,
            prefix_registers,
            prefix_operands,
            opcode @ (0x90 | 0x92),
            ..,
        ] = bytes
            && prefix_registers & 0x1f == 2
            && prefix_operands & 0x87 == 0x05
        {
            let [modrm, sib, ..] = &bytes[4..] else {
                return None;
            };
            let destination_ymm = (((prefix_registers >> 7) ^ 1) << 3) | ((modrm >> 3) & 7);
            let base_gpr = ((((prefix_registers >> 5) & 1) ^ 1) << 3) | (sib & 7);
            let indices_ymm = ((((prefix_registers >> 6) & 1) ^ 1) << 3) | ((sib >> 3) & 7);
            let mask_ymm = (!(prefix_operands >> 3)) & 15;
            let (encoded, length) =
                Self::encode_gather(*opcode, destination_ymm, base_gpr, indices_ymm, mask_ymm)?;
            let tail = bytes.strip_prefix(&encoded[..usize::from(length)])?;
            let instruction = if *opcode == 0x90 {
                Self::VpgatherddYmm {
                    destination_ymm,
                    base_gpr,
                    indices_ymm,
                    mask_ymm,
                }
            } else {
                Self::VgatherdpsYmm {
                    destination_ymm,
                    base_gpr,
                    indices_ymm,
                    mask_ymm,
                }
            };
            return Some((instruction, tail));
        }
        let (&leading_prefix_byte, bytes_after_prefix_lead) = bytes.split_first()?;
        let (map, r_high, b_high, wide_bit, is_256, vvvv, pp, bytes_after_prefix) =
            match leading_prefix_byte {
                0xc5 => {
                    let (&first_prefix_payload_byte, tail) =
                        bytes_after_prefix_lead.split_first()?;
                    let is_256 = (first_prefix_payload_byte & 0x04) != 0;
                    let r_high = ((first_prefix_payload_byte >> 7) ^ 1) << 3;
                    let vvvv = (!(first_prefix_payload_byte >> 3)) & 0x0f;
                    (
                        1_u8,
                        r_high,
                        0_u8,
                        false,
                        is_256,
                        vvvv,
                        first_prefix_payload_byte & 3,
                        tail,
                    )
                }
                0xc4 => {
                    let (&first_prefix_payload_byte, tail) =
                        bytes_after_prefix_lead.split_first()?;
                    let (&second_prefix_payload_byte, tail) = tail.split_first()?;
                    if (first_prefix_payload_byte & 0x40) == 0 {
                        return None; // X=0 (~X=1) required
                    }
                    let map = first_prefix_payload_byte & 0x1f;
                    let r_high = ((first_prefix_payload_byte >> 7) ^ 1) << 3;
                    let b_high = (((first_prefix_payload_byte >> 5) & 1) ^ 1) << 3;
                    let wide_bit = (second_prefix_payload_byte >> 7) != 0;
                    let is_256 = (second_prefix_payload_byte & 0x04) != 0;
                    let vvvv = (!(second_prefix_payload_byte >> 3)) & 0x0f;
                    let pp = second_prefix_payload_byte & 3;
                    if map == 1 && !wide_bit && b_high == 0 {
                        return None; // Non-canonical 3-byte VEX when 2-byte applies
                    }
                    (map, r_high, b_high, wide_bit, is_256, vvvv, pp, tail)
                }
                _ => return None,
            };
        let (&opcode, bytes_after_opcode) = bytes_after_prefix.split_first()?;
        let (&modrm, after_modrm) = bytes_after_opcode.split_first()?;
        let mode = modrm >> 6;
        let reg = r_high | ((modrm >> 3) & 7);
        let rm = b_high | (modrm & 7);
        let low_rm = rm & 7;
        if mode == 3 {
            if is_256 {
                let (instruction, tail) = match (map, pp, wide_bit, opcode) {
                    (1, 0, false, 0x58) => (
                        Self::VaddpsYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0x5c) => (
                        Self::VsubpsYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0x59) => (
                        Self::VmulpsYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0x28) if vvvv == 0 => (
                        Self::VmovapsYmmReg {
                            destination_ymm: reg,
                            source_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x18) if vvvv == 0 => (
                        Self::VbroadcastssYmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x78) if vvvv == 0 => (
                        Self::VpbroadcastbYmmXmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x79) if vvvv == 0 => (
                        Self::VpbroadcastwYmmXmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x58) if vvvv == 0 => (
                        Self::VpbroadcastdYmmXmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x59) if vvvv == 0 => (
                        Self::VpbroadcastqYmmXmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0xb8) => (
                        Self::Vfmadd231psYmm {
                            destination_ymm: reg,
                            a_ymm: vvvv,
                            b_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x98) => (
                        Self::Vfmadd132psYmm {
                            destination_ymm: reg,
                            c_ymm: vvvv,
                            b_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (3, 1, false, 0x19) if vvvv == 0 => {
                        let (&imm, tail) = after_modrm.split_first()?;
                        if imm != 1 {
                            return None;
                        }
                        (
                            Self::Vextractf128Hi {
                                destination_xmm: rm,
                                source_ymm: reg,
                            },
                            tail,
                        )
                    }
                    (3, 1, false, 0x38) => {
                        let (&imm, tail) = after_modrm.split_first()?;
                        if imm != 1 {
                            return None;
                        }
                        (
                            Self::Vinserti128Hi {
                                destination_ymm: reg,
                                low_ymm: vvvv,
                                high_xmm: rm,
                            },
                            tail,
                        )
                    }
                    (1, 1, false, 0xfd) => (
                        Self::VpaddwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xfc) => (
                        Self::VpaddbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xf8) => (
                        Self::VpsubbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xec) => (
                        Self::VpaddsbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xdd) => (
                        Self::VpadduswYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xd9) => (
                        Self::VpsubuswYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xd4) => (
                        Self::VpaddqYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xfb) => (
                        Self::VpsubqYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x29) => (
                        Self::VpcmpeqqYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x37) => (
                        Self::VpcmpgtqYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xe8) => (
                        Self::VpsubsbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x38) => (
                        Self::VpminsbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x3c) => (
                        Self::VpmaxsbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xdc) => (
                        Self::VpaddusbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xd8) => (
                        Self::VpsubusbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xed) => (
                        Self::VpaddswYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xe9) => (
                        Self::VpsubswYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xef) => (
                        Self::VpxorYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xdb) => (
                        Self::VpandYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xeb) => (
                        Self::VporYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xda) => (
                        Self::VpminubYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x00) => (
                        Self::VpshufbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xde) => (
                        Self::VpmaxubYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x74) => (
                        Self::VpcmpeqbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x61) => (
                        Self::VpunpcklwdYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x69) => (
                        Self::VpunpckhwdYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x62) => (
                        Self::VpunpckldqYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x6a) => (
                        Self::VpunpckhdqYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x6c) => (
                        Self::VpunpcklqdqYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x6d) => (
                        Self::VpunpckhqdqYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x60) => (
                        Self::VpunpcklbwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x68) => (
                        Self::VpunpckhbwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x71) if reg == 2 => {
                        let (&count, tail) = after_modrm.split_first()?;
                        if count >= 16 {
                            return None;
                        }
                        (
                            Self::VpsrlwImmYmm {
                                destination_ymm: vvvv,
                                source_ymm: rm,
                                count,
                            },
                            tail,
                        )
                    }
                    (1, 1, false, 0x71) if reg == 6 => {
                        let (&count, tail) = after_modrm.split_first()?;
                        if count >= 16 {
                            return None;
                        }
                        (
                            Self::VpsllwImmYmm {
                                destination_ymm: vvvv,
                                source_ymm: rm,
                                count,
                            },
                            tail,
                        )
                    }
                    (1, 1, false, 0xd7) if vvvv == 0 => (
                        Self::VpmovmskbYmm {
                            destination_gpr: reg,
                            source_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xd5) => (
                        Self::VpmullwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x0b) => (
                        Self::VpmulhrswYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x75) => (
                        Self::VpcmpeqwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0x5d) => (
                        Self::VminpsYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0x5f) => (
                        Self::VmaxpsYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0xc2) => {
                        let (&predicate, tail) = after_modrm.split_first()?;
                        if predicate >= 32 {
                            return None;
                        }
                        (
                            Self::VcmppsYmm {
                                destination_ymm: reg,
                                left_ymm: vvvv,
                                right_ymm: rm,
                                predicate,
                            },
                            tail,
                        )
                    }
                    (2, 1, false, 0x08) => (
                        Self::VpsignbYmm {
                            destination_ymm: reg,
                            magnitude_ymm: vvvv,
                            sign_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x64) => (
                        Self::VpcmpgtbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x50) => (
                        Self::VpdpbusdYmm {
                            accumulator_ymm: reg,
                            unsigned_bytes_ymm: vvvv,
                            signed_bytes_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xdf) => (
                        Self::VpandnYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x76) => (
                        Self::VpcmpeqdYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x72) if reg == 6 => {
                        let (&count, tail) = after_modrm.split_first()?;
                        if count >= 32 {
                            return None;
                        }
                        (
                            Self::VpslldImmYmm {
                                destination_ymm: vvvv,
                                source_ymm: rm,
                                count,
                            },
                            tail,
                        )
                    }
                    (1, 0, false, 0x5b) if vvvv == 0 => (
                        Self::Vcvtdq2psYmm {
                            destination_ymm: reg,
                            source_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 2, false, 0x5b) if vvvv == 0 => (
                        Self::Vcvttps2dqYmm {
                            destination_ymm: reg,
                            source_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (3, 1, false, 0x02) => {
                        let (&imm, tail) = after_modrm.split_first()?;
                        (
                            Self::VpblenddYmm {
                                destination_ymm: reg,
                                left_ymm: vvvv,
                                right_ymm: rm,
                                imm,
                            },
                            tail,
                        )
                    }
                    (1, 1, false, 0xf9) => (
                        Self::VpsubwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x04) => (
                        Self::VpmaddubswYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x13) if vvvv == 0 => (
                        Self::Vcvtph2psYmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (3, 1, false, 0x1d) if vvvv == 0 => {
                        let (&rounding, tail) = after_modrm.split_first()?;
                        if rounding != 0 {
                            return None;
                        }
                        (
                            Self::Vcvtps2phYmm {
                                destination_xmm: rm,
                                source_ymm: reg,
                            },
                            tail,
                        )
                    }
                    (1, 1, false, 0xf5) => (
                        Self::VpmaddwdYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xe5) => (
                        Self::VpmulhwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xfe) => (
                        Self::VpadddYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xfa) => (
                        Self::VpsubdYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x40) => (
                        Self::VpmulldYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x6b) => (
                        Self::VpackssdwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x67) => (
                        Self::VpackuswbYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (3, 1, true, 0x00) if vvvv == 0 => {
                        let (&imm, tail) = after_modrm.split_first()?;
                        (
                            Self::VpermqYmm {
                                destination_ymm: reg,
                                source_ymm: rm,
                                imm,
                            },
                            tail,
                        )
                    }
                    (3, 1, false, 0x0f) => {
                        let (&count, tail) = after_modrm.split_first()?;
                        (
                            Self::VpalignrYmm {
                                destination_ymm: reg,
                                left_ymm: vvvv,
                                right_ymm: rm,
                                count,
                            },
                            tail,
                        )
                    }
                    (3, 1, false, 0x46) => {
                        let (&imm, tail) = after_modrm.split_first()?;
                        (
                            Self::Vperm2i128Ymm {
                                destination_ymm: reg,
                                left_ymm: vvvv,
                                right_ymm: rm,
                                imm,
                            },
                            tail,
                        )
                    }
                    (1, 1, false, 0x71) if reg == 4 => {
                        let (&count, tail) = after_modrm.split_first()?;
                        if count >= 16 {
                            return None;
                        }
                        (
                            Self::VpsrawImmYmm {
                                destination_ymm: vvvv,
                                source_ymm: rm,
                                count,
                            },
                            tail,
                        )
                    }
                    (1, 1, false, 0x72) if reg == 4 => {
                        let (&count, tail) = after_modrm.split_first()?;
                        if count >= 32 {
                            return None;
                        }
                        (
                            Self::VpsradImmYmm {
                                destination_ymm: vvvv,
                                source_ymm: rm,
                                count,
                            },
                            tail,
                        )
                    }
                    (1, 1, false, 0x72) if reg == 2 => {
                        let (&count, tail) = after_modrm.split_first()?;
                        if count >= 32 {
                            return None;
                        }
                        (
                            Self::VpsrldImmYmm {
                                destination_ymm: vvvv,
                                source_ymm: rm,
                                count,
                            },
                            tail,
                        )
                    }
                    (2, 1, false, 0x39) => (
                        Self::VpminsdYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x3d) => (
                        Self::VpmaxsdYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x36) => (
                        Self::VpermdYmm {
                            destination_ymm: reg,
                            indices_ymm: vvvv,
                            values_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xea) => (
                        Self::VpminswYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xee) => (
                        Self::VpmaxswYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x3a) => (
                        Self::VpminuwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x3e) => (
                        Self::VpmaxuwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x3b) => (
                        Self::VpminudYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x3f) => (
                        Self::VpmaxudYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0xf6) => (
                        Self::VpsadbwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x1c) if vvvv == 0 => (
                        Self::VpabsbYmm {
                            destination_ymm: reg,
                            source_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x1d) if vvvv == 0 => (
                        Self::VpabswYmm {
                            destination_ymm: reg,
                            source_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x1e) if vvvv == 0 => (
                        Self::VpabsdYmm {
                            destination_ymm: reg,
                            source_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 1, false, 0x65) => (
                        Self::VpcmpgtwYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x30) if vvvv == 0 => (
                        Self::VpmovzxbwYmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x23) if vvvv == 0 => (
                        Self::VpmovsxwdYmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x31) if vvvv == 0 => (
                        Self::VpmovzxbdYmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    _ => return None,
                };
                return Some((instruction, tail));
            }
            let (instruction, tail) = match (map, pp, wide_bit, opcode) {
                (3, 1, false, 0x0f) => {
                    let (&count, tail) = after_modrm.split_first()?;
                    (
                        Self::Vpalignr {
                            destination_xmm: reg,
                            left_xmm: vvvv,
                            right_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x70) if vvvv == 0 => {
                    let (&control, tail) = after_modrm.split_first()?;
                    (
                        Self::Vpshufd {
                            destination_xmm: reg,
                            source_xmm: rm,
                            control,
                        },
                        tail,
                    )
                }
                (3, 1, false, 0x44) => {
                    let (&halves, tail) = after_modrm.split_first()?;
                    let high = match halves {
                        0x00 => false,
                        0x11 => true,
                        _ => return None,
                    };
                    (
                        Self::Vpclmulqdq {
                            destination_xmm: reg,
                            left_xmm: vvvv,
                            right_xmm: rm,
                            high,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0xef) => (
                    Self::Vpxor {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfd) => (
                    Self::Vpaddw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfe) => (
                    Self::Vpaddd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd4) => (
                    Self::Vpaddq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfb) => (
                    Self::Vpsubq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x58) => (
                    Self::Vaddps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x5c) => (
                    Self::Vsubps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x59) => (
                    Self::Vmulps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x5e) => (
                    Self::Vdivps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x58) => (
                    Self::Vaddpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x5c) => (
                    Self::Vsubpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x59) => (
                    Self::Vmulpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x5e) => (
                    Self::Vdivpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x5d) => (
                    Self::Vminps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x5f) => (
                    Self::Vmaxps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x5d) => (
                    Self::Vminpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x5f) => (
                    Self::Vmaxpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0xc2) => {
                    let (&predicate, tail) = after_modrm.split_first()?;
                    if predicate >= 32 {
                        return None;
                    }
                    (
                        Self::Vcmpps {
                            destination_xmm: reg,
                            left_xmm: vvvv,
                            right_xmm: rm,
                            predicate,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0xc2) => {
                    let (&predicate, tail) = after_modrm.split_first()?;
                    if predicate >= 32 {
                        return None;
                    }
                    (
                        Self::Vcmppd {
                            destination_xmm: reg,
                            left_xmm: vvvv,
                            right_xmm: rm,
                            predicate,
                        },
                        tail,
                    )
                }
                (1, 0, false, 0x51) if vvvv == 0 => (
                    Self::Vsqrtps {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x51) if vvvv == 0 => (
                    Self::Vsqrtpd {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x13) if vvvv == 0 => (
                    Self::Vcvtph2ps {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (3, 1, false, 0x1d) if vvvv == 0 && after_modrm.first() == Some(&0) => (
                    Self::Vcvtps2ph {
                        destination_xmm: rm,
                        source_xmm: reg,
                    },
                    &after_modrm[1..],
                ),
                (1, 0, false, 0x5b) if vvvv == 0 => (
                    Self::Vcvtdq2ps {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 2, false, 0x5b) if vvvv == 0 => (
                    Self::Vcvttps2dq {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x28) if vvvv == 0 => (
                    Self::VmovapsReg {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0xb8) => (
                    Self::Vfmadd231ps {
                        destination_xmm: reg,
                        a_xmm: vvvv,
                        b_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x98) => (
                    Self::Vfmadd132ps {
                        destination_xmm: reg,
                        c_xmm: vvvv,
                        b_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, true, 0xb8) => (
                    Self::Vfmadd231pd {
                        destination_xmm: reg,
                        a_xmm: vvvv,
                        b_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, true, 0x98) => (
                    Self::Vfmadd132pd {
                        destination_xmm: reg,
                        c_xmm: vvvv,
                        b_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xf9) => (
                    Self::Vpsubw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xf1) => (
                    Self::VpsllwUniform {
                        destination_xmm: reg,
                        source_xmm: vvvv,
                        count_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd5) => (
                    Self::Vpmullw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x04) => (
                    Self::Vpmaddubsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe5) => (
                    Self::Vpmulhw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x0b) => (
                    Self::Vpmulhrsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x75) => (
                    Self::Vpcmpeqw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfc) => (
                    Self::Vpaddb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xea) => (
                    Self::Vpminsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xee) => (
                    Self::Vpmaxsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xdc) => (
                    Self::Vpaddusb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd8) => (
                    Self::Vpsubusb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xec) => (
                    Self::Vpaddsb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe8) => (
                    Self::Vpsubsb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xed) => (
                    Self::Vpaddsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe9) => (
                    Self::Vpsubsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xdd) => (
                    Self::Vpaddusw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd9) => (
                    Self::Vpsubusw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x38) => (
                    Self::Vpminsb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3c) => (
                    Self::Vpmaxsb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3a) => (
                    Self::Vpminuw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3e) => (
                    Self::Vpmaxuw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x39) => (
                    Self::Vpminsd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3d) => (
                    Self::Vpmaxsd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3b) => (
                    Self::Vpminud {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3f) => (
                    Self::Vpmaxud {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe0) => (
                    Self::Vpavgb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe3) => (
                    Self::Vpavgw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe4) => (
                    Self::Vpmulhuw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x29) => (
                    Self::Vpcmpeqq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x37) => (
                    Self::Vpcmpgtq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x65) => (
                    Self::Vpcmpgtw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x00) => (
                    Self::Vpshufb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x74) => (
                    Self::Vpcmpeqb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x64) => (
                    Self::Vpcmpgtb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xf8) => (
                    Self::Vpsubb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xda) => (
                    Self::Vpminub {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xde) => (
                    Self::Vpmaxub {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x76) => (
                    Self::Vpcmpeqd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x66) => (
                    Self::Vpcmpgtd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xdb) => (
                    Self::Vpand {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xdf) => (
                    Self::Vpandn {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xeb) => (
                    Self::Vpor {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd7) if vvvv == 0 => (
                    Self::Vpmovmskb {
                        destination_gpr: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x50) if vvvv == 0 => (
                    Self::Vmovmskps {
                        destination_gpr: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x50) if vvvv == 0 => (
                    Self::Vmovmskpd {
                        destination_gpr: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x1d) if vvvv == 0 => (
                    Self::Vpabsw {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x1c) if vvvv == 0 => (
                    Self::Vpabsb {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x1e) if vvvv == 0 => (
                    Self::Vpabsd {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x61) => (
                    Self::Vpunpcklwd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x69) => (
                    Self::Vpunpckhwd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x62) => (
                    Self::Vpunpckldq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x6a) => (
                    Self::Vpunpckhdq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x6c) => (
                    Self::Vpunpcklqdq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x6d) => (
                    Self::Vpunpckhqdq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xf5) => (
                    Self::Vpmaddwd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x40) => (
                    Self::Vpmulld {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfa) => (
                    Self::Vpsubd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 3, false, 0x7c) => (
                    Self::Vhaddps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x02) => (
                    Self::Vphaddd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x6b) => (
                    Self::Vpackssdw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x67) => (
                    Self::Vpackuswb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x71) if reg == 4 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpsrawImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x71) if reg == 6 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpsllwImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x71) if reg == 2 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpsrlwImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x73) if reg == 6 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 64 {
                        return None;
                    }
                    (
                        Self::VpsllqImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x73) if reg == 2 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 64 {
                        return None;
                    }
                    (
                        Self::VpsrlqImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x72) if reg == 6 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 32 {
                        return None;
                    }
                    (
                        Self::VpslldImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x72) if reg == 4 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 32 {
                        return None;
                    }
                    (
                        Self::VpsradImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x72) if reg == 2 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 32 {
                        return None;
                    }
                    (
                        Self::VpsrldImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x73) if reg == 7 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpslldqImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x73) if reg == 3 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpsrldqImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0xc5) if vvvv == 0 => {
                    let (&lane, tail) = after_modrm.split_first()?;
                    if lane >= 8 {
                        return None;
                    }
                    (
                        Self::Vpextrw {
                            destination_gpr: reg,
                            source_xmm: rm,
                            lane,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0xc4) => {
                    let (&lane, tail) = after_modrm.split_first()?;
                    if lane >= 8 {
                        return None;
                    }
                    (
                        Self::Vpinsrw {
                            destination_xmm: reg,
                            source_xmm: vvvv,
                            source_gpr: rm,
                            lane,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x60) => (
                    Self::Vpunpcklbw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x68) => (
                    Self::Vpunpckhbw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x23) if vvvv == 0 => (
                    Self::Vpmovsxwd {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x30) if vvvv == 0 => (
                    Self::Vpmovzxbw {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, true, 0x6e) if vvvv == 0 => (
                    Self::VmovqFromGpr {
                        destination_xmm: reg,
                        source_gpr: rm,
                    },
                    after_modrm,
                ),
                (1, 1, true, 0x7e) if vvvv == 0 => (
                    Self::VmovqToGpr {
                        destination_gpr: rm,
                        source_xmm: reg,
                    },
                    after_modrm,
                ),
                (3, 1, true, 0x16) if vvvv == 0 => {
                    let (&lane, tail) = after_modrm.split_first()?;
                    if lane >= 2 {
                        return None;
                    }
                    (
                        Self::Vpextrq {
                            destination_gpr: rm,
                            source_xmm: reg,
                            lane,
                        },
                        tail,
                    )
                }
                (3, 1, true, 0x22) => {
                    let (&lane, tail) = after_modrm.split_first()?;
                    if lane >= 2 {
                        return None;
                    }
                    (
                        Self::Vpinsrq {
                            destination_xmm: reg,
                            source_xmm: vvvv,
                            source_gpr: rm,
                            lane,
                        },
                        tail,
                    )
                }
                _ => return None,
            };
            return Some((instruction, tail));
        }
        if vvvv != 0 || wide_bit {
            return None;
        }
        let after_sib = if low_rm == 4 {
            let (&sib, tail) = after_modrm.split_first()?;
            if sib != 0x24 {
                return None;
            }
            tail
        } else {
            after_modrm
        };
        let (disp, tail) = match (mode, low_rm) {
            (0, 5) => return None,
            (0, _) => (0_i32, after_sib),
            (1, _) => {
                let (&d8, tail) = after_sib.split_first()?;
                let disp = i32::from(d8 as i8);
                if disp == 0 && low_rm != 5 {
                    return None; // Must use mod=0 when disp==0 and base!=rbp/r13
                }
                (disp, tail)
            }
            (2, _) => {
                let (d_bytes, tail) = after_sib.split_at_checked(4)?;
                let disp = i32::from_le_bytes([d_bytes[0], d_bytes[1], d_bytes[2], d_bytes[3]]);
                if i8::try_from(disp).is_ok() {
                    return None; // Must use mod=0 or mod=1
                }
                (disp, tail)
            }
            _ => return None,
        };
        let instruction = match (is_256, map, pp, opcode) {
            (true, 2, 1, 0x59) => Self::VpbroadcastqYmmLoad {
                destination_ymm: reg,
                base: rm,
                disp,
            },
            (true, 2, 1, 0x5a) => Self::Vbroadcasti128Load {
                destination_ymm: reg,
                base: rm,
                disp,
            },
            (true, 1, 2, 0x6f) => Self::VmovdquYmmLoad {
                destination_ymm: reg,
                base: rm,
                disp,
            },
            (true, 1, 2, 0x7f) => Self::VmovdquYmmStore {
                base: rm,
                disp,
                source_ymm: reg,
            },
            (true, 1, 0, 0x10) => Self::VmovupsYmmLoad {
                destination_ymm: reg,
                base: rm,
                disp,
            },
            (true, 1, 0, 0x11) => Self::VmovupsYmmStore {
                base: rm,
                disp,
                source_ymm: reg,
            },
            (false, 1, 2, 0x6f) => Self::VmovdquLoad {
                destination_xmm: reg,
                base: rm,
                disp,
            },
            (false, 1, 2, 0x7f) => Self::VmovdquStore {
                base: rm,
                disp,
                source_xmm: reg,
            },
            (false, 1, 1, 0xe7) => Self::VmovntdqStore {
                base: rm,
                disp,
                source_xmm: reg,
            },
            (true, 1, 0, 0x2b) => Self::VmovntpsYmmStore {
                base: rm,
                disp,
                source_ymm: reg,
            },
            (false, 1, 2, 0x7e) => Self::VmovqLoad {
                destination_xmm: reg,
                base: rm,
                disp,
            },
            (false, 1, 1, 0xd6) => Self::VmovqStore {
                base: rm,
                disp,
                source_xmm: reg,
            },
            (false, 1, 1, 0x6e) => Self::VmovdLoad {
                destination_xmm: reg,
                base: rm,
                disp,
            },
            (false, 1, 1, 0x7e) => Self::VmovdStore {
                base: rm,
                disp,
                source_xmm: reg,
            },
            _ => return None,
        };
        Some((instruction, tail))
    }
}
