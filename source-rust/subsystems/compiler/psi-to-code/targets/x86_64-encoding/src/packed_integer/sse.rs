// Paired encoder and canonical decoder tables in `packed_integer` for legacy
// SSE2/SSSE3/SSE4.1 forms plus top-level dispatch to EVEX, VEX, and crypto.

use super::Instruction;

macro_rules! define_sse_tables {
    (
        float_unprefixed { $($flt_variant:ident => $flt_opcode:literal),+ $(,)? }
        escape_0f38 { $($ext38_variant:ident => $ext38_opcode:literal),+ $(,)? }
        reg_66_0f { $($reg66_variant:ident => $reg66_opcode:literal),+ $(,)? }
        shifts { $($shift_variant:ident => ($shift_opcode:literal, $shift_ext:literal, $shift_limit:literal)),+ $(,)? }
        shuffles { $($shuf_variant:ident => $shuf_prefix:literal),+ $(,)? }
        memory_load { $($ml_variant:ident($ml_reg:ident) => ($ml_prefix:literal, $ml_opcode:literal)),+ $(,)? }
        memory_store { $($ms_variant:ident($ms_reg:ident) => ($ms_prefix:literal, $ms_opcode:literal)),+ $(,)? }
    ) => {
        impl Instruction {
            const fn encode_sse_fixed(self) -> Option<([u8; 15], u8)> {
                let (prefix, opcode, register_field, operand_field, register_operand, immediate) =
                    match self {
                        $(Self::$flt_variant {
                            destination_xmm,
                            source_xmm,
                        } => return encode_unprefixed_0f($flt_opcode, destination_xmm, source_xmm),)+
                        $(Self::$ext38_variant {
                            destination_xmm,
                            source_xmm,
                        } => return encode_prefixed_0f38($ext38_opcode, destination_xmm, source_xmm),)+
                        $(Self::$reg66_variant {
                            destination_xmm,
                            source_xmm,
                        } => (0x66, $reg66_opcode, destination_xmm, source_xmm, true, None),)+
                        $(Self::$shift_variant { xmm, count } => {
                            if count >= $shift_limit {
                                return None;
                            }
                            (0x66, $shift_opcode, $shift_ext, xmm, true, Some(count))
                        })+
                        $(Self::$shuf_variant {
                            destination_xmm,
                            source_xmm,
                            control,
                        } => ($shuf_prefix, 0x70, destination_xmm, source_xmm, true, Some(control)),)+
                        $(Self::$ml_variant { $ml_reg, base } => {
                            ($ml_prefix, $ml_opcode, $ml_reg, base, false, None)
                        })+
                        $(Self::$ms_variant { base, $ms_reg } => {
                            ($ms_prefix, $ms_opcode, $ms_reg, base, false, None)
                        })+
                        Self::MoveMaskBytes {
                            destination_gpr,
                            source_xmm,
                        } => (0x66, 0xd7, destination_gpr, source_xmm, true, None),
                        Self::ShiftLeftWordsUniform {
                            destination_xmm,
                            count_xmm,
                        } => (0x66, 0xf1, destination_xmm, count_xmm, true, None),
                        Self::MoveDwordToGpr {
                            destination_gpr,
                            source_xmm,
                        } => (0x66, 0x7e, source_xmm, destination_gpr, true, None),
                        Self::MoveQuadFromGpr {
                            destination_xmm,
                            source_gpr,
                        } => (0x66, 0x6e, destination_xmm, source_gpr, true, None),
                        Self::CopyLowQuadZeroExtend {
                            destination_xmm,
                            source_xmm,
                        } => (0xf3, 0x7e, destination_xmm, source_xmm, true, None),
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
                        Self::BroadcastGprZmm { .. }
                        | Self::BinaryZmm { .. }
                        | Self::CompareZmmToMask { .. }
                        | Self::MaskToZmm { .. }
                        | Self::UnaryZmm { .. }
                        | Self::ShiftZmm { .. }
                        | Self::InsertI64x4 { .. }
                        | Self::ExtractI64x4 { .. }
                        | Self::LoadIntegerZmm { .. }
                        | Self::StoreIntegerZmm { .. }
                        | Self::Vpternlogd { .. }
                        | Self::Vfmadd231psZmm { .. }
                        | Self::VpdpbusdZmm { .. }
                        | Self::VaddpsZmm { .. }
                        | Self::VmulpsZmm { .. }
                        | Self::VmovupsZmm { .. }
                        | Self::VmovupsLoadZmm { .. }
                        | Self::VmovupsStoreZmm { .. }
                        | Self::Crypto(_)
                        | Self::StoreDwordFromGpr { .. }
                        | Self::VmovdquLoad { .. }
                        | Self::VmovdquStore { .. }
                        | Self::VmovntdqStore { .. }
                        | Self::VmovntpsYmmStore { .. }
                        | Self::VmovqLoad { .. }
                        | Self::VmovqStore { .. }
                        | Self::VmovdLoad { .. }
                        | Self::VmovdStore { .. }
                        | Self::VmovqFromGpr { .. }
                        | Self::VmovqToGpr { .. }
                        | Self::Vpextrq { .. }
                        | Self::Vpinsrq { .. }
                        | Self::Vpxor { .. }
                        | Self::Vpaddw { .. }
                        | Self::Vpsubw { .. }
                        | Self::VpsllwUniform { .. }
                        | Self::Vpmullw { .. }
                        | Self::Vpmaddubsw { .. }
                        | Self::Vpmulhw { .. }
                        | Self::Vpmulhrsw { .. }
                        | Self::Vpcmpeqw { .. }
                        | Self::Vpaddb { .. }
                        | Self::Vpaddd { .. }
                        | Self::Vpaddq { .. }
                        | Self::Vpsubq { .. }
                        | Self::Vpminsw { .. }
                        | Self::Vpmaxsw { .. }
                        | Self::Vpaddusb { .. }
                        | Self::Vpsubusb { .. }
                        | Self::Vpaddsb { .. }
                        | Self::Vpsubsb { .. }
                        | Self::Vpaddsw { .. }
                        | Self::Vpsubsw { .. }
                        | Self::Vpaddusw { .. }
                        | Self::Vpsubusw { .. }
                        | Self::Vpminsb { .. }
                        | Self::Vpmaxsb { .. }
                        | Self::Vpminuw { .. }
                        | Self::Vpmaxuw { .. }
                        | Self::Vpminsd { .. }
                        | Self::Vpmaxsd { .. }
                        | Self::Vpminud { .. }
                        | Self::Vpmaxud { .. }
                        | Self::Vpavgb { .. }
                        | Self::Vpavgw { .. }
                        | Self::Vpmulhuw { .. }
                        | Self::Vpcmpeqq { .. }
                        | Self::Vpcmpgtq { .. }
                        | Self::Vpcmpgtw { .. }
                        | Self::Vpshufb { .. }
                        | Self::Vpcmpeqb { .. }
                        | Self::Vpcmpgtb { .. }
                        | Self::Vpsubb { .. }
                        | Self::Vpminub { .. }
                        | Self::Vpmaxub { .. }
                        | Self::Vpcmpeqd { .. }
                        | Self::Vpcmpgtd { .. }
                        | Self::Vpand { .. }
                        | Self::Vpandn { .. }
                        | Self::Vpor { .. }
                        | Self::Vpabsw { .. }
                        | Self::Vpabsb { .. }
                        | Self::Vpabsd { .. }
                        | Self::VpsrawImm { .. }
                        | Self::VpsllwImm { .. }
                        | Self::VpsrlwImm { .. }
                        | Self::VpsllqImm { .. }
                        | Self::VpsrlqImm { .. }
                        | Self::VpslldImm { .. }
                        | Self::VpsradImm { .. }
                        | Self::VpsrldImm { .. }
                        | Self::VpslldqImm { .. }
                        | Self::VpsrldqImm { .. }
                        | Self::Vpextrw { .. }
                        | Self::Vpinsrw { .. }
                        | Self::MovabsGprImm64 { .. }
                        | Self::Vpunpcklbw { .. }
                        | Self::Vpunpckhbw { .. }
                        | Self::Vpunpcklwd { .. }
                        | Self::Vpunpckhwd { .. }
                        | Self::Vpunpckldq { .. }
                        | Self::Vpunpckhdq { .. }
                        | Self::Vpunpcklqdq { .. }
                        | Self::Vpunpckhqdq { .. }
                        | Self::Vpmovsxwd { .. }
                        | Self::Vpmovzxbw { .. }
                        | Self::Vpmaddwd { .. }
                        | Self::Vpmulld { .. }
                        | Self::Vpsubd { .. }
                        | Self::Vphaddd { .. }
                        | Self::Vpackssdw { .. }
                        | Self::Vpackuswb { .. }
                        | Self::Vaddps { .. }
                        | Self::Vsubps { .. }
                        | Self::Vmulps { .. }
                        | Self::Vdivps { .. }
                        | Self::Vaddpd { .. }
                        | Self::Vsubpd { .. }
                        | Self::Vmulpd { .. }
                        | Self::Vdivpd { .. }
                        | Self::Vminps { .. }
                        | Self::Vmaxps { .. }
                        | Self::Vminpd { .. }
                        | Self::Vmaxpd { .. }
                        | Self::Vcmpps { .. }
                        | Self::Vcmppd { .. }
                        | Self::Vsqrtps { .. }
                        | Self::Vsqrtpd { .. }
                        | Self::Vcvtph2ps { .. }
                        | Self::Vcvtps2ph { .. }
                        | Self::Vcvtdq2ps { .. }
                        | Self::Vcvttps2dq { .. }
                        | Self::VmovapsReg { .. }
                        | Self::Vpclmulqdq { .. }
                        | Self::Vpalignr { .. }
                        | Self::Vpmovmskb { .. }
                        | Self::VpmovmskbYmm { .. }
                        | Self::Vmovmskps { .. }
                        | Self::Vmovmskpd { .. }
                        | Self::Vpshufd { .. }
                        | Self::Vfmadd231ps { .. }
                        | Self::Vfmadd132ps { .. }
                        | Self::Vfmadd231pd { .. }
                        | Self::Vfmadd132pd { .. }
                        | Self::Vzeroupper
                        | Self::VmovdquYmmLoad { .. }
                        | Self::VmovdquYmmStore { .. }
                        | Self::VmovupsYmmLoad { .. }
                        | Self::VmovupsYmmStore { .. }
                        | Self::VmovapsYmmReg { .. }
                        | Self::VbroadcastssYmm { .. }
                        | Self::VaddpsYmm { .. }
                        | Self::VsubpsYmm { .. }
                        | Self::VmulpsYmm { .. }
                        | Self::Vfmadd231psYmm { .. }
                        | Self::Vfmadd132psYmm { .. }
                        | Self::Vextractf128Hi { .. }
                        | Self::Vinserti128Hi { .. }
                        | Self::Vhaddps { .. }
                        | Self::VpaddwYmm { .. }
                        | Self::VpsubwYmm { .. }
                        | Self::VpmaddubswYmm { .. }
                        | Self::Vcvtph2psYmm { .. }
                        | Self::Vcvtps2phYmm { .. }
                        | Self::VpmaddwdYmm { .. }
                        | Self::VpadddYmm { .. }
                        | Self::VpsubdYmm { .. }
                        | Self::VpmulldYmm { .. }
                        | Self::VpackssdwYmm { .. }
                        | Self::VpackuswbYmm { .. }
                        | Self::VpermqYmm { .. }
                        | Self::VpsrawImmYmm { .. }
                        | Self::VpsradImmYmm { .. }
                        | Self::VpsrldImmYmm { .. }
                        | Self::VpminsdYmm { .. }
                        | Self::VpmaxsdYmm { .. }
                        | Self::VpermdYmm { .. }
                        | Self::VpalignrYmm { .. }
                        | Self::Vperm2i128Ymm { .. }
                        | Self::VpminswYmm { .. }
                        | Self::VpmaxswYmm { .. }
                        | Self::VpminuwYmm { .. }
                        | Self::VpmaxuwYmm { .. }
                        | Self::VpminudYmm { .. }
                        | Self::VpmaxudYmm { .. }
                        | Self::VpsadbwYmm { .. }
                        | Self::VpabsbYmm { .. }
                        | Self::VpabswYmm { .. }
                        | Self::VpabsdYmm { .. }
                        | Self::VpcmpgtwYmm { .. }
                        | Self::VpmovzxbwYmm { .. }
                        | Self::VpmovsxwdYmm { .. }
                        | Self::VpmovzxbdYmm { .. }
                        | Self::VpaddbYmm { .. }
                        | Self::VpsubbYmm { .. }
                        | Self::VpaddsbYmm { .. }
                        | Self::VpadduswYmm { .. }
                        | Self::VpsubuswYmm { .. }
                        | Self::VpaddqYmm { .. }
                        | Self::VpsubqYmm { .. }
                        | Self::VpcmpeqqYmm { .. }
                        | Self::VpcmpgtqYmm { .. }
                        | Self::VpsubsbYmm { .. }
                        | Self::VpminsbYmm { .. }
                        | Self::VpmaxsbYmm { .. }
                        | Self::VpaddusbYmm { .. }
                        | Self::VpsubusbYmm { .. }
                        | Self::VpaddswYmm { .. }
                        | Self::VpsubswYmm { .. }
                        | Self::VpxorYmm { .. }
                        | Self::VpandYmm { .. }
                        | Self::VporYmm { .. }
                        | Self::VpminubYmm { .. }
                        | Self::VpshufbYmm { .. }
                        | Self::VpmaxubYmm { .. }
                        | Self::VpcmpeqbYmm { .. }
                        | Self::VpunpcklwdYmm { .. }
                        | Self::VpunpckhwdYmm { .. }
                        | Self::VpunpckldqYmm { .. }
                        | Self::VpunpckhdqYmm { .. }
                        | Self::VpunpcklqdqYmm { .. }
                        | Self::VpunpckhqdqYmm { .. }
                        | Self::VpunpcklbwYmm { .. }
                        | Self::VpunpckhbwYmm { .. }
                        | Self::VpsrlwImmYmm { .. }
                        | Self::VpsllwImmYmm { .. }
                        | Self::VpmullwYmm { .. }
                        | Self::VpmulhwYmm { .. }
                        | Self::VpmulhrswYmm { .. }
                        | Self::VpcmpeqwYmm { .. }
                        | Self::VpblenddYmm { .. }
                        | Self::VpbroadcastbYmmXmm { .. }
                        | Self::VpbroadcastwYmmXmm { .. }
                        | Self::VpbroadcastdYmmXmm { .. }
                        | Self::VpbroadcastqYmmXmm { .. }
                        | Self::VpbroadcastqYmmLoad { .. }
                        | Self::Vbroadcasti128Load { .. }
                        | Self::VminpsYmm { .. }
                        | Self::VmaxpsYmm { .. }
                        | Self::VcmppsYmm { .. }
                        | Self::VpsignbYmm { .. }
                        | Self::VpcmpgtbYmm { .. }
                        | Self::EvexVpdpbusdYmm { .. }
                        | Self::VpdpbusdYmm { .. }
                        | Self::VpandnYmm { .. }
                        | Self::VpcmpeqdYmm { .. }
                        | Self::VpslldImmYmm { .. }
                        | Self::Vcvtdq2psYmm { .. }
                        | Self::Vcvttps2dqYmm { .. }
                        | Self::VpgatherddYmm { .. }
                        | Self::VgatherdpsYmm { .. } => return None,
                    };
                if register_field >= 16 || operand_field >= 16 {
                    return None;
                }
                let mut instruction_bytes = [0_u8; 15];
                let mut encoded_byte_count: usize = 0;
                instruction_bytes[encoded_byte_count] = prefix;
                encoded_byte_count += 1;
                let wide = matches!(self, Self::MoveQuadFromGpr { .. });
                let rex = 0x40 | ((wide as u8) << 3) | ((register_field >> 3) << 2) | (operand_field >> 3);
                if rex != 0x40 {
                    instruction_bytes[encoded_byte_count] = rex;
                    encoded_byte_count += 1;
                }
                let operand_low = operand_field & 7;
                // In memory operands RSP/R12 need a SIB and RBP/R13 need a displacement.
                let mode = if register_operand {
                    3
                } else if operand_low == 5 {
                    1
                } else {
                    0
                };
                instruction_bytes[encoded_byte_count] = 0x0f;
                instruction_bytes[encoded_byte_count + 1] = opcode;
                instruction_bytes[encoded_byte_count + 2] =
                    (mode << 6) | ((register_field & 7) << 3) | operand_low;
                encoded_byte_count += 3;
                if !register_operand {
                    match operand_low {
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
                if let Some(immediate_byte) = immediate {
                    instruction_bytes[encoded_byte_count] = immediate_byte;
                    encoded_byte_count += 1;
                }
                Some((instruction_bytes, encoded_byte_count as u8))
            }

            fn decode_sse_float_unprefixed(opcode: u8, destination_xmm: u8, source_xmm: u8) -> Option<Self> {
                match opcode {
                    $($flt_opcode => Some(Self::$flt_variant {
                        destination_xmm,
                        source_xmm,
                    }),)+
                    _ => None,
                }
            }

            fn decode_sse_0f38(opcode_three: u8, destination_xmm: u8, source_xmm: u8) -> Option<Self> {
                match opcode_three {
                    $($ext38_opcode => Some(Self::$ext38_variant {
                        destination_xmm,
                        source_xmm,
                    }),)+
                    _ => None,
                }
            }

            fn decode_sse_shuffle(
                prefix: u8,
                destination_xmm: u8,
                source_xmm: u8,
                control: u8,
            ) -> Option<Self> {
                match prefix {
                    $($shuf_prefix => Some(Self::$shuf_variant {
                        destination_xmm,
                        source_xmm,
                        control,
                    }),)+
                    _ => None,
                }
            }

            fn decode_sse_66_register(
                opcode: u8,
                register_field: u8,
                operand_field: u8,
                rest: &[u8],
            ) -> Option<(Self, &[u8])> {
                match opcode {
                    $($reg66_opcode => Some((
                        Self::$reg66_variant {
                            destination_xmm: register_field,
                            source_xmm: operand_field,
                        },
                        rest,
                    )),)+
                    $($shift_opcode if register_field == $shift_ext => {
                        let (&count, tail) = rest.split_first()?;
                        (count < $shift_limit).then_some((
                            Self::$shift_variant {
                                xmm: operand_field,
                                count,
                            },
                            tail,
                        ))
                    })+
                    0xf1 => Some((
                        Self::ShiftLeftWordsUniform {
                            destination_xmm: register_field,
                            count_xmm: operand_field,
                        },
                        rest,
                    )),
                    0x7e => Some((
                        Self::MoveDwordToGpr {
                            destination_gpr: operand_field,
                            source_xmm: register_field,
                        },
                        rest,
                    )),
                    0xd7 => Some((
                        Self::MoveMaskBytes {
                            destination_gpr: register_field,
                            source_xmm: operand_field,
                        },
                        rest,
                    )),
                    0xc5 => {
                        let (&lane, tail) = rest.split_first()?;
                        (lane < 8).then_some((
                            Self::ExtractWord {
                                destination_gpr: register_field,
                                source_xmm: operand_field,
                                lane,
                            },
                            tail,
                        ))
                    }
                    0xc4 => {
                        let (&lane, tail) = rest.split_first()?;
                        (lane < 8).then_some((
                            Self::InsertWord {
                                destination_xmm: register_field,
                                source_gpr: operand_field,
                                lane,
                            },
                            tail,
                        ))
                    }
                    _ => None,
                }
            }

            fn decode_sse_memory(prefix: u8, opcode: u8, register_field: u8, base: u8) -> Option<Self> {
                match (prefix, opcode) {
                    $(($ml_prefix, $ml_opcode) => Some(Self::$ml_variant { $ml_reg: register_field, base }),)+
                    $(($ms_prefix, $ms_opcode) => Some(Self::$ms_variant { base, $ms_reg: register_field }),)+
                    _ => None,
                }
            }
        }
    };
}

const fn encode_unprefixed_0f(
    opcode: u8,
    destination_xmm: u8,
    source_xmm: u8,
) -> Option<([u8; 15], u8)> {
    if destination_xmm >= 16 || source_xmm >= 16 {
        return None;
    }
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
    Some((instruction_bytes, encoded_byte_count as u8))
}

const fn encode_prefixed_0f38(
    opcode_three: u8,
    destination_xmm: u8,
    source_xmm: u8,
) -> Option<([u8; 15], u8)> {
    if destination_xmm >= 16 || source_xmm >= 16 {
        return None;
    }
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
    instruction_bytes[encoded_byte_count + 2] = opcode_three;
    instruction_bytes[encoded_byte_count + 3] =
        0xc0 | ((destination_xmm & 7) << 3) | (source_xmm & 7);
    encoded_byte_count += 4;
    Some((instruction_bytes, encoded_byte_count as u8))
}

define_sse_tables! {
    float_unprefixed {
        AddFloat32 => 0x58,
        MulFloat32 => 0x59,
        SubFloat32 => 0x5c,
    }
    escape_0f38 {
        AbsWordsSigned => 0x1d,
        AbsDoublewordsSigned => 0x1e,
        SignExtendWordsToDoublewords => 0x23,
        ZeroExtendBytesToWords => 0x30,
        ZeroExtendBytesToDoublewords => 0x31,
        MulHighRoundScaleWords => 0x0b,
        MulLowDoublewords => 0x40,
        CompareEqualQuadwords => 0x29,
        CompareGreaterQuadwordsSigned => 0x37,
        MinBytesSigned => 0x38,
        MinDoublewordsSigned => 0x39,
        MinWordsUnsigned => 0x3a,
        MinDoublewordsUnsigned => 0x3b,
        MaxBytesSigned => 0x3c,
        MaxDoublewordsSigned => 0x3d,
        MaxWordsUnsigned => 0x3e,
        MaxDoublewordsUnsigned => 0x3f,
    }
    reg_66_0f {
        AddWords => 0xfd,
        SubWords => 0xf9,
        MulLowWords => 0xd5,
        MulHighWords => 0xe5,
        CompareEqualWords => 0x75,
        AddBytes => 0xfc,
        AddDoublewords => 0xfe,
        SubDoublewords => 0xfa,
        AddQuadwords => 0xd4,
        SubQuadwords => 0xfb,
        MinWordsSigned => 0xea,
        MaxWordsSigned => 0xee,
        AddBytesUnsignedSaturating => 0xdc,
        SubBytesUnsignedSaturating => 0xd8,
        AddBytesSignedSaturating => 0xec,
        SubBytesSignedSaturating => 0xe8,
        AddWordsSignedSaturating => 0xed,
        SubWordsSignedSaturating => 0xe9,
        AddWordsUnsignedSaturating => 0xdd,
        SubWordsUnsignedSaturating => 0xd9,
        AvgBytesUnsigned => 0xe0,
        AvgWordsUnsigned => 0xe3,
        MulHighWordsUnsigned => 0xe4,
        MulAddWordsSigned => 0xf5,
        CompareGreaterWordsSigned => 0x65,
        CompareEqualBytes => 0x74,
        CompareGreaterBytesSigned => 0x64,
        SubBytes => 0xf8,
        MinBytesUnsigned => 0xda,
        MaxBytesUnsigned => 0xde,
        CompareEqualDoublewords => 0x76,
        CompareGreaterDoublewordsSigned => 0x66,
        BitwiseAndPacked => 0xdb,
        BitwiseAndNotPacked => 0xdf,
        BitwiseOrPacked => 0xeb,
        UnpackLowBytes => 0x60,
        UnpackLowWords => 0x61,
        UnpackHighWords => 0x69,
        UnpackLowDoublewords => 0x62,
        UnpackHighDoublewords => 0x6a,
        UnpackLowQuadwords => 0x6c,
        UnpackHighQuadwords => 0x6d,
        XorPacked => 0xef,
        PackUnsignedSaturatingWordsToBytes => 0x67,
        SadUnsignedBytes => 0xf6,
        CopyPacked => 0x6f,
    }
    shifts {
        ShiftRightArithmeticWords => (0x71, 4, 16),
        ShiftLeftWords => (0x71, 6, 16),
        ShiftRightLogicalWords => (0x71, 2, 16),
        ShiftLeftQuadwords => (0x73, 6, 64),
        ShiftRightLogicalQuadwords => (0x73, 2, 64),
        ShiftLeftDoublewords => (0x72, 6, 32),
        ShiftRightArithmeticDoublewords => (0x72, 4, 32),
        ShiftRightLogicalDoublewords => (0x72, 2, 32),
    }
    shuffles {
        ShuffleLowWords => 0xf2,
        ShuffleHighWords => 0xf3,
        ShuffleDoublewords => 0x66,
    }
    memory_load {
        LoadUnaligned(destination_xmm) => (0xf3, 0x6f),
        LoadQuad(destination_xmm) => (0xf3, 0x7e),
        LoadDword(destination_xmm) => (0x66, 0x6e),
    }
    memory_store {
        StoreUnaligned(source_xmm) => (0xf3, 0x7f),
        StoreQuad(source_xmm) => (0x66, 0xd6),
        StoreDword(source_xmm) => (0x66, 0x7e),
    }
}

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
            let [
                byte_zero,
                byte_one,
                byte_two,
                byte_three,
                byte_four,
                byte_five,
                byte_six,
                byte_seven,
            ] = immediate.to_le_bytes();
            let instruction_bytes = [
                0x48 | (destination_gpr >> 3),
                0xb8 | (destination_gpr & 7),
                byte_zero,
                byte_one,
                byte_two,
                byte_three,
                byte_four,
                byte_five,
                byte_six,
                byte_seven,
                0,
                0,
                0,
                0,
                0,
            ];
            return Some((instruction_bytes, 10));
        }
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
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
            Self::BroadcastGprZmm { .. }
            | Self::BinaryZmm { .. }
            | Self::CompareZmmToMask { .. }
            | Self::MaskToZmm { .. }
            | Self::UnaryZmm { .. }
            | Self::ShiftZmm { .. }
            | Self::InsertI64x4 { .. }
            | Self::ExtractI64x4 { .. }
            | Self::LoadIntegerZmm { .. }
            | Self::StoreIntegerZmm { .. }
            | Self::Vpternlogd { .. }
            | Self::Vfmadd231psZmm { .. }
            | Self::VpdpbusdZmm { .. }
            | Self::VaddpsZmm { .. }
            | Self::VmulpsZmm { .. }
            | Self::VmovupsZmm { .. }
            | Self::VmovupsLoadZmm { .. }
            | Self::VmovupsStoreZmm { .. }
            | Self::Crypto(_)
            | Self::LoadUnaligned { .. }
            | Self::StoreUnaligned { .. }
            | Self::LoadQuad { .. }
            | Self::StoreQuad { .. }
            | Self::LoadDword { .. }
            | Self::StoreDword { .. }
            | Self::AddWords { .. }
            | Self::SubWords { .. }
            | Self::MulLowWords { .. }
            | Self::MulHighWords { .. }
            | Self::MulHighRoundScaleWords { .. }
            | Self::CompareEqualWords { .. }
            | Self::AddBytes { .. }
            | Self::AddDoublewords { .. }
            | Self::SubDoublewords { .. }
            | Self::MulLowDoublewords { .. }
            | Self::AddQuadwords { .. }
            | Self::SubQuadwords { .. }
            | Self::MinWordsSigned { .. }
            | Self::MaxWordsSigned { .. }
            | Self::AddBytesUnsignedSaturating { .. }
            | Self::SubBytesUnsignedSaturating { .. }
            | Self::AddBytesSignedSaturating { .. }
            | Self::SubBytesSignedSaturating { .. }
            | Self::AddWordsSignedSaturating { .. }
            | Self::SubWordsSignedSaturating { .. }
            | Self::AddWordsUnsignedSaturating { .. }
            | Self::SubWordsUnsignedSaturating { .. }
            | Self::MinBytesSigned { .. }
            | Self::MaxBytesSigned { .. }
            | Self::MinWordsUnsigned { .. }
            | Self::MaxWordsUnsigned { .. }
            | Self::MinDoublewordsSigned { .. }
            | Self::MaxDoublewordsSigned { .. }
            | Self::MinDoublewordsUnsigned { .. }
            | Self::MaxDoublewordsUnsigned { .. }
            | Self::AvgBytesUnsigned { .. }
            | Self::AvgWordsUnsigned { .. }
            | Self::MulHighWordsUnsigned { .. }
            | Self::MulAddWordsSigned { .. }
            | Self::CompareEqualQuadwords { .. }
            | Self::CompareGreaterQuadwordsSigned { .. }
            | Self::CompareGreaterWordsSigned { .. }
            | Self::CompareEqualBytes { .. }
            | Self::CompareGreaterBytesSigned { .. }
            | Self::SubBytes { .. }
            | Self::MinBytesUnsigned { .. }
            | Self::MaxBytesUnsigned { .. }
            | Self::CompareEqualDoublewords { .. }
            | Self::CompareGreaterDoublewordsSigned { .. }
            | Self::MoveMaskBytes { .. }
            | Self::StoreDwordFromGpr { .. }
            | Self::BitwiseAndPacked { .. }
            | Self::BitwiseAndNotPacked { .. }
            | Self::BitwiseOrPacked { .. }
            | Self::AbsWordsSigned { .. }
            | Self::UnpackLowBytes { .. }
            | Self::UnpackLowWords { .. }
            | Self::UnpackHighWords { .. }
            | Self::UnpackLowDoublewords { .. }
            | Self::UnpackHighDoublewords { .. }
            | Self::UnpackLowQuadwords { .. }
            | Self::UnpackHighQuadwords { .. }
            | Self::XorPacked { .. }
            | Self::PackUnsignedSaturatingWordsToBytes { .. }
            | Self::ShiftRightArithmeticWords { .. }
            | Self::ShiftLeftWords { .. }
            | Self::ShiftLeftWordsUniform { .. }
            | Self::SadUnsignedBytes { .. }
            | Self::AbsDoublewordsSigned { .. }
            | Self::SignExtendWordsToDoublewords { .. }
            | Self::ZeroExtendBytesToWords { .. }
            | Self::ZeroExtendBytesToDoublewords { .. }
            | Self::AddFloat32 { .. }
            | Self::SubFloat32 { .. }
            | Self::MulFloat32 { .. }
            | Self::MoveDwordToGpr { .. }
            | Self::MoveQuadFromGpr { .. }
            | Self::CopyPacked { .. }
            | Self::CopyLowQuadZeroExtend { .. }
            | Self::ShuffleLowWords { .. }
            | Self::ShuffleHighWords { .. }
            | Self::ShuffleDoublewords { .. }
            | Self::ShiftRightLogicalWords { .. }
            | Self::ShiftLeftQuadwords { .. }
            | Self::ShiftRightLogicalQuadwords { .. }
            | Self::ShiftLeftDoublewords { .. }
            | Self::ShiftRightArithmeticDoublewords { .. }
            | Self::ShiftRightLogicalDoublewords { .. }
            | Self::ExtractWord { .. }
            | Self::InsertWord { .. }
            | Self::VmovdquLoad { .. }
            | Self::VmovdquStore { .. }
            | Self::VmovntdqStore { .. }
            | Self::VmovntpsYmmStore { .. }
            | Self::VmovqLoad { .. }
            | Self::VmovqStore { .. }
            | Self::VmovdLoad { .. }
            | Self::VmovdStore { .. }
            | Self::VmovqFromGpr { .. }
            | Self::VmovqToGpr { .. }
            | Self::Vpextrq { .. }
            | Self::Vpinsrq { .. }
            | Self::Vpxor { .. }
            | Self::Vpaddw { .. }
            | Self::Vpsubw { .. }
            | Self::VpsllwUniform { .. }
            | Self::Vpmullw { .. }
            | Self::Vpmaddubsw { .. }
            | Self::Vpmulhw { .. }
            | Self::Vpmulhrsw { .. }
            | Self::Vpcmpeqw { .. }
            | Self::Vpaddb { .. }
            | Self::Vpaddd { .. }
            | Self::Vpaddq { .. }
            | Self::Vpsubq { .. }
            | Self::Vpminsw { .. }
            | Self::Vpmaxsw { .. }
            | Self::Vpaddusb { .. }
            | Self::Vpsubusb { .. }
            | Self::Vpaddsb { .. }
            | Self::Vpsubsb { .. }
            | Self::Vpaddsw { .. }
            | Self::Vpsubsw { .. }
            | Self::Vpaddusw { .. }
            | Self::Vpsubusw { .. }
            | Self::Vpminsb { .. }
            | Self::Vpmaxsb { .. }
            | Self::Vpminuw { .. }
            | Self::Vpmaxuw { .. }
            | Self::Vpminsd { .. }
            | Self::Vpmaxsd { .. }
            | Self::Vpminud { .. }
            | Self::Vpmaxud { .. }
            | Self::Vpavgb { .. }
            | Self::Vpavgw { .. }
            | Self::Vpmulhuw { .. }
            | Self::Vpcmpeqq { .. }
            | Self::Vpcmpgtq { .. }
            | Self::Vpcmpgtw { .. }
            | Self::Vpshufb { .. }
            | Self::Vpcmpeqb { .. }
            | Self::Vpcmpgtb { .. }
            | Self::Vpsubb { .. }
            | Self::Vpminub { .. }
            | Self::Vpmaxub { .. }
            | Self::Vpcmpeqd { .. }
            | Self::Vpcmpgtd { .. }
            | Self::Vpand { .. }
            | Self::Vpandn { .. }
            | Self::Vpor { .. }
            | Self::Vpabsw { .. }
            | Self::Vpabsb { .. }
            | Self::Vpabsd { .. }
            | Self::VpsrawImm { .. }
            | Self::VpsllwImm { .. }
            | Self::VpsrlwImm { .. }
            | Self::VpsllqImm { .. }
            | Self::VpsrlqImm { .. }
            | Self::VpslldImm { .. }
            | Self::VpsradImm { .. }
            | Self::VpsrldImm { .. }
            | Self::VpslldqImm { .. }
            | Self::VpsrldqImm { .. }
            | Self::Vpextrw { .. }
            | Self::Vpinsrw { .. }
            | Self::MovabsGprImm64 { .. }
            | Self::Vpunpcklbw { .. }
            | Self::Vpunpckhbw { .. }
            | Self::Vpunpcklwd { .. }
            | Self::Vpunpckhwd { .. }
            | Self::Vpunpckldq { .. }
            | Self::Vpunpckhdq { .. }
            | Self::Vpunpcklqdq { .. }
            | Self::Vpunpckhqdq { .. }
            | Self::Vpmovsxwd { .. }
            | Self::Vpmovzxbw { .. }
            | Self::Vpmaddwd { .. }
            | Self::Vpmulld { .. }
            | Self::Vpsubd { .. }
            | Self::Vphaddd { .. }
            | Self::Vpackssdw { .. }
            | Self::Vpackuswb { .. }
            | Self::Vaddps { .. }
            | Self::Vsubps { .. }
            | Self::Vmulps { .. }
            | Self::Vdivps { .. }
            | Self::Vaddpd { .. }
            | Self::Vsubpd { .. }
            | Self::Vmulpd { .. }
            | Self::Vdivpd { .. }
            | Self::Vminps { .. }
            | Self::Vmaxps { .. }
            | Self::Vminpd { .. }
            | Self::Vmaxpd { .. }
            | Self::Vcmpps { .. }
            | Self::Vcmppd { .. }
            | Self::Vsqrtps { .. }
            | Self::Vsqrtpd { .. }
            | Self::Vcvtph2ps { .. }
            | Self::Vcvtps2ph { .. }
            | Self::Vcvtdq2ps { .. }
            | Self::Vcvttps2dq { .. }
            | Self::VmovapsReg { .. }
            | Self::Vpclmulqdq { .. }
            | Self::Vpalignr { .. }
            | Self::Vpmovmskb { .. }
            | Self::VpmovmskbYmm { .. }
            | Self::Vmovmskps { .. }
            | Self::Vmovmskpd { .. }
            | Self::Vpshufd { .. }
            | Self::Vfmadd231ps { .. }
            | Self::Vfmadd132ps { .. }
            | Self::Vfmadd231pd { .. }
            | Self::Vfmadd132pd { .. }
            | Self::Vzeroupper
            | Self::VmovdquYmmLoad { .. }
            | Self::VmovdquYmmStore { .. }
            | Self::VmovupsYmmLoad { .. }
            | Self::VmovupsYmmStore { .. }
            | Self::VmovapsYmmReg { .. }
            | Self::VbroadcastssYmm { .. }
            | Self::VaddpsYmm { .. }
            | Self::VsubpsYmm { .. }
            | Self::VmulpsYmm { .. }
            | Self::Vfmadd231psYmm { .. }
            | Self::Vfmadd132psYmm { .. }
            | Self::Vextractf128Hi { .. }
            | Self::Vinserti128Hi { .. }
            | Self::Vhaddps { .. }
            | Self::VpaddwYmm { .. }
            | Self::VpsubwYmm { .. }
            | Self::VpmaddubswYmm { .. }
            | Self::Vcvtph2psYmm { .. }
            | Self::Vcvtps2phYmm { .. }
            | Self::VpmaddwdYmm { .. }
            | Self::VpadddYmm { .. }
            | Self::VpsubdYmm { .. }
            | Self::VpmulldYmm { .. }
            | Self::VpackssdwYmm { .. }
            | Self::VpackuswbYmm { .. }
            | Self::VpermqYmm { .. }
            | Self::VpsrawImmYmm { .. }
            | Self::VpsradImmYmm { .. }
            | Self::VpsrldImmYmm { .. }
            | Self::VpminsdYmm { .. }
            | Self::VpmaxsdYmm { .. }
            | Self::VpermdYmm { .. }
            | Self::VpalignrYmm { .. }
            | Self::Vperm2i128Ymm { .. }
            | Self::VpminswYmm { .. }
            | Self::VpmaxswYmm { .. }
            | Self::VpminuwYmm { .. }
            | Self::VpmaxuwYmm { .. }
            | Self::VpminudYmm { .. }
            | Self::VpmaxudYmm { .. }
            | Self::VpsadbwYmm { .. }
            | Self::VpabsbYmm { .. }
            | Self::VpabswYmm { .. }
            | Self::VpabsdYmm { .. }
            | Self::VpcmpgtwYmm { .. }
            | Self::VpmovzxbwYmm { .. }
            | Self::VpmovsxwdYmm { .. }
            | Self::VpmovzxbdYmm { .. }
            | Self::VpaddbYmm { .. }
            | Self::VpsubbYmm { .. }
            | Self::VpaddsbYmm { .. }
            | Self::VpadduswYmm { .. }
            | Self::VpsubuswYmm { .. }
            | Self::VpaddqYmm { .. }
            | Self::VpsubqYmm { .. }
            | Self::VpcmpeqqYmm { .. }
            | Self::VpcmpgtqYmm { .. }
            | Self::VpsubsbYmm { .. }
            | Self::VpminsbYmm { .. }
            | Self::VpmaxsbYmm { .. }
            | Self::VpaddusbYmm { .. }
            | Self::VpsubusbYmm { .. }
            | Self::VpaddswYmm { .. }
            | Self::VpsubswYmm { .. }
            | Self::VpxorYmm { .. }
            | Self::VpandYmm { .. }
            | Self::VporYmm { .. }
            | Self::VpminubYmm { .. }
            | Self::VpshufbYmm { .. }
            | Self::VpmaxubYmm { .. }
            | Self::VpcmpeqbYmm { .. }
            | Self::VpunpcklwdYmm { .. }
            | Self::VpunpckhwdYmm { .. }
            | Self::VpunpckldqYmm { .. }
            | Self::VpunpckhdqYmm { .. }
            | Self::VpunpcklqdqYmm { .. }
            | Self::VpunpckhqdqYmm { .. }
            | Self::VpunpcklbwYmm { .. }
            | Self::VpunpckhbwYmm { .. }
            | Self::VpsrlwImmYmm { .. }
            | Self::VpsllwImmYmm { .. }
            | Self::VpmullwYmm { .. }
            | Self::VpmulhwYmm { .. }
            | Self::VpmulhrswYmm { .. }
            | Self::VpcmpeqwYmm { .. }
            | Self::VpblenddYmm { .. }
            | Self::VpbroadcastbYmmXmm { .. }
            | Self::VpbroadcastwYmmXmm { .. }
            | Self::VpbroadcastdYmmXmm { .. }
            | Self::VpbroadcastqYmmXmm { .. }
            | Self::VpbroadcastqYmmLoad { .. }
            | Self::Vbroadcasti128Load { .. }
            | Self::VminpsYmm { .. }
            | Self::VmaxpsYmm { .. }
            | Self::VcmppsYmm { .. }
            | Self::VpsignbYmm { .. }
            | Self::VpcmpgtbYmm { .. }
            | Self::EvexVpdpbusdYmm { .. }
            | Self::VpdpbusdYmm { .. }
            | Self::VpandnYmm { .. }
            | Self::VpcmpeqdYmm { .. }
            | Self::VpslldImmYmm { .. }
            | Self::Vcvtdq2psYmm { .. }
            | Self::Vcvttps2dqYmm { .. } => {}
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
            let base_low = base & 7;
            let mode = if base_low == 5 { 1_u8 } else { 0_u8 };
            instruction_bytes[encoded_byte_count] = 0x89;
            instruction_bytes[encoded_byte_count + 1] =
                (mode << 6) | ((source_gpr & 7) << 3) | base_low;
            encoded_byte_count += 2;
            match base_low {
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
        self.encode_sse_fixed()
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
                let (immediate_bytes, tail) = imm.split_at_checked(8)?;
                let immediate = u64::from_le_bytes(immediate_bytes.try_into().ok()?);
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
            if let [0x0f, opcode, modrm, tail @ ..] = rest
                && (modrm >> 6) == 3
                && let Some(instruction) = Self::decode_sse_float_unprefixed(
                    *opcode,
                    reg_high | ((modrm >> 3) & 7),
                    rm_high | (modrm & 7),
                )
            {
                return Some((instruction, tail));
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
            let base_low = base & 7;
            if mode != u8::from(base_low == 5) {
                return None;
            }
            let tail = match base_low {
                4 => {
                    let (&sib, tail) = after_modrm.split_first()?;
                    if sib != 0x24 {
                        return None;
                    }
                    tail
                }
                5 => {
                    let (&displacement, tail) = after_modrm.split_first()?;
                    if displacement != 0 {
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
        if let [0x0f, 0x38, opcode_three, modrm, rest @ ..] = bytes {
            if prefix == 0x66 && (modrm >> 6) == 3 {
                let instruction = Self::decode_sse_0f38(
                    *opcode_three,
                    reg_high | ((modrm >> 3) & 7),
                    rm_high | (modrm & 7),
                )?;
                return Some((instruction, rest));
            }
            return None;
        }
        let [0x0f, opcode, modrm, rest @ ..] = bytes else {
            return None;
        };
        let register_field = reg_high | ((modrm >> 3) & 7);
        let operand_field = rm_high | (modrm & 7);
        if modrm >> 6 == 3 && *opcode == 0x70 {
            let (&control, tail) = rest.split_first()?;
            return Some((
                Self::decode_sse_shuffle(prefix, register_field, operand_field, control)?,
                tail,
            ));
        }
        if (prefix, *opcode, modrm >> 6) == (0xf3, 0x7e, 3) {
            return Some((
                Self::CopyLowQuadZeroExtend {
                    destination_xmm: register_field,
                    source_xmm: operand_field,
                },
                rest,
            ));
        }
        if (prefix, modrm >> 6) == (0x66, 3) {
            return Self::decode_sse_66_register(*opcode, register_field, operand_field, rest);
        }
        let rest = match (modrm >> 6, operand_field & 7, rest) {
            (0, 4, [0x24, tail @ ..]) | (1, 5, [0, tail @ ..]) => tail,
            (0, 0..=3 | 6..=7, tail) => tail,
            _ => return None,
        };
        let instruction = Self::decode_sse_memory(prefix, *opcode, register_field, operand_field)?;
        Some((instruction, rest))
    }
}
