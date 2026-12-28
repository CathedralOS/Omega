// Paired encoder and canonical decoder tables in `packed_integer` for 128-bit
// and 256-bit VEX (AVX/AVX2/FMA/F16C/VSIB gather) instructions.

use super::Instruction;

#[derive(Clone, Copy)]
pub(super) struct VexSpec {
    map: u8,        // Opcode escape map: 1 = 0F, 2 = 0F38, 3 = 0F3A.
    pp: u8,         // Implied mandatory prefix: 0 = none, 1 = 66, 2 = F3, 3 = F2.
    wide_bit: bool, // VEX.W bit; forces 3-byte VEX when true.
    is_256: bool,   // VEX.L bit (false = 128-bit XMM, true = 256-bit YMM).
    vvvv: u8,       // Non-destructive source register (0..16; 0 when unused).
    opcode: u8,
    register_field: u8, // ModRM.reg field (0..16), or opcode extension for shifts.
    operand_field: u8,  // ModRM.rm register or memory base GPR (0..16).
    memory_displacement: Option<i32>, // `None` for register-register (`mod=3`); `Some(displacement)` for `[base + displacement]`.
    immediate_byte: Option<u8>, // Trailing immediate byte (shuffle control, shift count, lane, or predicate).
}

macro_rules! define_vex_tables {
    (
        binary_128 { $($bin128_variant:ident { $b128_reg:ident, $b128_vvvv:ident, $b128_rm:ident } => ($b128_map:literal, $b128_pp:literal, $b128_wide:literal, $b128_opcode:literal)),+ $(,)? }
        binary_256 { $($bin256_variant:ident { $b256_reg:ident, $b256_vvvv:ident, $b256_rm:ident } => ($b256_map:literal, $b256_pp:literal, $b256_wide:literal, $b256_opcode:literal)),+ $(,)? }
        unary_128 { $($un128_variant:ident { $u128_reg:ident, $u128_rm:ident } => ($u128_map:literal, $u128_pp:literal, $u128_wide:literal, $u128_opcode:literal)),+ $(,)? }
        unary_256 { $($un256_variant:ident { $u256_reg:ident, $u256_rm:ident } => ($u256_map:literal, $u256_pp:literal, $u256_wide:literal, $u256_opcode:literal)),+ $(,)? }
        shift_128 { $($sh128_variant:ident { $s128_vvvv:ident, $s128_rm:ident, $s128_count:ident } => ($s128_opcode:literal, $s128_ext:literal, $s128_limit:literal)),+ $(,)? }
        shift_256 { $($sh256_variant:ident { $s256_vvvv:ident, $s256_rm:ident, $s256_count:ident } => ($s256_opcode:literal, $s256_ext:literal, $s256_limit:literal)),+ $(,)? }
        imm_binary_128 { $($ib128_variant:ident { $ib128_reg:ident, $ib128_vvvv:ident, $ib128_rm:ident, $ib128_imm:ident } => ($ib128_map:literal, $ib128_pp:literal, $ib128_wide:literal, $ib128_opcode:literal, $ib128_limit:literal)),+ $(,)? }
        imm_binary_256 { $($ib256_variant:ident { $ib256_reg:ident, $ib256_vvvv:ident, $ib256_rm:ident, $ib256_imm:ident } => ($ib256_map:literal, $ib256_pp:literal, $ib256_wide:literal, $ib256_opcode:literal, $ib256_limit:literal)),+ $(,)? }
        imm_unary_128 { $($iu128_variant:ident { $iu128_reg:ident, $iu128_rm:ident, $iu128_imm:ident } => ($iu128_map:literal, $iu128_pp:literal, $iu128_wide:literal, $iu128_opcode:literal, $iu128_limit:literal)),+ $(,)? }
        imm_unary_256 { $($iu256_variant:ident { $iu256_reg:ident, $iu256_rm:ident, $iu256_imm:ident } => ($iu256_map:literal, $iu256_pp:literal, $iu256_wide:literal, $iu256_opcode:literal, $iu256_limit:literal)),+ $(,)? }
        fixed_imm_128 { un $f128_variant:ident { $f128_reg:ident, $f128_rm:ident } => ($f128_map:literal, $f128_pp:literal, $f128_wide:literal, $f128_opcode:literal, $f128_imm:literal) $(,)? }
        fixed_imm_256 {
            un $f256u_a:ident { $f256u_a_reg:ident, $f256u_a_rm:ident } => ($f256u_a_map:literal, $f256u_a_pp:literal, $f256u_a_wide:literal, $f256u_a_opcode:literal, $f256u_a_imm:literal),
            un $f256u_b:ident { $f256u_b_reg:ident, $f256u_b_rm:ident } => ($f256u_b_map:literal, $f256u_b_pp:literal, $f256u_b_wide:literal, $f256u_b_opcode:literal, $f256u_b_imm:literal),
            bin $f256b:ident { $f256b_reg:ident, $f256b_vvvv:ident, $f256b_rm:ident } => ($f256b_map:literal, $f256b_pp:literal, $f256b_wide:literal, $f256b_opcode:literal, $f256b_imm:literal) $(,)?
        }
        memory_load_128 { $($ml128_variant:ident($ml128_reg:ident) => ($ml128_map:literal, $ml128_pp:literal, $ml128_opcode:literal)),+ $(,)? }
        memory_store_128 { $($ms128_variant:ident($ms128_reg:ident) => ($ms128_map:literal, $ms128_pp:literal, $ms128_opcode:literal)),+ $(,)? }
        memory_load_256 { $($ml256_variant:ident($ml256_reg:ident) => ($ml256_map:literal, $ml256_pp:literal, $ml256_opcode:literal)),+ $(,)? }
        memory_store_256 { $($ms256_variant:ident($ms256_reg:ident) => ($ms256_map:literal, $ms256_pp:literal, $ms256_opcode:literal)),+ $(,)? }
    ) => {
        impl Instruction {
            pub(super) const fn vex_spec(self) -> Option<VexSpec> {
                // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
                #[allow(clippy::wildcard_enum_match_arm)]
                match self {
                    $(Self::$bin128_variant { $b128_reg, $b128_vvvv, $b128_rm } => Some(VexSpec {
                        map: $b128_map,
                        pp: $b128_pp,
                        wide_bit: $b128_wide,
                        is_256: false,
                        vvvv: $b128_vvvv,
                        opcode: $b128_opcode,
                        register_field: $b128_reg,
                        operand_field: $b128_rm,
                        memory_displacement: None,
                        immediate_byte: None,
                    }),)+
                    $(Self::$bin256_variant { $b256_reg, $b256_vvvv, $b256_rm } => Some(VexSpec {
                        map: $b256_map,
                        pp: $b256_pp,
                        wide_bit: $b256_wide,
                        is_256: true,
                        vvvv: $b256_vvvv,
                        opcode: $b256_opcode,
                        register_field: $b256_reg,
                        operand_field: $b256_rm,
                        memory_displacement: None,
                        immediate_byte: None,
                    }),)+
                    $(Self::$un128_variant { $u128_reg, $u128_rm } => Some(VexSpec {
                        map: $u128_map,
                        pp: $u128_pp,
                        wide_bit: $u128_wide,
                        is_256: false,
                        vvvv: 0,
                        opcode: $u128_opcode,
                        register_field: $u128_reg,
                        operand_field: $u128_rm,
                        memory_displacement: None,
                        immediate_byte: None,
                    }),)+
                    $(Self::$un256_variant { $u256_reg, $u256_rm } => Some(VexSpec {
                        map: $u256_map,
                        pp: $u256_pp,
                        wide_bit: $u256_wide,
                        is_256: true,
                        vvvv: 0,
                        opcode: $u256_opcode,
                        register_field: $u256_reg,
                        operand_field: $u256_rm,
                        memory_displacement: None,
                        immediate_byte: None,
                    }),)+
                    $(Self::$sh128_variant { $s128_vvvv, $s128_rm, $s128_count } => Some(VexSpec {
                        map: 1,
                        pp: 1,
                        wide_bit: false,
                        is_256: false,
                        vvvv: $s128_vvvv,
                        opcode: $s128_opcode,
                        register_field: $s128_ext,
                        operand_field: $s128_rm,
                        memory_displacement: None,
                        immediate_byte: Some($s128_count),
                    }),)+
                    $(Self::$sh256_variant { $s256_vvvv, $s256_rm, $s256_count } => Some(VexSpec {
                        map: 1,
                        pp: 1,
                        wide_bit: false,
                        is_256: true,
                        vvvv: $s256_vvvv,
                        opcode: $s256_opcode,
                        register_field: $s256_ext,
                        operand_field: $s256_rm,
                        memory_displacement: None,
                        immediate_byte: Some($s256_count),
                    }),)+
                    $(Self::$ib128_variant { $ib128_reg, $ib128_vvvv, $ib128_rm, $ib128_imm } => {
                        if ($ib128_imm as u16) < $ib128_limit {
                            Some(VexSpec {
                                map: $ib128_map,
                                pp: $ib128_pp,
                                wide_bit: $ib128_wide,
                                is_256: false,
                                vvvv: $ib128_vvvv,
                                opcode: $ib128_opcode,
                                register_field: $ib128_reg,
                                operand_field: $ib128_rm,
                                memory_displacement: None,
                                immediate_byte: Some($ib128_imm),
                            })
                        } else {
                            None
                        }
                    },)+
                    $(Self::$ib256_variant { $ib256_reg, $ib256_vvvv, $ib256_rm, $ib256_imm } => {
                        if ($ib256_imm as u16) < $ib256_limit {
                            Some(VexSpec {
                                map: $ib256_map,
                                pp: $ib256_pp,
                                wide_bit: $ib256_wide,
                                is_256: true,
                                vvvv: $ib256_vvvv,
                                opcode: $ib256_opcode,
                                register_field: $ib256_reg,
                                operand_field: $ib256_rm,
                                memory_displacement: None,
                                immediate_byte: Some($ib256_imm),
                            })
                        } else {
                            None
                        }
                    },)+
                    $(Self::$iu128_variant { $iu128_reg, $iu128_rm, $iu128_imm } => Some(VexSpec {
                        map: $iu128_map,
                        pp: $iu128_pp,
                        wide_bit: $iu128_wide,
                        is_256: false,
                        vvvv: 0,
                        opcode: $iu128_opcode,
                        register_field: $iu128_reg,
                        operand_field: $iu128_rm,
                        memory_displacement: None,
                        immediate_byte: Some($iu128_imm),
                    }),)+
                    $(Self::$iu256_variant { $iu256_reg, $iu256_rm, $iu256_imm } => Some(VexSpec {
                        map: $iu256_map,
                        pp: $iu256_pp,
                        wide_bit: $iu256_wide,
                        is_256: true,
                        vvvv: 0,
                        opcode: $iu256_opcode,
                        register_field: $iu256_reg,
                        operand_field: $iu256_rm,
                        memory_displacement: None,
                        immediate_byte: Some($iu256_imm),
                    }),)+
                    Self::$f128_variant { $f128_reg, $f128_rm } => Some(VexSpec {
                        map: $f128_map,
                        pp: $f128_pp,
                        wide_bit: $f128_wide,
                        is_256: false,
                        vvvv: 0,
                        opcode: $f128_opcode,
                        register_field: $f128_reg,
                        operand_field: $f128_rm,
                        memory_displacement: None,
                        immediate_byte: Some($f128_imm),
                    }),
                    Self::$f256u_a { $f256u_a_reg, $f256u_a_rm } => Some(VexSpec {
                        map: $f256u_a_map,
                        pp: $f256u_a_pp,
                        wide_bit: $f256u_a_wide,
                        is_256: true,
                        vvvv: 0,
                        opcode: $f256u_a_opcode,
                        register_field: $f256u_a_reg,
                        operand_field: $f256u_a_rm,
                        memory_displacement: None,
                        immediate_byte: Some($f256u_a_imm),
                    }),
                    Self::$f256u_b { $f256u_b_reg, $f256u_b_rm } => Some(VexSpec {
                        map: $f256u_b_map,
                        pp: $f256u_b_pp,
                        wide_bit: $f256u_b_wide,
                        is_256: true,
                        vvvv: 0,
                        opcode: $f256u_b_opcode,
                        register_field: $f256u_b_reg,
                        operand_field: $f256u_b_rm,
                        memory_displacement: None,
                        immediate_byte: Some($f256u_b_imm),
                    }),
                    Self::$f256b { $f256b_reg, $f256b_vvvv, $f256b_rm } => Some(VexSpec {
                        map: $f256b_map,
                        pp: $f256b_pp,
                        wide_bit: $f256b_wide,
                        is_256: true,
                        vvvv: $f256b_vvvv,
                        opcode: $f256b_opcode,
                        register_field: $f256b_reg,
                        operand_field: $f256b_rm,
                        memory_displacement: None,
                        immediate_byte: Some($f256b_imm),
                    }),
                    Self::Vpclmulqdq {
                        destination_xmm,
                        left_xmm,
                        right_xmm,
                        high,
                    } => Some(VexSpec {
                        map: 3,
                        pp: 1,
                        wide_bit: false,
                        is_256: false,
                        vvvv: left_xmm,
                        opcode: 0x44,
                        register_field: destination_xmm,
                        operand_field: right_xmm,
                        memory_displacement: None,
                        immediate_byte: Some(if high { 0x11 } else { 0 }),
                    }),
                    $(Self::$ml128_variant { $ml128_reg, base, disp } => Some(VexSpec {
                        map: $ml128_map,
                        pp: $ml128_pp,
                        wide_bit: false,
                        is_256: false,
                        vvvv: 0,
                        opcode: $ml128_opcode,
                        register_field: $ml128_reg,
                        operand_field: base,
                        memory_displacement: Some(disp),
                        immediate_byte: None,
                    }),)+
                    $(Self::$ms128_variant { base, disp, $ms128_reg } => Some(VexSpec {
                        map: $ms128_map,
                        pp: $ms128_pp,
                        wide_bit: false,
                        is_256: false,
                        vvvv: 0,
                        opcode: $ms128_opcode,
                        register_field: $ms128_reg,
                        operand_field: base,
                        memory_displacement: Some(disp),
                        immediate_byte: None,
                    }),)+
                    $(Self::$ml256_variant { $ml256_reg, base, disp } => Some(VexSpec {
                        map: $ml256_map,
                        pp: $ml256_pp,
                        wide_bit: false,
                        is_256: true,
                        vvvv: 0,
                        opcode: $ml256_opcode,
                        register_field: $ml256_reg,
                        operand_field: base,
                        memory_displacement: Some(disp),
                        immediate_byte: None,
                    }),)+
                    $(Self::$ms256_variant { base, disp, $ms256_reg } => Some(VexSpec {
                        map: $ms256_map,
                        pp: $ms256_pp,
                        wide_bit: false,
                        is_256: true,
                        vvvv: 0,
                        opcode: $ms256_opcode,
                        register_field: $ms256_reg,
                        operand_field: base,
                        memory_displacement: Some(disp),
                        immediate_byte: None,
                    }),)+
                    _ => None,
                }
            }

            fn decode_vex_register_128(
                map: u8,
                pp: u8,
                wide_bit: bool,
                opcode: u8,
                register_field: u8,
                vvvv: u8,
                operand_field: u8,
                after_modrm: &[u8],
            ) -> Option<(Self, &[u8])> {
                match (map, pp, wide_bit, opcode) {
                    $(($b128_map, $b128_pp, $b128_wide, $b128_opcode) => Some((
                        Self::$bin128_variant {
                            $b128_reg: register_field,
                            $b128_vvvv: vvvv,
                            $b128_rm: operand_field,
                        },
                        after_modrm,
                    )),)+
                    $(($u128_map, $u128_pp, $u128_wide, $u128_opcode) if vvvv == 0 => Some((
                        Self::$un128_variant {
                            $u128_reg: register_field,
                            $u128_rm: operand_field,
                        },
                        after_modrm,
                    )),)+
                    $((1, 1, false, $s128_opcode) if register_field == $s128_ext => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (u16::from(immediate) < $s128_limit).then_some((
                            Self::$sh128_variant {
                                $s128_vvvv: vvvv,
                                $s128_rm: operand_field,
                                $s128_count: immediate,
                            },
                            tail,
                        ))
                    },)+
                    $(($ib128_map, $ib128_pp, $ib128_wide, $ib128_opcode) => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (u16::from(immediate) < $ib128_limit).then_some((
                            Self::$ib128_variant {
                                $ib128_reg: register_field,
                                $ib128_vvvv: vvvv,
                                $ib128_rm: operand_field,
                                $ib128_imm: immediate,
                            },
                            tail,
                        ))
                    },)+
                    $(($iu128_map, $iu128_pp, $iu128_wide, $iu128_opcode) if vvvv == 0 => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (u16::from(immediate) < $iu128_limit).then_some((
                            Self::$iu128_variant {
                                $iu128_reg: register_field,
                                $iu128_rm: operand_field,
                                $iu128_imm: immediate,
                            },
                            tail,
                        ))
                    },)+
                    ($f128_map, $f128_pp, $f128_wide, $f128_opcode) if vvvv == 0 => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (immediate == $f128_imm).then_some((
                            Self::$f128_variant {
                                $f128_reg: register_field,
                                $f128_rm: operand_field,
                            },
                            tail,
                        ))
                    },
                    (3, 1, false, 0x44) => {
                        let (&halves, tail) = after_modrm.split_first()?;
                        let high = match halves {
                            0x00 => false,
                            0x11 => true,
                            _ => return None,
                        };
                        Some((
                            Self::Vpclmulqdq {
                                destination_xmm: register_field,
                                left_xmm: vvvv,
                                right_xmm: operand_field,
                                high,
                            },
                            tail,
                        ))
                    },
                    _ => None,
                }
            }

            fn decode_vex_register_256(
                map: u8,
                pp: u8,
                wide_bit: bool,
                opcode: u8,
                register_field: u8,
                vvvv: u8,
                operand_field: u8,
                after_modrm: &[u8],
            ) -> Option<(Self, &[u8])> {
                match (map, pp, wide_bit, opcode) {
                    $(($b256_map, $b256_pp, $b256_wide, $b256_opcode) => Some((
                        Self::$bin256_variant {
                            $b256_reg: register_field,
                            $b256_vvvv: vvvv,
                            $b256_rm: operand_field,
                        },
                        after_modrm,
                    )),)+
                    $(($u256_map, $u256_pp, $u256_wide, $u256_opcode) if vvvv == 0 => Some((
                        Self::$un256_variant {
                            $u256_reg: register_field,
                            $u256_rm: operand_field,
                        },
                        after_modrm,
                    )),)+
                    $((1, 1, false, $s256_opcode) if register_field == $s256_ext => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (u16::from(immediate) < $s256_limit).then_some((
                            Self::$sh256_variant {
                                $s256_vvvv: vvvv,
                                $s256_rm: operand_field,
                                $s256_count: immediate,
                            },
                            tail,
                        ))
                    },)+
                    $(($ib256_map, $ib256_pp, $ib256_wide, $ib256_opcode) => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (u16::from(immediate) < $ib256_limit).then_some((
                            Self::$ib256_variant {
                                $ib256_reg: register_field,
                                $ib256_vvvv: vvvv,
                                $ib256_rm: operand_field,
                                $ib256_imm: immediate,
                            },
                            tail,
                        ))
                    },)+
                    $(($iu256_map, $iu256_pp, $iu256_wide, $iu256_opcode) if vvvv == 0 => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (u16::from(immediate) < $iu256_limit).then_some((
                            Self::$iu256_variant {
                                $iu256_reg: register_field,
                                $iu256_rm: operand_field,
                                $iu256_imm: immediate,
                            },
                            tail,
                        ))
                    },)+
                    ($f256u_a_map, $f256u_a_pp, $f256u_a_wide, $f256u_a_opcode) if vvvv == 0 => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (immediate == $f256u_a_imm).then_some((
                            Self::$f256u_a {
                                $f256u_a_reg: register_field,
                                $f256u_a_rm: operand_field,
                            },
                            tail,
                        ))
                    },
                    ($f256u_b_map, $f256u_b_pp, $f256u_b_wide, $f256u_b_opcode) if vvvv == 0 => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (immediate == $f256u_b_imm).then_some((
                            Self::$f256u_b {
                                $f256u_b_reg: register_field,
                                $f256u_b_rm: operand_field,
                            },
                            tail,
                        ))
                    },
                    ($f256b_map, $f256b_pp, $f256b_wide, $f256b_opcode) => {
                        let (&immediate, tail) = after_modrm.split_first()?;
                        (immediate == $f256b_imm).then_some((
                            Self::$f256b {
                                $f256b_reg: register_field,
                                $f256b_vvvv: vvvv,
                                $f256b_rm: operand_field,
                            },
                            tail,
                        ))
                    },
                    _ => None,
                }
            }

            fn decode_vex_memory(
                is_256: bool,
                map: u8,
                pp: u8,
                opcode: u8,
                register_field: u8,
                base: u8,
                disp: i32,
            ) -> Option<Self> {
                match (is_256, map, pp, opcode) {
                    $((false, $ml128_map, $ml128_pp, $ml128_opcode) => Some(Self::$ml128_variant { $ml128_reg: register_field, base, disp }),)+
                    $((false, $ms128_map, $ms128_pp, $ms128_opcode) => Some(Self::$ms128_variant { base, disp, $ms128_reg: register_field }),)+
                    $((true, $ml256_map, $ml256_pp, $ml256_opcode) => Some(Self::$ml256_variant { $ml256_reg: register_field, base, disp }),)+
                    $((true, $ms256_map, $ms256_pp, $ms256_opcode) => Some(Self::$ms256_variant { base, disp, $ms256_reg: register_field }),)+
                    _ => None,
                }
            }
        }
    };
}

define_vex_tables! {
    binary_128 {
    Vpxor { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xef),
    Vpaddw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xfd),
    Vpsubw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xf9),
    VpsllwUniform { destination_xmm, source_xmm, count_xmm } => (1, 1, false, 0xf1),
    Vpmullw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xd5),
    Vpmaddubsw { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x04),
    Vpmulhw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xe5),
    Vpmulhrsw { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x0b),
    Vpcmpeqw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x75),
    Vpaddb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xfc),
    Vpaddd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xfe),
    Vpaddq { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xd4),
    Vpsubq { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xfb),
    Vpminsw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xea),
    Vpmaxsw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xee),
    Vpaddusb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xdc),
    Vpsubusb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xd8),
    Vpaddsb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xec),
    Vpsubsb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xe8),
    Vpaddsw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xed),
    Vpsubsw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xe9),
    Vpaddusw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xdd),
    Vpsubusw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xd9),
    Vpminsb { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x38),
    Vpmaxsb { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x3c),
    Vpminuw { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x3a),
    Vpmaxuw { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x3e),
    Vpminsd { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x39),
    Vpmaxsd { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x3d),
    Vpminud { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x3b),
    Vpmaxud { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x3f),
    Vpavgb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xe0),
    Vpavgw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xe3),
    Vpmulhuw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xe4),
    Vpcmpeqq { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x29),
    Vpcmpgtq { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x37),
    Vpcmpgtw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x65),
    Vpshufb { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0),
    Vpcmpeqb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x74),
    Vpcmpgtb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x64),
    Vpsubb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xf8),
    Vpminub { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xda),
    Vpmaxub { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xde),
    Vpcmpeqd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x76),
    Vpcmpgtd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x66),
    Vpand { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xdb),
    Vpandn { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xdf),
    Vpor { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xeb),
    Vpunpcklbw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x60),
    Vpunpckhbw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x68),
    Vpunpcklwd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x61),
    Vpunpckhwd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x69),
    Vpunpckldq { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x62),
    Vpunpckhdq { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x6a),
    Vpunpcklqdq { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x6c),
    Vpunpckhqdq { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x6d),
    Vpmaddwd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xf5),
    Vpsubd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0xfa),
    Vpmulld { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x40),
    Vphaddd { destination_xmm, left_xmm, right_xmm } => (2, 1, false, 0x02),
    Vpackssdw { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x6b),
    Vpackuswb { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x67),
    Vaddps { destination_xmm, left_xmm, right_xmm } => (1, 0, false, 0x58),
    Vsubps { destination_xmm, left_xmm, right_xmm } => (1, 0, false, 0x5c),
    Vmulps { destination_xmm, left_xmm, right_xmm } => (1, 0, false, 0x59),
    Vdivps { destination_xmm, left_xmm, right_xmm } => (1, 0, false, 0x5e),
    Vaddpd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x58),
    Vsubpd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x5c),
    Vmulpd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x59),
    Vdivpd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x5e),
    Vminps { destination_xmm, left_xmm, right_xmm } => (1, 0, false, 0x5d),
    Vmaxps { destination_xmm, left_xmm, right_xmm } => (1, 0, false, 0x5f),
    Vminpd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x5d),
    Vmaxpd { destination_xmm, left_xmm, right_xmm } => (1, 1, false, 0x5f),
    Vfmadd231ps { destination_xmm, a_xmm, b_xmm } => (2, 1, false, 0xb8),
    Vfmadd132ps { destination_xmm, c_xmm, b_xmm } => (2, 1, false, 0x98),
    Vfmadd231pd { destination_xmm, a_xmm, b_xmm } => (2, 1, true, 0xb8),
    Vfmadd132pd { destination_xmm, c_xmm, b_xmm } => (2, 1, true, 0x98),
    Vhaddps { destination_xmm, left_xmm, right_xmm } => (1, 3, false, 0x7c),
    }
    binary_256 {
    VaddpsYmm { destination_ymm, left_ymm, right_ymm } => (1, 0, false, 0x58),
    VsubpsYmm { destination_ymm, left_ymm, right_ymm } => (1, 0, false, 0x5c),
    VmulpsYmm { destination_ymm, left_ymm, right_ymm } => (1, 0, false, 0x59),
    Vfmadd231psYmm { destination_ymm, a_ymm, b_ymm } => (2, 1, false, 0xb8),
    Vfmadd132psYmm { destination_ymm, c_ymm, b_ymm } => (2, 1, false, 0x98),
    VpaddwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xfd),
    VpsubwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xf9),
    VpmaddubswYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x04),
    VpmaddwdYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xf5),
    VpadddYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xfe),
    VpsubdYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xfa),
    VpmulldYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x40),
    VpackssdwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x6b),
    VpackuswbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x67),
    VpminsdYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x39),
    VpmaxsdYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x3d),
    VpermdYmm { destination_ymm, indices_ymm, values_ymm } => (2, 1, false, 0x36),
    VpminswYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xea),
    VpmaxswYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xee),
    VpminuwYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x3a),
    VpmaxuwYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x3e),
    VpminudYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x3b),
    VpmaxudYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x3f),
    VpsadbwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xf6),
    VpcmpgtwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x65),
    VpaddbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xfc),
    VpsubbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xf8),
    VpaddsbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xec),
    VpadduswYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xdd),
    VpsubuswYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xd9),
    VpaddqYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xd4),
    VpsubqYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xfb),
    VpcmpeqqYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x29),
    VpcmpgtqYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x37),
    VpsubsbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xe8),
    VpminsbYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x38),
    VpmaxsbYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x3c),
    VpaddusbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xdc),
    VpsubusbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xd8),
    VpaddswYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xed),
    VpsubswYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xe9),
    VpxorYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xef),
    VpandYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xdb),
    VporYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xeb),
    VpminubYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xda),
    VpshufbYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0),
    VpmaxubYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xde),
    VpcmpeqbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x74),
    VpunpcklwdYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x61),
    VpunpckhwdYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x69),
    VpunpckldqYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x62),
    VpunpckhdqYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x6a),
    VpunpcklqdqYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x6c),
    VpunpckhqdqYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x6d),
    VpunpcklbwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x60),
    VpunpckhbwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x68),
    VpmullwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xd5),
    VpmulhwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xe5),
    VpmulhrswYmm { destination_ymm, left_ymm, right_ymm } => (2, 1, false, 0x0b),
    VpcmpeqwYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x75),
    VminpsYmm { destination_ymm, left_ymm, right_ymm } => (1, 0, false, 0x5d),
    VmaxpsYmm { destination_ymm, left_ymm, right_ymm } => (1, 0, false, 0x5f),
    VpsignbYmm { destination_ymm, magnitude_ymm, sign_ymm } => (2, 1, false, 0x08),
    VpcmpgtbYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x64),
    VpdpbusdYmm { accumulator_ymm, unsigned_bytes_ymm, signed_bytes_ymm } => (2, 1, false, 0x50),
    VpandnYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0xdf),
    VpcmpeqdYmm { destination_ymm, left_ymm, right_ymm } => (1, 1, false, 0x76),
    }
    unary_128 {
    VmovqFromGpr { destination_xmm, source_gpr } => (1, 1, true, 0x6e),
    VmovqToGpr { source_xmm, destination_gpr } => (1, 1, true, 0x7e),
    Vpabsw { destination_xmm, source_xmm } => (2, 1, false, 0x1d),
    Vpabsb { destination_xmm, source_xmm } => (2, 1, false, 0x1c),
    Vpabsd { destination_xmm, source_xmm } => (2, 1, false, 0x1e),
    Vpmovsxwd { destination_xmm, source_xmm } => (2, 1, false, 0x23),
    Vpmovzxbw { destination_xmm, source_xmm } => (2, 1, false, 0x30),
    Vsqrtps { destination_xmm, source_xmm } => (1, 0, false, 0x51),
    Vsqrtpd { destination_xmm, source_xmm } => (1, 1, false, 0x51),
    Vcvtph2ps { destination_xmm, source_xmm } => (2, 1, false, 0x13),
    Vcvtdq2ps { destination_xmm, source_xmm } => (1, 0, false, 0x5b),
    Vcvttps2dq { destination_xmm, source_xmm } => (1, 2, false, 0x5b),
    VmovapsReg { destination_xmm, source_xmm } => (1, 0, false, 0x28),
    Vpmovmskb { destination_gpr, source_xmm } => (1, 1, false, 0xd7),
    Vmovmskps { destination_gpr, source_xmm } => (1, 0, false, 0x50),
    Vmovmskpd { destination_gpr, source_xmm } => (1, 1, false, 0x50),
    }
    unary_256 {
    VpmovmskbYmm { destination_gpr, source_ymm } => (1, 1, false, 0xd7),
    VmovapsYmmReg { destination_ymm, source_ymm } => (1, 0, false, 0x28),
    VbroadcastssYmm { destination_ymm, source_xmm } => (2, 1, false, 0x18),
    Vcvtph2psYmm { destination_ymm, source_xmm } => (2, 1, false, 0x13),
    VpabsbYmm { destination_ymm, source_ymm } => (2, 1, false, 0x1c),
    VpabswYmm { destination_ymm, source_ymm } => (2, 1, false, 0x1d),
    VpabsdYmm { destination_ymm, source_ymm } => (2, 1, false, 0x1e),
    VpmovzxbwYmm { destination_ymm, source_xmm } => (2, 1, false, 0x30),
    VpmovsxwdYmm { destination_ymm, source_xmm } => (2, 1, false, 0x23),
    VpmovzxbdYmm { destination_ymm, source_xmm } => (2, 1, false, 0x31),
    VpbroadcastbYmmXmm { destination_ymm, source_xmm } => (2, 1, false, 0x78),
    VpbroadcastwYmmXmm { destination_ymm, source_xmm } => (2, 1, false, 0x79),
    VpbroadcastdYmmXmm { destination_ymm, source_xmm } => (2, 1, false, 0x58),
    VpbroadcastqYmmXmm { destination_ymm, source_xmm } => (2, 1, false, 0x59),
    Vcvtdq2psYmm { destination_ymm, source_ymm } => (1, 0, false, 0x5b),
    Vcvttps2dqYmm { destination_ymm, source_ymm } => (1, 2, false, 0x5b),
    }
    shift_128 {
    VpsrawImm { destination_xmm, source_xmm, count } => (0x71, 4, 16),
    VpsllwImm { destination_xmm, source_xmm, count } => (0x71, 6, 16),
    VpsrlwImm { destination_xmm, source_xmm, count } => (0x71, 2, 16),
    VpsllqImm { destination_xmm, source_xmm, count } => (0x73, 6, 64),
    VpsrlqImm { destination_xmm, source_xmm, count } => (0x73, 2, 64),
    VpslldImm { destination_xmm, source_xmm, count } => (0x72, 6, 32),
    VpsradImm { destination_xmm, source_xmm, count } => (0x72, 4, 32),
    VpsrldImm { destination_xmm, source_xmm, count } => (0x72, 2, 32),
    VpslldqImm { destination_xmm, source_xmm, count } => (0x73, 7, 16),
    VpsrldqImm { destination_xmm, source_xmm, count } => (0x73, 3, 16),
    }
    shift_256 {
    VpsrawImmYmm { destination_ymm, source_ymm, count } => (0x71, 4, 16),
    VpsradImmYmm { destination_ymm, source_ymm, count } => (0x72, 4, 32),
    VpsrldImmYmm { destination_ymm, source_ymm, count } => (0x72, 2, 32),
    VpsrlwImmYmm { destination_ymm, source_ymm, count } => (0x71, 2, 16),
    VpsllwImmYmm { destination_ymm, source_ymm, count } => (0x71, 6, 16),
    VpslldImmYmm { destination_ymm, source_ymm, count } => (0x72, 6, 32),
    }
    imm_binary_128 {
    Vpinsrq { destination_xmm, source_xmm, source_gpr, lane } => (3, 1, true, 0x22, 2),
    Vpinsrw { destination_xmm, source_xmm, source_gpr, lane } => (1, 1, false, 0xc4, 8),
    Vcmpps { destination_xmm, left_xmm, right_xmm, predicate } => (1, 0, false, 0xc2, 32),
    Vcmppd { destination_xmm, left_xmm, right_xmm, predicate } => (1, 1, false, 0xc2, 32),
    Vpalignr { destination_xmm, left_xmm, right_xmm, count } => (3, 1, false, 0x0f, 256),
    }
    imm_binary_256 {
    VpalignrYmm { destination_ymm, left_ymm, right_ymm, count } => (3, 1, false, 0x0f, 256),
    Vperm2i128Ymm { destination_ymm, left_ymm, right_ymm, imm } => (3, 1, false, 0x46, 256),
    VpblenddYmm { destination_ymm, left_ymm, right_ymm, imm } => (3, 1, false, 0x02, 256),
    VcmppsYmm { destination_ymm, left_ymm, right_ymm, predicate } => (1, 0, false, 0xc2, 32),
    }
    imm_unary_128 {
    Vpextrq { source_xmm, destination_gpr, lane } => (3, 1, true, 0x16, 2),
    Vpextrw { destination_gpr, source_xmm, lane } => (1, 1, false, 0xc5, 8),
    Vpshufd { destination_xmm, source_xmm, control } => (1, 1, false, 0x70, 256),
    }
    imm_unary_256 {
    VpermqYmm { destination_ymm, source_ymm, imm } => (3, 1, true, 0x00, 256),
    }
    fixed_imm_128 {
    un Vcvtps2ph { source_xmm, destination_xmm } => (3, 1, false, 0x1d, 0),
    }
    fixed_imm_256 {
    un Vextractf128Hi { source_ymm, destination_xmm } => (3, 1, false, 0x19, 1),
    un Vcvtps2phYmm { source_ymm, destination_xmm } => (3, 1, false, 0x1d, 0),
    bin Vinserti128Hi { destination_ymm, low_ymm, high_xmm } => (3, 1, false, 0x38, 1),
    }
    memory_load_128 {
    VmovdquLoad(destination_xmm) => (1, 2, 0x6f),
    VmovqLoad(destination_xmm) => (1, 2, 0x7e),
    VmovdLoad(destination_xmm) => (1, 1, 0x6e),
    }
    memory_store_128 {
    VmovdquStore(source_xmm) => (1, 2, 0x7f),
    VmovntdqStore(source_xmm) => (1, 1, 0xe7),
    VmovqStore(source_xmm) => (1, 1, 0xd6),
    VmovdStore(source_xmm) => (1, 1, 0x7e),
    }
    memory_load_256 {
    VmovdquYmmLoad(destination_ymm) => (1, 2, 0x6f),
    VmovupsYmmLoad(destination_ymm) => (1, 0, 0x10),
    VpbroadcastqYmmLoad(destination_ymm) => (2, 1, 0x59),
    Vbroadcasti128Load(destination_ymm) => (2, 1, 0x5a),
    }
    memory_store_256 {
    VmovntpsYmmStore(source_ymm) => (1, 0, 0x2b),
    VmovdquYmmStore(source_ymm) => (1, 2, 0x7f),
    VmovupsYmmStore(source_ymm) => (1, 0, 0x11),
    }
}

impl Instruction {
    pub(super) const fn encode_gather(
        opcode: u8,
        destination: u8,
        base: u8,
        indices: u8,
        mask: u8,
    ) -> Option<([u8; 15], u8)> {
        // AVX2 gather raises `#UD` if destination, index, and mask are not pairwise distinct.
        if destination >= 16
            || base >= 16
            || indices >= 16
            || mask >= 16
            || destination == indices
            || destination == mask
            || indices == mask
        {
            return None;
        }
        let mut instruction_bytes = [0; 15];
        instruction_bytes[0] = 0xc4;
        instruction_bytes[1] = (((destination >> 3) ^ 1) << 7)
            | (((indices >> 3) ^ 1) << 6)
            | (((base >> 3) ^ 1) << 5)
            | 2;
        instruction_bytes[2] = (((!mask) & 15) << 3) | 0b101;
        instruction_bytes[3] = opcode;
        let base_low = base & 7;
        // ModRM mode zero with base 5 means no base, so use a zero disp8.
        let needs_displacement = base_low == 5;
        instruction_bytes[4] = ((needs_displacement as u8) << 6) | ((destination & 7) << 3) | 4;
        // VSIB uses scale four and treats index value 4 as a vector register.
        instruction_bytes[5] = (2 << 6) | ((indices & 7) << 3) | base_low;
        Some((instruction_bytes, 6 + needs_displacement as u8))
    }

    pub(super) const fn encode_vex_fixed(spec: VexSpec) -> Option<([u8; 15], u8)> {
        if spec.register_field >= 16 || spec.operand_field >= 16 || spec.vvvv >= 16 {
            return None;
        }
        if let Some(immediate) = spec.immediate_byte {
            match spec.opcode {
                0x71 if immediate >= 16 => return None,
                0x73 if (spec.register_field == 3 || spec.register_field == 7)
                    && immediate >= 16 =>
                {
                    return None;
                }
                0x73 if (spec.register_field == 2 || spec.register_field == 6)
                    && immediate >= 64 =>
                {
                    return None;
                }
                0x72 if immediate >= 32 => return None,
                0xc4 | 0xc5 if immediate >= 8 => return None,
                0x22 if immediate >= 2 => return None,
                _ => {}
            }
        }
        let mut instruction_bytes = [0_u8; 15];
        let inverted_reg_high = ((spec.register_field >> 3) ^ 1) << 7;
        let inverted_vvvv = ((!spec.vvvv) & 0x0f) << 3;
        let length_bit = if spec.is_256 { 0x04 } else { 0 };
        let mut encoded_byte_count: usize =
            if spec.map == 1 && !spec.wide_bit && spec.operand_field < 8 {
                instruction_bytes[0] = 0xc5;
                instruction_bytes[1] = inverted_reg_high | inverted_vvvv | length_bit | spec.pp;
                2
            } else {
                let inverted_base_high = ((spec.operand_field >> 3) ^ 1) << 5;
                let first_prefix_payload = inverted_reg_high | 0x40 | inverted_base_high | spec.map;
                let wide_flag = if spec.wide_bit { 0x80 } else { 0 };
                let second_prefix_payload = wide_flag | inverted_vvvv | length_bit | spec.pp;
                instruction_bytes[0] = 0xc4;
                instruction_bytes[1] = first_prefix_payload;
                instruction_bytes[2] = second_prefix_payload;
                3
            };
        instruction_bytes[encoded_byte_count] = spec.opcode;
        encoded_byte_count += 1;
        let operand_low = spec.operand_field & 7;
        match spec.memory_displacement {
            None => {
                instruction_bytes[encoded_byte_count] =
                    0xc0 | ((spec.register_field & 7) << 3) | operand_low;
                encoded_byte_count += 1;
            }
            Some(displacement) => {
                let mode = if displacement == 0 && operand_low != 5 {
                    0_u8
                } else if displacement >= -128 && displacement <= 127 {
                    1_u8
                } else {
                    2_u8
                };
                instruction_bytes[encoded_byte_count] =
                    (mode << 6) | ((spec.register_field & 7) << 3) | operand_low;
                encoded_byte_count += 1;
                if operand_low == 4 {
                    instruction_bytes[encoded_byte_count] = 0x24;
                    encoded_byte_count += 1;
                }
                if mode == 1 {
                    instruction_bytes[encoded_byte_count] = (displacement as i8) as u8;
                    encoded_byte_count += 1;
                } else if mode == 2 {
                    let [byte_zero, byte_one, byte_two, byte_three] = displacement.to_le_bytes();
                    instruction_bytes[encoded_byte_count] = byte_zero;
                    instruction_bytes[encoded_byte_count + 1] = byte_one;
                    instruction_bytes[encoded_byte_count + 2] = byte_two;
                    instruction_bytes[encoded_byte_count + 3] = byte_three;
                    encoded_byte_count += 4;
                }
            }
        }
        if let Some(immediate) = spec.immediate_byte {
            instruction_bytes[encoded_byte_count] = immediate;
            encoded_byte_count += 1;
        }
        Some((instruction_bytes, encoded_byte_count as u8))
    }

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
        let (map, reg_high, base_high, wide_bit, is_256, vvvv, pp, bytes_after_prefix) =
            match leading_prefix_byte {
                0xc5 => {
                    let (&first_prefix_payload, tail) = bytes_after_prefix_lead.split_first()?;
                    let uses_256_bit_vectors = (first_prefix_payload & 0x04) != 0;
                    let reg_high = ((first_prefix_payload >> 7) ^ 1) << 3;
                    let vvvv = (!(first_prefix_payload >> 3)) & 0x0f;
                    (
                        1_u8,
                        reg_high,
                        0_u8,
                        false,
                        uses_256_bit_vectors,
                        vvvv,
                        first_prefix_payload & 3,
                        tail,
                    )
                }
                0xc4 => {
                    let (&first_prefix_payload, tail) = bytes_after_prefix_lead.split_first()?;
                    let (&second_prefix_payload, tail) = tail.split_first()?;
                    if (first_prefix_payload & 0x40) == 0 {
                        return None; // X=0 (~X=1) required
                    }
                    let map = first_prefix_payload & 0x1f;
                    let reg_high = ((first_prefix_payload >> 7) ^ 1) << 3;
                    let base_high = (((first_prefix_payload >> 5) & 1) ^ 1) << 3;
                    let wide_bit = (second_prefix_payload >> 7) != 0;
                    let uses_256_bit_vectors = (second_prefix_payload & 0x04) != 0;
                    let vvvv = (!(second_prefix_payload >> 3)) & 0x0f;
                    let pp = second_prefix_payload & 3;
                    if map == 1 && !wide_bit && base_high == 0 {
                        return None; // Non-canonical 3-byte VEX when 2-byte applies
                    }
                    (
                        map,
                        reg_high,
                        base_high,
                        wide_bit,
                        uses_256_bit_vectors,
                        vvvv,
                        pp,
                        tail,
                    )
                }
                _ => return None,
            };
        let (&opcode, bytes_after_opcode) = bytes_after_prefix.split_first()?;
        let (&modrm, after_modrm) = bytes_after_opcode.split_first()?;
        let mode = modrm >> 6;
        let register_field = reg_high | ((modrm >> 3) & 7);
        let operand_field = base_high | (modrm & 7);
        let operand_low = operand_field & 7;
        if mode == 3 {
            return if is_256 {
                Self::decode_vex_register_256(
                    map,
                    pp,
                    wide_bit,
                    opcode,
                    register_field,
                    vvvv,
                    operand_field,
                    after_modrm,
                )
            } else {
                Self::decode_vex_register_128(
                    map,
                    pp,
                    wide_bit,
                    opcode,
                    register_field,
                    vvvv,
                    operand_field,
                    after_modrm,
                )
            };
        }
        if vvvv != 0 || wide_bit {
            return None;
        }
        let after_sib = if operand_low == 4 {
            let (&sib, tail) = after_modrm.split_first()?;
            if sib != 0x24 {
                return None;
            }
            tail
        } else {
            after_modrm
        };
        let (disp, tail) = match (mode, operand_low) {
            (0, 5) => return None,
            (0, _) => (0_i32, after_sib),
            (1, _) => {
                let (&displacement_byte, tail) = after_sib.split_first()?;
                let disp = i32::from(displacement_byte as i8);
                if disp == 0 && operand_low != 5 {
                    return None; // Must use mod=0 when displacement == 0 and base != rbp/r13
                }
                (disp, tail)
            }
            (2, _) => {
                let (displacement_bytes, tail) = after_sib.split_at_checked(4)?;
                let disp = i32::from_le_bytes([
                    displacement_bytes[0],
                    displacement_bytes[1],
                    displacement_bytes[2],
                    displacement_bytes[3],
                ]);
                if i8::try_from(disp).is_ok() {
                    return None; // Must use mod=0 or mod=1
                }
                (disp, tail)
            }
            _ => return None,
        };
        let instruction =
            Self::decode_vex_memory(is_256, map, pp, opcode, register_field, operand_field, disp)?;
        Some((instruction, tail))
    }
}
