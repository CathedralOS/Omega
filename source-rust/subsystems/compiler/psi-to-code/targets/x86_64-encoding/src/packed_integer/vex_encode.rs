// Support encoder in `packed_integer` for canonical 2-byte/3-byte VEX
// instructions and AVX2 VSIB gathers.

use super::Instruction;

#[derive(Clone, Copy)]
pub(super) struct VexSpec {
    map: u8,      // Opcode escape map: 1 = 0F, 2 = 0F38, 3 = 0F3A.
    pp: u8,       // Implied mandatory prefix: 0 = none, 1 = 66, 2 = F3, 3 = F2.
    w: bool,      // VEX.W bit; forces 3-byte VEX when true.
    is_256: bool, // VEX.L bit (false = 128-bit XMM, true = 256-bit YMM).
    vvvv: u8,     // Non-destructive source register (0..16; 0 when unused).
    opcode: u8,
    reg: u8, // ModRM.reg field (0..16), or opcode extension for immediate shifts.
    rm: u8,  // ModRM.rm register or memory base GPR (0..16).
    mem_disp: Option<i32>, // `None` for register-register (`mod=3`); `Some(disp)` for `[base + disp]`.
    imm8: Option<u8>, // Trailing immediate byte (shuffle control, shift count, lane, or predicate).
}

const fn reg_bin(
    pp: u8,
    opcode: u8,
    destination_register: u8,
    left_register: u8,
    right_register: u8,
) -> Option<VexSpec> {
    Some(VexSpec {
        map: 1,
        pp,
        w: false,
        is_256: false,
        vvvv: left_register,
        opcode,
        reg: destination_register,
        rm: right_register,
        mem_disp: None,
        imm8: None,
    })
}

const fn reg_bin_256(
    pp: u8,
    opcode: u8,
    destination_register: u8,
    left_register: u8,
    right_register: u8,
) -> Option<VexSpec> {
    Some(VexSpec {
        map: 1,
        pp,
        w: false,
        is_256: true,
        vvvv: left_register,
        opcode,
        reg: destination_register,
        rm: right_register,
        mem_disp: None,
        imm8: None,
    })
}

const fn mem(pp: u8, opcode: u8, reg: u8, base: u8, disp: i32) -> Option<VexSpec> {
    Some(VexSpec {
        map: 1,
        pp,
        w: false,
        is_256: false,
        vvvv: 0,
        opcode,
        reg,
        rm: base,
        mem_disp: Some(disp),
        imm8: None,
    })
}

const fn mem_256(pp: u8, opcode: u8, reg: u8, base: u8, disp: i32) -> Option<VexSpec> {
    Some(VexSpec {
        map: 1,
        pp,
        w: false,
        is_256: true,
        vvvv: 0,
        opcode,
        reg,
        rm: base,
        mem_disp: Some(disp),
        imm8: None,
    })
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
        let mut bytes = [0; 15];
        bytes[0] = 0xc4;
        bytes[1] = (((destination >> 3) ^ 1) << 7)
            | (((indices >> 3) ^ 1) << 6)
            | (((base >> 3) ^ 1) << 5)
            | 2;
        bytes[2] = (((!mask) & 15) << 3) | 0b101;
        bytes[3] = opcode;
        let base_low = base & 7;
        // ModRM mode zero with base 5 means no base, so use a zero disp8.
        let needs_displacement = base_low == 5;
        bytes[4] = ((needs_displacement as u8) << 6) | ((destination & 7) << 3) | 4;
        // VSIB uses scale four and treats index value 4 as a vector register.
        bytes[5] = (2 << 6) | ((indices & 7) << 3) | base_low;
        Some((bytes, 6 + needs_displacement as u8))
    }

    pub(super) const fn vex_spec(self) -> Option<VexSpec> {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        match self {
            Self::VmovdquLoad {
                destination_xmm,
                base,
                disp,
            } => mem(2, 0x6f, destination_xmm, base, disp),
            Self::VmovdquStore {
                base,
                disp,
                source_xmm,
            } => mem(2, 0x7f, source_xmm, base, disp),
            Self::VmovntdqStore {
                base,
                disp,
                source_xmm,
            } => mem(1, 0xe7, source_xmm, base, disp),
            Self::VmovntpsYmmStore {
                base,
                disp,
                source_ymm,
            } => mem_256(0, 0x2b, source_ymm, base, disp),
            Self::VmovqLoad {
                destination_xmm,
                base,
                disp,
            } => mem(2, 0x7e, destination_xmm, base, disp),
            Self::VmovqStore {
                base,
                disp,
                source_xmm,
            } => mem(1, 0xd6, source_xmm, base, disp),
            Self::VmovdLoad {
                destination_xmm,
                base,
                disp,
            } => mem(1, 0x6e, destination_xmm, base, disp),
            Self::VmovdStore {
                base,
                disp,
                source_xmm,
            } => mem(1, 0x7e, source_xmm, base, disp),
            Self::VmovqFromGpr {
                destination_xmm,
                source_gpr,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: true,
                vvvv: 0,
                opcode: 0x6e,
                reg: destination_xmm,
                rm: source_gpr,
                mem_disp: None,
                imm8: None,
            }),
            Self::VmovqToGpr {
                destination_gpr,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: true,
                vvvv: 0,
                opcode: 0x7e,
                reg: source_xmm,
                rm: destination_gpr,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpextrq {
                destination_gpr,
                source_xmm,
                lane,
            } => Some(VexSpec {
                is_256: false,
                map: 3,
                pp: 1,
                w: true,
                vvvv: 0,
                opcode: 0x16,
                reg: source_xmm,
                rm: destination_gpr,
                mem_disp: None,
                imm8: Some(lane),
            }),
            Self::Vpinsrq {
                destination_xmm,
                source_xmm,
                source_gpr,
                lane,
            } => Some(VexSpec {
                is_256: false,
                map: 3,
                pp: 1,
                w: true,
                vvvv: source_xmm,
                opcode: 0x22,
                reg: destination_xmm,
                rm: source_gpr,
                mem_disp: None,
                imm8: Some(lane),
            }),
            Self::Vpxor {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xef, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfd, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xf9, destination_xmm, left_xmm, right_xmm),
            Self::VpsllwUniform {
                destination_xmm,
                source_xmm,
                count_xmm,
            } => reg_bin(1, 0xf1, destination_xmm, source_xmm, count_xmm),
            Self::Vpmullw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xd5, destination_xmm, left_xmm, right_xmm),
            Self::Vpmaddubsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x04,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmulhw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe5, destination_xmm, left_xmm, right_xmm),
            Self::Vpmulhrsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x0b,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpcmpeqw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x75, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfc, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfe, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xd4, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfb, destination_xmm, left_xmm, right_xmm),
            Self::Vpminsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xea, destination_xmm, left_xmm, right_xmm),
            Self::Vpmaxsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xee, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddusb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xdc, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubusb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xd8, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddsb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xec, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubsb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe8, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xed, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe9, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddusw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xdd, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubusw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xd9, destination_xmm, left_xmm, right_xmm),
            Self::Vpminsb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x38,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaxsb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3c,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpminuw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3a,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaxuw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3e,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpminsd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x39,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaxsd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3d,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpminud {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3b,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaxud {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3f,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpavgb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe0, destination_xmm, left_xmm, right_xmm),
            Self::Vpavgw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe3, destination_xmm, left_xmm, right_xmm),
            Self::Vpmulhuw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe4, destination_xmm, left_xmm, right_xmm),
            Self::Vpcmpeqq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x29,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpcmpgtq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x37,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpcmpgtw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x65, destination_xmm, left_xmm, right_xmm),
            Self::Vpshufb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpcmpeqb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x74, destination_xmm, left_xmm, right_xmm),
            Self::Vpcmpgtb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x64, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xf8, destination_xmm, left_xmm, right_xmm),
            Self::Vpminub {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xda, destination_xmm, left_xmm, right_xmm),
            Self::Vpmaxub {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xde, destination_xmm, left_xmm, right_xmm),
            Self::Vpcmpeqd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x76, destination_xmm, left_xmm, right_xmm),
            Self::Vpcmpgtd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x66, destination_xmm, left_xmm, right_xmm),
            Self::Vpand {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xdb, destination_xmm, left_xmm, right_xmm),
            Self::Vpandn {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xdf, destination_xmm, left_xmm, right_xmm),
            Self::Vpor {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xeb, destination_xmm, left_xmm, right_xmm),
            Self::Vpabsw {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1d,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpabsb {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1c,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpabsd {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1e,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpsrawImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x71,
                reg: 4,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsllwImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x71,
                reg: 6,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrlwImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x71,
                reg: 2,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsllqImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x73,
                reg: 6,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrlqImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x73,
                reg: 2,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpslldImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x72,
                reg: 6,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsradImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x72,
                reg: 4,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrldImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x72,
                reg: 2,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpslldqImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x73,
                reg: 7,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrldqImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x73,
                reg: 3,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::Vpextrw {
                destination_gpr,
                source_xmm,
                lane,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0xc5,
                reg: destination_gpr,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(lane),
            }),
            Self::Vpinsrw {
                destination_xmm,
                source_xmm,
                source_gpr,
                lane,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: source_xmm,
                opcode: 0xc4,
                reg: destination_xmm,
                rm: source_gpr,
                mem_disp: None,
                imm8: Some(lane),
            }),
            Self::Vpunpcklbw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x60, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckhbw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x68, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpcklwd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x61, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckhwd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x69, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckldq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x62, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckhdq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x6a, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpcklqdq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x6c, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckhqdq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x6d, destination_xmm, left_xmm, right_xmm),
            Self::Vpmovsxwd {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x23,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmovzxbw {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x30,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaddwd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xf5, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfa, destination_xmm, left_xmm, right_xmm),
            Self::Vpmulld {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x40,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vphaddd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x02,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpackssdw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x6b, destination_xmm, left_xmm, right_xmm),
            Self::Vpackuswb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x67, destination_xmm, left_xmm, right_xmm),
            Self::Vaddps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x58, destination_xmm, left_xmm, right_xmm),
            Self::Vsubps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x5c, destination_xmm, left_xmm, right_xmm),
            Self::Vmulps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x59, destination_xmm, left_xmm, right_xmm),
            Self::Vdivps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x5e, destination_xmm, left_xmm, right_xmm),
            Self::Vaddpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x58, destination_xmm, left_xmm, right_xmm),
            Self::Vsubpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x5c, destination_xmm, left_xmm, right_xmm),
            Self::Vmulpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x59, destination_xmm, left_xmm, right_xmm),
            Self::Vdivpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x5e, destination_xmm, left_xmm, right_xmm),
            Self::Vminps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x5d, destination_xmm, left_xmm, right_xmm),
            Self::Vmaxps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x5f, destination_xmm, left_xmm, right_xmm),
            Self::Vminpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x5d, destination_xmm, left_xmm, right_xmm),
            Self::Vmaxpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x5f, destination_xmm, left_xmm, right_xmm),
            Self::Vcmpps {
                destination_xmm,
                left_xmm,
                right_xmm,
                predicate,
            } => {
                if predicate < 32 {
                    Some(VexSpec {
                        map: 1,
                        pp: 0,
                        w: false,
                        is_256: false,
                        vvvv: left_xmm,
                        opcode: 0xc2,
                        reg: destination_xmm,
                        rm: right_xmm,
                        mem_disp: None,
                        imm8: Some(predicate),
                    })
                } else {
                    None
                }
            }
            Self::Vcmppd {
                destination_xmm,
                left_xmm,
                right_xmm,
                predicate,
            } => {
                if predicate < 32 {
                    Some(VexSpec {
                        map: 1,
                        pp: 1,
                        w: false,
                        is_256: false,
                        vvvv: left_xmm,
                        opcode: 0xc2,
                        reg: destination_xmm,
                        rm: right_xmm,
                        mem_disp: None,
                        imm8: Some(predicate),
                    })
                } else {
                    None
                }
            }
            Self::Vsqrtps {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 0,
                w: false,
                vvvv: 0,
                opcode: 0x51,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vsqrtpd {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x51,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vcvtph2ps {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x13,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vcvtps2ph {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 3,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1d,
                reg: source_xmm,
                rm: destination_xmm,
                mem_disp: None,
                imm8: Some(0), // Round nearest, ties to even.
            }),
            Self::Vcvtdq2ps {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 0,
                w: false,
                vvvv: 0,
                opcode: 0x5b,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vcvttps2dq {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 2,
                w: false,
                vvvv: 0,
                opcode: 0x5b,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VmovapsReg {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 0,
                w: false,
                vvvv: 0,
                opcode: 0x28,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpclmulqdq {
                destination_xmm,
                left_xmm,
                right_xmm,
                high,
            } => Some(VexSpec {
                is_256: false,
                map: 3,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x44,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: Some(if high { 0x11 } else { 0 }),
            }),
            Self::Vpalignr {
                destination_xmm,
                left_xmm,
                right_xmm,
                count,
            } => Some(VexSpec {
                is_256: false,
                map: 3,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x0f,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::Vpmovmskb {
                destination_gpr,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0xd7,
                reg: destination_gpr,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpmovmskbYmm {
                destination_gpr,
                source_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0xd7,
                reg: destination_gpr,
                rm: source_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vmovmskps {
                destination_gpr,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 0,
                w: false,
                vvvv: 0,
                opcode: 0x50,
                reg: destination_gpr,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vmovmskpd {
                destination_gpr,
                source_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x50,
                reg: destination_gpr,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpshufd {
                destination_xmm,
                source_xmm,
                control,
            } => Some(VexSpec {
                is_256: false,
                map: 1,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x70,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(control),
            }),
            Self::Vfmadd231ps {
                destination_xmm,
                a_xmm,
                b_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: a_xmm,
                opcode: 0xb8,
                reg: destination_xmm,
                rm: b_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vfmadd132ps {
                destination_xmm,
                c_xmm,
                b_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: false,
                vvvv: c_xmm,
                opcode: 0x98,
                reg: destination_xmm,
                rm: b_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vfmadd231pd {
                destination_xmm,
                a_xmm,
                b_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: true,
                vvvv: a_xmm,
                opcode: 0xb8,
                reg: destination_xmm,
                rm: b_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vfmadd132pd {
                destination_xmm,
                c_xmm,
                b_xmm,
            } => Some(VexSpec {
                is_256: false,
                map: 2,
                pp: 1,
                w: true,
                vvvv: c_xmm,
                opcode: 0x98,
                reg: destination_xmm,
                rm: b_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VmovdquYmmLoad {
                destination_ymm,
                base,
                disp,
            } => mem_256(2, 0x6f, destination_ymm, base, disp),
            Self::VmovdquYmmStore {
                base,
                disp,
                source_ymm,
            } => mem_256(2, 0x7f, source_ymm, base, disp),
            Self::VmovupsYmmLoad {
                destination_ymm,
                base,
                disp,
            } => mem_256(0, 0x10, destination_ymm, base, disp),
            Self::VmovupsYmmStore {
                base,
                disp,
                source_ymm,
            } => mem_256(0, 0x11, source_ymm, base, disp),
            Self::VmovapsYmmReg {
                destination_ymm,
                source_ymm,
            } => reg_bin_256(0, 0x28, destination_ymm, 0, source_ymm),
            Self::VbroadcastssYmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x18,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VaddpsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(0, 0x58, destination_ymm, left_ymm, right_ymm),
            Self::VsubpsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(0, 0x5c, destination_ymm, left_ymm, right_ymm),
            Self::VmulpsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(0, 0x59, destination_ymm, left_ymm, right_ymm),
            Self::Vfmadd231psYmm {
                destination_ymm,
                a_ymm,
                b_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: a_ymm,
                opcode: 0xb8,
                reg: destination_ymm,
                rm: b_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vfmadd132psYmm {
                destination_ymm,
                c_ymm,
                b_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: c_ymm,
                opcode: 0x98,
                reg: destination_ymm,
                rm: b_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vextractf128Hi {
                destination_xmm,
                source_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 3,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x19,
                reg: source_ymm,
                rm: destination_xmm,
                mem_disp: None,
                imm8: Some(1),
            }),
            Self::Vinserti128Hi {
                destination_ymm,
                low_ymm,
                high_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 3,
                pp: 1,
                w: false,
                vvvv: low_ymm,
                opcode: 0x38,
                reg: destination_ymm,
                rm: high_xmm,
                mem_disp: None,
                imm8: Some(1),
            }),
            Self::Vhaddps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(3, 0x7c, destination_xmm, left_xmm, right_xmm),
            Self::VpaddwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xfd, destination_ymm, left_ymm, right_ymm),
            Self::VpsubwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xf9, destination_ymm, left_ymm, right_ymm),
            Self::VpmaddubswYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x04,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vcvtph2psYmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x13,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vcvtps2phYmm {
                destination_xmm,
                source_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 3,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1d,
                reg: source_ymm,
                rm: destination_xmm,
                mem_disp: None,
                imm8: Some(0), // Round nearest, ties to even.
            }),
            Self::VpmaddwdYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xf5, destination_ymm, left_ymm, right_ymm),
            Self::VpadddYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xfe, destination_ymm, left_ymm, right_ymm),
            Self::VpsubdYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xfa, destination_ymm, left_ymm, right_ymm),
            Self::VpmulldYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x40,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpackssdwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x6b, destination_ymm, left_ymm, right_ymm),
            Self::VpackuswbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x67, destination_ymm, left_ymm, right_ymm),
            Self::VpermqYmm {
                destination_ymm,
                source_ymm,
                imm,
            } => Some(VexSpec {
                is_256: true,
                map: 3,
                pp: 1,
                w: true,
                vvvv: 0,
                opcode: 0x00,
                reg: destination_ymm,
                rm: source_ymm,
                mem_disp: None,
                imm8: Some(imm),
            }),
            Self::VpsrawImmYmm {
                destination_ymm,
                source_ymm,
                count,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_ymm,
                opcode: 0x71,
                reg: 4,
                rm: source_ymm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsradImmYmm {
                destination_ymm,
                source_ymm,
                count,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_ymm,
                opcode: 0x72,
                reg: 4,
                rm: source_ymm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrldImmYmm {
                destination_ymm,
                source_ymm,
                count,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_ymm,
                opcode: 0x72,
                reg: 2,
                rm: source_ymm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpminsdYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x39,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpmaxsdYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x3d,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpermdYmm {
                destination_ymm,
                indices_ymm,
                values_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: indices_ymm,
                opcode: 0x36,
                reg: destination_ymm,
                rm: values_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpalignrYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
                count,
            } => Some(VexSpec {
                is_256: true,
                map: 3,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x0f,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::Vperm2i128Ymm {
                destination_ymm,
                left_ymm,
                right_ymm,
                imm,
            } => Some(VexSpec {
                is_256: true,
                map: 3,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x46,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: Some(imm),
            }),
            Self::VpminswYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xea, destination_ymm, left_ymm, right_ymm),
            Self::VpmaxswYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xee, destination_ymm, left_ymm, right_ymm),
            Self::VpminuwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x3a,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpmaxuwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x3e,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpminudYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x3b,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpmaxudYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x3f,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpsadbwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xf6, destination_ymm, left_ymm, right_ymm),
            Self::VpabsbYmm {
                destination_ymm,
                source_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1c,
                reg: destination_ymm,
                rm: source_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpabswYmm {
                destination_ymm,
                source_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1d,
                reg: destination_ymm,
                rm: source_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpabsdYmm {
                destination_ymm,
                source_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1e,
                reg: destination_ymm,
                rm: source_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpcmpgtwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x65, destination_ymm, left_ymm, right_ymm),
            Self::VpmovzxbwYmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x30,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpmovsxwdYmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x23,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpmovzxbdYmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x31,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpaddbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xfc, destination_ymm, left_ymm, right_ymm),
            Self::VpsubbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xf8, destination_ymm, left_ymm, right_ymm),
            Self::VpaddsbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xec, destination_ymm, left_ymm, right_ymm),
            Self::VpadduswYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xdd, destination_ymm, left_ymm, right_ymm),
            Self::VpsubuswYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xd9, destination_ymm, left_ymm, right_ymm),
            Self::VpaddqYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xd4, destination_ymm, left_ymm, right_ymm),
            Self::VpsubqYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xfb, destination_ymm, left_ymm, right_ymm),
            Self::VpcmpeqqYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x29,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpcmpgtqYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x37,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpsubsbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xe8, destination_ymm, left_ymm, right_ymm),
            Self::VpminsbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x38,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpmaxsbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x3c,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpaddusbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xdc, destination_ymm, left_ymm, right_ymm),
            Self::VpsubusbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xd8, destination_ymm, left_ymm, right_ymm),
            Self::VpaddswYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xed, destination_ymm, left_ymm, right_ymm),
            Self::VpsubswYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xe9, destination_ymm, left_ymm, right_ymm),
            Self::VpxorYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xef, destination_ymm, left_ymm, right_ymm),
            Self::VpandYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xdb, destination_ymm, left_ymm, right_ymm),
            Self::VporYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xeb, destination_ymm, left_ymm, right_ymm),
            Self::VpminubYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xda, destination_ymm, left_ymm, right_ymm),
            Self::VpshufbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                is_256: true,
                vvvv: left_ymm,
                opcode: 0,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpmaxubYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xde, destination_ymm, left_ymm, right_ymm),
            Self::VpcmpeqbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x74, destination_ymm, left_ymm, right_ymm),
            Self::VpunpcklwdYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x61, destination_ymm, left_ymm, right_ymm),
            Self::VpunpckhwdYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x69, destination_ymm, left_ymm, right_ymm),
            Self::VpunpckldqYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x62, destination_ymm, left_ymm, right_ymm),
            Self::VpunpckhdqYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x6a, destination_ymm, left_ymm, right_ymm),
            Self::VpunpcklqdqYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x6c, destination_ymm, left_ymm, right_ymm),
            Self::VpunpckhqdqYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x6d, destination_ymm, left_ymm, right_ymm),
            Self::VpunpcklbwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x60, destination_ymm, left_ymm, right_ymm),
            Self::VpunpckhbwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x68, destination_ymm, left_ymm, right_ymm),
            Self::VpsrlwImmYmm {
                destination_ymm,
                source_ymm,
                count,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_ymm,
                opcode: 0x71,
                reg: 2,
                rm: source_ymm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsllwImmYmm {
                destination_ymm,
                source_ymm,
                count,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_ymm,
                opcode: 0x71,
                reg: 6,
                rm: source_ymm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpmullwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xd5, destination_ymm, left_ymm, right_ymm),
            Self::VpmulhwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xe5, destination_ymm, left_ymm, right_ymm),
            Self::VpmulhrswYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x0b,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpcmpeqwYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x75, destination_ymm, left_ymm, right_ymm),
            Self::VpblenddYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
                imm,
            } => Some(VexSpec {
                is_256: true,
                map: 3,
                pp: 1,
                w: false,
                vvvv: left_ymm,
                opcode: 0x02,
                reg: destination_ymm,
                rm: right_ymm,
                mem_disp: None,
                imm8: Some(imm),
            }),
            Self::VpbroadcastbYmmXmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x78,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpbroadcastwYmmXmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x79,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpbroadcastdYmmXmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x58,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpbroadcastqYmmXmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x59,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpbroadcastqYmmLoad {
                destination_ymm,
                base,
                disp,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x59,
                reg: destination_ymm,
                rm: base,
                mem_disp: Some(disp),
                imm8: None,
            }),
            Self::Vbroadcasti128Load {
                destination_ymm,
                base,
                disp,
            } => Some(VexSpec {
                is_256: true,
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x5a,
                reg: destination_ymm,
                rm: base,
                mem_disp: Some(disp),
                imm8: None,
            }),
            Self::VminpsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(0, 0x5d, destination_ymm, left_ymm, right_ymm),
            Self::VmaxpsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(0, 0x5f, destination_ymm, left_ymm, right_ymm),
            Self::VcmppsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
                predicate,
            } => {
                if predicate < 32 {
                    Some(VexSpec {
                        is_256: true,
                        map: 1,
                        pp: 0,
                        w: false,
                        vvvv: left_ymm,
                        opcode: 0xc2,
                        reg: destination_ymm,
                        rm: right_ymm,
                        mem_disp: None,
                        imm8: Some(predicate),
                    })
                } else {
                    None
                }
            }
            Self::VpsignbYmm {
                destination_ymm,
                magnitude_ymm,
                sign_ymm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                is_256: true,
                vvvv: magnitude_ymm,
                opcode: 0x08,
                reg: destination_ymm,
                rm: sign_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpcmpgtbYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x64, destination_ymm, left_ymm, right_ymm),
            Self::VpdpbusdYmm {
                accumulator_ymm,
                unsigned_bytes_ymm,
                signed_bytes_ymm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                is_256: true,
                vvvv: unsigned_bytes_ymm,
                opcode: 0x50,
                reg: accumulator_ymm,
                rm: signed_bytes_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpandnYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0xdf, destination_ymm, left_ymm, right_ymm),
            Self::VpcmpeqdYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin_256(1, 0x76, destination_ymm, left_ymm, right_ymm),
            Self::VpslldImmYmm {
                destination_ymm,
                source_ymm,
                count,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_ymm,
                opcode: 0x72,
                reg: 6,
                rm: source_ymm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::Vcvtdq2psYmm {
                destination_ymm,
                source_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 0,
                w: false,
                vvvv: 0,
                opcode: 0x5b,
                reg: destination_ymm,
                rm: source_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vcvttps2dqYmm {
                destination_ymm,
                source_ymm,
            } => Some(VexSpec {
                is_256: true,
                map: 1,
                pp: 2,
                w: false,
                vvvv: 0,
                opcode: 0x5b,
                reg: destination_ymm,
                rm: source_ymm,
                mem_disp: None,
                imm8: None,
            }),
            _ => None,
        }
    }

    pub(super) const fn encode_vex_fixed(spec: VexSpec) -> Option<([u8; 15], u8)> {
        if spec.reg >= 16 || spec.rm >= 16 || spec.vvvv >= 16 {
            return None;
        }
        if let Some(imm) = spec.imm8 {
            match spec.opcode {
                0x71 if imm >= 16 => return None,
                0x73 if (spec.reg == 3 || spec.reg == 7) && imm >= 16 => return None,
                0x73 if (spec.reg == 2 || spec.reg == 6) && imm >= 64 => return None,
                0x72 if imm >= 32 => return None,
                0xc4 | 0xc5 if imm >= 8 => return None,
                0x22 if imm >= 2 => return None,
                _ => {}
            }
        }
        let mut instruction_bytes = [0_u8; 15];
        let inv_r = ((spec.reg >> 3) ^ 1) << 7;
        let inv_vvvv = ((!spec.vvvv) & 0x0f) << 3;
        let l_bit = if spec.is_256 { 0x04 } else { 0 };
        let mut encoded_byte_count: usize = if spec.map == 1 && !spec.w && spec.rm < 8 {
            instruction_bytes[0] = 0xc5;
            instruction_bytes[1] = inv_r | inv_vvvv | l_bit | spec.pp;
            2
        } else {
            let inv_b = ((spec.rm >> 3) ^ 1) << 5;
            let first_prefix_payload_byte = inv_r | 0x40 | inv_b | spec.map;
            let w_bit = if spec.w { 0x80 } else { 0 };
            let second_prefix_payload_byte = w_bit | inv_vvvv | l_bit | spec.pp;
            instruction_bytes[0] = 0xc4;
            instruction_bytes[1] = first_prefix_payload_byte;
            instruction_bytes[2] = second_prefix_payload_byte;
            3
        };
        instruction_bytes[encoded_byte_count] = spec.opcode;
        encoded_byte_count += 1;
        let low_rm = spec.rm & 7;
        match spec.mem_disp {
            None => {
                instruction_bytes[encoded_byte_count] = 0xc0 | ((spec.reg & 7) << 3) | low_rm;
                encoded_byte_count += 1;
            }
            Some(disp) => {
                let (mode, disp_len) = if disp == 0 && low_rm != 5 {
                    (0_u8, 0_usize)
                } else if disp >= -128 && disp <= 127 {
                    (1, 1)
                } else {
                    (2, 4)
                };
                instruction_bytes[encoded_byte_count] =
                    (mode << 6) | ((spec.reg & 7) << 3) | low_rm;
                encoded_byte_count += 1;
                if low_rm == 4 {
                    instruction_bytes[encoded_byte_count] = 0x24;
                    encoded_byte_count += 1;
                }
                match disp_len {
                    0 => {}
                    1 => {
                        instruction_bytes[encoded_byte_count] = (disp as i8) as u8;
                        encoded_byte_count += 1;
                    }
                    4 => {
                        let [d0, d1, d2, d3] = disp.to_le_bytes();
                        instruction_bytes[encoded_byte_count] = d0;
                        instruction_bytes[encoded_byte_count + 1] = d1;
                        instruction_bytes[encoded_byte_count + 2] = d2;
                        instruction_bytes[encoded_byte_count + 3] = d3;
                        encoded_byte_count += 4;
                    }
                    _ => unreachable!(),
                }
            }
        }
        if let Some(imm) = spec.imm8 {
            instruction_bytes[encoded_byte_count] = imm;
            encoded_byte_count += 1;
        }
        Some((instruction_bytes, encoded_byte_count as u8))
    }
}
