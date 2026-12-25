// Conservative AArch64 32-bit instruction decoder and encoder helpers for
// post-allocation load/store pairing, post-index folding, and local list
// scheduling; unrecognized opcodes decode as `DecodedInsn::BARRIER` so atomics,
// syscalls, and control flow are never reordered or paired.

use selected_instruction_analyses::simd_cost::MicroarchModel;
use selected_instructions::InstructionSchedulingClass;

/// Compact physical register bitmask shared by AArch64 and x86-64 decoders.
///
/// Bit layout:
/// - `0..=30`: GPR `x0..=x30` (on x86-64: `0..=15` for `rax..=r15`)
/// - `31`: `SP` (distinct from `XZR`, which is never set)
/// - `32..=63`: SIMD/FP `v0..=v31` (on x86-64: `32..=47` for `xmm0..=xmm15`)
/// - `64`: condition flags (`NZCV` on AArch64, `RFLAGS` on x86-64)
pub(crate) type RegMask = u128;

pub(crate) const REG_SP: RegMask = 1_u128 << 31;
pub(crate) const REG_FLAGS: RegMask = 1_u128 << 64;

#[inline]
pub(crate) const fn gpr_or_zr(reg: u32) -> RegMask {
    if reg < 31 { 1_u128 << reg } else { 0 }
}

#[inline]
pub(crate) const fn gpr_or_sp(reg: u32) -> RegMask {
    if reg < 31 { 1_u128 << reg } else { REG_SP }
}

#[inline]
pub(crate) const fn simd_reg(reg: u32) -> RegMask {
    1_u128 << (32 + (reg & 31))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum MemLoc {
    /// `[base + offset]` with access width `size` bytes.
    BaseOffset { base: u8, offset: i64, size: u8 },
    /// Indexed or otherwise non-constant memory address (conservatively aliases everything).
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum MemAccess {
    None,
    Load(MemLoc),
    Store(MemLoc),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct DecodedInsn {
    pub reads: RegMask,  // Physical registers and flags read by this instruction.
    pub writes: RegMask, // Physical registers and flags written by this instruction.
    pub mem: MemAccess, // Memory access classification; `Unknown` conservatively aliases all memory.
    pub latency: u16,   // Estimated issue-to-use latency in cycles for list scheduling.
    pub scheduling_class: InstructionSchedulingClass, // Hardware execution/scheduling class for port-pressure modeling.
    pub is_barrier: bool, // When true, neither side may reorder or pair across this instruction.
}

impl DecodedInsn {
    pub(crate) const BARRIER: Self = Self {
        reads: 0,
        writes: 0,
        mem: MemAccess::None,
        latency: 1,
        scheduling_class: InstructionSchedulingClass::CallOrBarrier,
        is_barrier: true,
    };

    #[inline]
    pub(crate) const fn pure(reads: RegMask, writes: RegMask, latency: u16) -> Self {
        Self {
            reads,
            writes,
            mem: MemAccess::None,
            latency,
            scheduling_class: InstructionSchedulingClass::ScalarAlu,
            is_barrier: false,
        }
    }

    #[inline]
    pub(crate) const fn pure_classed(
        reads: RegMask,
        writes: RegMask,
        scheduling_class: InstructionSchedulingClass,
        model: &MicroarchModel,
    ) -> Self {
        Self {
            reads,
            writes,
            mem: MemAccess::None,
            latency: model.entry(scheduling_class).latency_cycles,
            scheduling_class,
            is_barrier: false,
        }
    }

    #[inline]
    pub(crate) const fn memory_classed(
        reads: RegMask,
        writes: RegMask,
        mem: MemAccess,
        scheduling_class: InstructionSchedulingClass,
        model: &MicroarchModel,
    ) -> Self {
        Self {
            reads,
            writes,
            mem,
            latency: model.entry(scheduling_class).latency_cycles,
            scheduling_class,
            is_barrier: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SingleRegClass {
    X,
    W,
    H,
    B,
    D,
    S,
    Q,
}

impl SingleRegClass {
    pub(crate) const fn size_bytes(self) -> u8 {
        match self {
            Self::B => 1,
            Self::H => 2,
            Self::W | Self::S => 4,
            Self::X | Self::D => 8,
            Self::Q => 16,
        }
    }

    pub(crate) const fn is_gpr(self) -> bool {
        matches!(self, Self::X | Self::W | Self::H | Self::B)
    }

    pub(crate) const fn pair_class(self) -> Option<PairRegClass> {
        match self {
            Self::X => Some(PairRegClass::X),
            Self::D => Some(PairRegClass::D),
            Self::Q => Some(PairRegClass::Q),
            Self::W => Some(PairRegClass::W),
            Self::S => Some(PairRegClass::S),
            Self::H | Self::B => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairRegClass {
    W,
    S,
    X,
    D,
    Q,
}

impl PairRegClass {
    pub(crate) const fn stride_bytes(self) -> i64 {
        match self {
            Self::W | Self::S => 4,
            Self::X | Self::D => 8,
            Self::Q => 16,
        }
    }

    pub(crate) const fn stride_shift(self) -> u32 {
        match self {
            Self::W | Self::S => 2,
            Self::X | Self::D => 3,
            Self::Q => 4,
        }
    }

    pub(crate) const fn is_gpr(self) -> bool {
        matches!(self, Self::X | Self::W)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SingleMemOp {
    pub is_load: bool,
    pub class: SingleRegClass,
    pub rt: u32,
    pub rn: u32,
    pub offset: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PairMemOp {
    pub is_load: bool,
    pub class: PairRegClass,
    pub rt1: u32,
    pub rt2: u32,
    pub rn: u32,
    pub offset: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct AddSubImm {
    pub rd: u32,
    pub rn: u32,
    pub delta: i64,
}

#[inline]
pub(crate) fn read_u32_le(bytes: &[u8]) -> Option<u32> {
    let array: [u8; 4] = bytes.try_into().ok()?;
    Some(u32::from_le_bytes(array))
}

#[inline]
fn sign_extend(value: u32, bits: u32) -> i64 {
    let shift = 32 - bits;
    (((value << shift) as i32) >> shift) as i64
}

/// Match an AArch64 unsigned-offset (`ldr`/`str [rn, #pimm]`) or unscaled
/// (`ldur`/`stur [rn, #simm9]`) single-register load or store.
pub(crate) fn match_single_mem_op(word: u32) -> Option<SingleMemOp> {
    let rt = word & 0x1f;
    let rn = (word >> 5) & 0x1f;
    let imm12 = ((word >> 10) & 0xfff) as i64;
    match word & 0xffc0_0000 {
        0xf940_0000 => {
            return Some(SingleMemOp {
                is_load: true,
                class: SingleRegClass::X,
                rt,
                rn,
                offset: imm12 * 8,
            });
        }
        0xf900_0000 => {
            return Some(SingleMemOp {
                is_load: false,
                class: SingleRegClass::X,
                rt,
                rn,
                offset: imm12 * 8,
            });
        }
        0xb940_0000 => {
            return Some(SingleMemOp {
                is_load: true,
                class: SingleRegClass::W,
                rt,
                rn,
                offset: imm12 * 4,
            });
        }
        0xb900_0000 => {
            return Some(SingleMemOp {
                is_load: false,
                class: SingleRegClass::W,
                rt,
                rn,
                offset: imm12 * 4,
            });
        }
        0x7940_0000 => {
            return Some(SingleMemOp {
                is_load: true,
                class: SingleRegClass::H,
                rt,
                rn,
                offset: imm12 * 2,
            });
        }
        0x7900_0000 => {
            return Some(SingleMemOp {
                is_load: false,
                class: SingleRegClass::H,
                rt,
                rn,
                offset: imm12 * 2,
            });
        }
        0x3940_0000 => {
            return Some(SingleMemOp {
                is_load: true,
                class: SingleRegClass::B,
                rt,
                rn,
                offset: imm12,
            });
        }
        0x3900_0000 => {
            return Some(SingleMemOp {
                is_load: false,
                class: SingleRegClass::B,
                rt,
                rn,
                offset: imm12,
            });
        }
        0xfd40_0000 => {
            return Some(SingleMemOp {
                is_load: true,
                class: SingleRegClass::D,
                rt,
                rn,
                offset: imm12 * 8,
            });
        }
        0xfd00_0000 => {
            return Some(SingleMemOp {
                is_load: false,
                class: SingleRegClass::D,
                rt,
                rn,
                offset: imm12 * 8,
            });
        }
        0xbd40_0000 => {
            return Some(SingleMemOp {
                is_load: true,
                class: SingleRegClass::S,
                rt,
                rn,
                offset: imm12 * 4,
            });
        }
        0xbd00_0000 => {
            return Some(SingleMemOp {
                is_load: false,
                class: SingleRegClass::S,
                rt,
                rn,
                offset: imm12 * 4,
            });
        }
        0x3dc0_0000 => {
            return Some(SingleMemOp {
                is_load: true,
                class: SingleRegClass::Q,
                rt,
                rn,
                offset: imm12 * 16,
            });
        }
        0x3d80_0000 => {
            return Some(SingleMemOp {
                is_load: false,
                class: SingleRegClass::Q,
                rt,
                rn,
                offset: imm12 * 16,
            });
        }
        _ => {}
    }

    let simm9 = sign_extend((word >> 12) & 0x1ff, 9);
    match word & 0xffe0_0c00 {
        0xf840_0000 => Some(SingleMemOp {
            is_load: true,
            class: SingleRegClass::X,
            rt,
            rn,
            offset: simm9,
        }),
        0xf800_0000 => Some(SingleMemOp {
            is_load: false,
            class: SingleRegClass::X,
            rt,
            rn,
            offset: simm9,
        }),
        0xb840_0000 => Some(SingleMemOp {
            is_load: true,
            class: SingleRegClass::W,
            rt,
            rn,
            offset: simm9,
        }),
        0xb800_0000 => Some(SingleMemOp {
            is_load: false,
            class: SingleRegClass::W,
            rt,
            rn,
            offset: simm9,
        }),
        0x7840_0000 => Some(SingleMemOp {
            is_load: true,
            class: SingleRegClass::H,
            rt,
            rn,
            offset: simm9,
        }),
        0x7800_0000 => Some(SingleMemOp {
            is_load: false,
            class: SingleRegClass::H,
            rt,
            rn,
            offset: simm9,
        }),
        0x3840_0000 => Some(SingleMemOp {
            is_load: true,
            class: SingleRegClass::B,
            rt,
            rn,
            offset: simm9,
        }),
        0x3800_0000 => Some(SingleMemOp {
            is_load: false,
            class: SingleRegClass::B,
            rt,
            rn,
            offset: simm9,
        }),
        0xfc40_0000 => Some(SingleMemOp {
            is_load: true,
            class: SingleRegClass::D,
            rt,
            rn,
            offset: simm9,
        }),
        0xfc00_0000 => Some(SingleMemOp {
            is_load: false,
            class: SingleRegClass::D,
            rt,
            rn,
            offset: simm9,
        }),
        0xbc40_0000 => Some(SingleMemOp {
            is_load: true,
            class: SingleRegClass::S,
            rt,
            rn,
            offset: simm9,
        }),
        0xbc00_0000 => Some(SingleMemOp {
            is_load: false,
            class: SingleRegClass::S,
            rt,
            rn,
            offset: simm9,
        }),
        0x3cc0_0000 => Some(SingleMemOp {
            is_load: true,
            class: SingleRegClass::Q,
            rt,
            rn,
            offset: simm9,
        }),
        0x3c80_0000 => Some(SingleMemOp {
            is_load: false,
            class: SingleRegClass::Q,
            rt,
            rn,
            offset: simm9,
        }),
        _ => None,
    }
}

/// Match an AArch64 signed-offset `ldp`/`stp` (`[rn, #simm7*scale]`).
pub(crate) fn match_signed_offset_pair_op(word: u32) -> Option<PairMemOp> {
    let rt1 = word & 0x1f;
    let rn = (word >> 5) & 0x1f;
    let rt2 = (word >> 10) & 0x1f;
    let simm7 = sign_extend((word >> 15) & 0x7f, 7);
    let (is_load, class) = match word & 0xffc0_0000 {
        0x2940_0000 => (true, PairRegClass::W),
        0x2900_0000 => (false, PairRegClass::W),
        0x2d40_0000 => (true, PairRegClass::S),
        0x2d00_0000 => (false, PairRegClass::S),
        0xa940_0000 => (true, PairRegClass::X),
        0xa900_0000 => (false, PairRegClass::X),
        0x6d40_0000 => (true, PairRegClass::D),
        0x6d00_0000 => (false, PairRegClass::D),
        0xad40_0000 => (true, PairRegClass::Q),
        0xad00_0000 => (false, PairRegClass::Q),
        _ => return None,
    };
    Some(PairMemOp {
        is_load,
        class,
        rt1,
        rt2,
        rn,
        offset: simm7 * class.stride_bytes(),
    })
}

/// Match 64-bit non-flag-setting `add xd, xn, #imm12` or `sub xd, xn, #imm12` (unshifted).
pub(crate) fn match_add_sub_imm64(word: u32) -> Option<AddSubImm> {
    let opcode = word & 0xffc0_0000;
    let is_sub = match opcode {
        0x9100_0000 => false,
        0xd100_0000 => true,
        _ => return None,
    };
    let imm12 = ((word >> 10) & 0xfff) as i64;
    let rd = word & 0x1f;
    let rn = (word >> 5) & 0x1f;
    let delta = if is_sub { -imm12 } else { imm12 };
    Some(AddSubImm { rd, rn, delta })
}

/// Encode signed-offset `ldp`/`stp rt1, rt2, [rn, #offset]`.
pub(crate) fn encode_ldp_stp(
    is_load: bool,
    class: PairRegClass,
    rt1: u32,
    rt2: u32,
    rn: u32,
    offset: i64,
) -> Option<u32> {
    if rt1 >= 32 || rt2 >= 32 || rn >= 32 || (is_load && rt1 == rt2) {
        return None;
    }
    let shift = class.stride_shift();
    if (offset & ((1_i64 << shift) - 1)) != 0 {
        return None;
    }
    let scaled = offset >> shift;
    if !(-64..=63).contains(&scaled) {
        return None;
    }
    let imm7 = (scaled as u32) & 0x7f;
    let base_op = match (is_load, class) {
        (true, PairRegClass::W) => 0x2940_0000,
        (false, PairRegClass::W) => 0x2900_0000,
        (true, PairRegClass::S) => 0x2d40_0000,
        (false, PairRegClass::S) => 0x2d00_0000,
        (true, PairRegClass::X) => 0xa940_0000,
        (false, PairRegClass::X) => 0xa900_0000,
        (true, PairRegClass::D) => 0x6d40_0000,
        (false, PairRegClass::D) => 0x6d00_0000,
        (true, PairRegClass::Q) => 0xad40_0000,
        (false, PairRegClass::Q) => 0xad00_0000,
    };
    Some(base_op | (imm7 << 15) | ((rt2 & 0x1f) << 10) | ((rn & 0x1f) << 5) | (rt1 & 0x1f))
}

/// Encode post-index `ldr`/`str rt, [rn], #delta` for `delta` in `[-256, 255]`.
pub(crate) fn encode_post_index_single(
    is_load: bool,
    class: SingleRegClass,
    rt: u32,
    rn: u32,
    delta: i64,
) -> Option<u32> {
    if rt >= 32 || rn >= 32 || (class.is_gpr() && rn != 31 && rt == rn) {
        return None;
    }
    if !(-256..=255).contains(&delta) {
        return None;
    }
    let imm9 = (delta as u32) & 0x1ff;
    let base_op = match (is_load, class) {
        (true, SingleRegClass::X) => 0xf840_0400,
        (false, SingleRegClass::X) => 0xf800_0400,
        (true, SingleRegClass::W) => 0xb840_0400,
        (false, SingleRegClass::W) => 0xb800_0400,
        (true, SingleRegClass::H) => 0x7840_0400,
        (false, SingleRegClass::H) => 0x7800_0400,
        (true, SingleRegClass::B) => 0x3840_0400,
        (false, SingleRegClass::B) => 0x3800_0400,
        (true, SingleRegClass::D) => 0xfc40_0400,
        (false, SingleRegClass::D) => 0xfc00_0400,
        (true, SingleRegClass::S) => 0xbc40_0400,
        (false, SingleRegClass::S) => 0xbc00_0400,
        (true, SingleRegClass::Q) => 0x3cc0_0400,
        (false, SingleRegClass::Q) => 0x3c80_0400,
    };
    Some(base_op | (imm9 << 12) | ((rn & 0x1f) << 5) | (rt & 0x1f))
}

/// Encode post-index `ldp`/`stp rt1, rt2, [rn], #delta`.
pub(crate) fn encode_post_index_pair(
    is_load: bool,
    class: PairRegClass,
    rt1: u32,
    rt2: u32,
    rn: u32,
    delta: i64,
) -> Option<u32> {
    if rt1 >= 32
        || rt2 >= 32
        || rn >= 32
        || (is_load && rt1 == rt2)
        || (class.is_gpr() && rn != 31 && (rt1 == rn || rt2 == rn))
    {
        return None;
    }
    let shift = class.stride_shift();
    if (delta & ((1_i64 << shift) - 1)) != 0 {
        return None;
    }
    let scaled = delta >> shift;
    if !(-64..=63).contains(&scaled) {
        return None;
    }
    let imm7 = (scaled as u32) & 0x7f;
    let base_op = match (is_load, class) {
        (true, PairRegClass::W) => 0x28c0_0000,
        (false, PairRegClass::W) => 0x2880_0000,
        (true, PairRegClass::S) => 0x2cc0_0000,
        (false, PairRegClass::S) => 0x2c80_0000,
        (true, PairRegClass::X) => 0xa8c0_0000,
        (false, PairRegClass::X) => 0xa880_0000,
        (true, PairRegClass::D) => 0x6cc0_0000,
        (false, PairRegClass::D) => 0x6c80_0000,
        (true, PairRegClass::Q) => 0xacc0_0000,
        (false, PairRegClass::Q) => 0xac80_0000,
    };
    Some(base_op | (imm7 << 15) | ((rt2 & 0x1f) << 10) | ((rn & 0x1f) << 5) | (rt1 & 0x1f))
}

/// Decode a 32-bit AArch64 instruction into its physical register footprint,
/// memory access classification, and issue latency from the default AArch64 `MicroarchModel`.
pub(crate) fn decode_aarch64(word: u32) -> DecodedInsn {
    decode_aarch64_for_model(word, &MicroarchModel::APPLE_M4)
}

/// Decode a 32-bit AArch64 instruction against a specific `MicroarchModel`.
pub(crate) fn decode_aarch64_for_model(word: u32, model: &MicroarchModel) -> DecodedInsn {
    if let Some(mem_op) = match_single_mem_op(word) {
        let rt_mask = if mem_op.class.is_gpr() {
            gpr_or_zr(mem_op.rt)
        } else {
            simd_reg(mem_op.rt)
        };
        let rn_mask = gpr_or_sp(mem_op.rn);
        let loc = MemLoc::BaseOffset {
            base: mem_op.rn as u8,
            offset: mem_op.offset,
            size: mem_op.class.size_bytes(),
        };
        let class = match (mem_op.is_load, mem_op.class.is_gpr()) {
            (true, true) => InstructionSchedulingClass::ScalarLoad,
            (true, false) => InstructionSchedulingClass::VecLoad,
            (false, true) => InstructionSchedulingClass::ScalarStore,
            (false, false) => InstructionSchedulingClass::VecStore,
        };
        return if mem_op.is_load {
            DecodedInsn::memory_classed(rn_mask, rt_mask, MemAccess::Load(loc), class, model)
        } else {
            DecodedInsn::memory_classed(rn_mask | rt_mask, 0, MemAccess::Store(loc), class, model)
        };
    }

    // Signed-extend load unsigned-offset (ldrsw/ldrsh/ldrsb).
    if matches!(
        word & 0xffc0_0000,
        0xb980_0000 | 0x7980_0000 | 0x79c0_0000 | 0x3980_0000 | 0x39c0_0000
    ) {
        let rt = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let imm12 = ((word >> 10) & 0xfff) as i64;
        let size = match (word >> 30) & 3 {
            0 => 1_u8,
            1 => 2_u8,
            _ => 4_u8,
        };
        return DecodedInsn::memory_classed(
            gpr_or_sp(rn),
            gpr_or_zr(rt),
            MemAccess::Load(MemLoc::BaseOffset {
                base: rn as u8,
                offset: imm12 * i64::from(size),
                size,
            }),
            InstructionSchedulingClass::ScalarLoad,
            model,
        );
    }

    // Post-index / pre-index single load/store (writes back Rn).
    let idx_bits = word & 0x0000_0c00;
    if idx_bits == 0x0400 || idx_bits == 0x0c00 {
        let maybe_kind = match word & 0xffe0_0000 {
            0xf840_0000 | 0xb840_0000 | 0x7840_0000 | 0x3840_0000 => Some((true, true)),
            0xf800_0000 | 0xb800_0000 | 0x7800_0000 | 0x3800_0000 => Some((false, true)),
            0xfc40_0000 | 0xbc40_0000 | 0x3cc0_0000 => Some((true, false)),
            0xfc00_0000 | 0xbc00_0000 | 0x3c80_0000 => Some((false, false)),
            _ => None,
        };
        if let Some((is_load, is_gpr)) = maybe_kind {
            let rt = word & 0x1f;
            let rn = (word >> 5) & 0x1f;
            let rt_mask = if is_gpr { gpr_or_zr(rt) } else { simd_reg(rt) };
            let rn_mask = gpr_or_sp(rn);
            let class = match (is_load, is_gpr) {
                (true, true) => InstructionSchedulingClass::ScalarLoad,
                (true, false) => InstructionSchedulingClass::VecLoad,
                (false, true) => InstructionSchedulingClass::ScalarStore,
                (false, false) => InstructionSchedulingClass::VecStore,
            };
            return if is_load {
                DecodedInsn::memory_classed(
                    rn_mask,
                    rt_mask | rn_mask,
                    MemAccess::Load(MemLoc::Unknown),
                    class,
                    model,
                )
            } else {
                DecodedInsn::memory_classed(
                    rn_mask | rt_mask,
                    rn_mask,
                    MemAccess::Store(MemLoc::Unknown),
                    class,
                    model,
                )
            };
        }
    }

    // Signed-offset ldp/stp.
    if let Some(mem_op) = match_signed_offset_pair_op(word) {
        let rt_mask = if mem_op.class.is_gpr() {
            gpr_or_zr(mem_op.rt1) | gpr_or_zr(mem_op.rt2)
        } else {
            simd_reg(mem_op.rt1) | simd_reg(mem_op.rt2)
        };
        let rn_mask = gpr_or_sp(mem_op.rn);
        let loc = MemLoc::BaseOffset {
            base: mem_op.rn as u8,
            offset: mem_op.offset,
            size: (mem_op.class.stride_bytes() * 2) as u8,
        };
        let class = match (mem_op.is_load, mem_op.class.is_gpr()) {
            (true, true) => InstructionSchedulingClass::ScalarLoad,
            (true, false) => InstructionSchedulingClass::VecLoad,
            (false, true) => InstructionSchedulingClass::ScalarStore,
            (false, false) => InstructionSchedulingClass::VecStore,
        };
        return if mem_op.is_load {
            DecodedInsn::memory_classed(rn_mask, rt_mask, MemAccess::Load(loc), class, model)
        } else {
            DecodedInsn::memory_classed(rn_mask | rt_mask, 0, MemAccess::Store(loc), class, model)
        };
    }

    // Post-index ldp/stp.
    if matches!(
        word & 0xffc0_0000,
        0x28c0_0000
            | 0x2880_0000
            | 0x2cc0_0000
            | 0x2c80_0000
            | 0xa8c0_0000
            | 0xa880_0000
            | 0x6cc0_0000
            | 0x6c80_0000
            | 0xacc0_0000
            | 0xac80_0000
    ) {
        let rt1 = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let rt2 = (word >> 10) & 0x1f;
        let is_load = (word & 0x0040_0000) != 0;
        let is_gpr = (word & 0x0400_0000) == 0;
        let rt_mask = if is_gpr {
            gpr_or_zr(rt1) | gpr_or_zr(rt2)
        } else {
            simd_reg(rt1) | simd_reg(rt2)
        };
        let rn_mask = gpr_or_sp(rn);
        let class = match (is_load, is_gpr) {
            (true, true) => InstructionSchedulingClass::ScalarLoad,
            (true, false) => InstructionSchedulingClass::VecLoad,
            (false, true) => InstructionSchedulingClass::ScalarStore,
            (false, false) => InstructionSchedulingClass::VecStore,
        };
        return if is_load {
            DecodedInsn::memory_classed(
                rn_mask,
                rt_mask | rn_mask,
                MemAccess::Load(MemLoc::Unknown),
                class,
                model,
            )
        } else {
            DecodedInsn::memory_classed(
                rn_mask | rt_mask,
                rn_mask,
                MemAccess::Store(MemLoc::Unknown),
                class,
                model,
            )
        };
    }

    // Register-offset loads/stores (`ldr/str rt, [rn, rm, ...]`).
    // Bit 14 (`option[1]`) must be set (`UXTW`/`LSL`/`SXTW`/`SXTX`); `bit 14 == 0` is unallocated.
    if (word & 0x3b20_4c00) == 0x3820_4800 {
        let rt = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        let is_simd = (word & 0x0400_0000) != 0;
        let size = word >> 30;
        let opc = (word >> 22) & 3;
        if (!is_simd && size == 3 && opc == 2) || (is_simd && size != 0 && opc >= 2) {
            // `prfm` (prefetch memory) and unallocated SIMD size/opc combinations fail closed.
            return DecodedInsn::BARRIER;
        }
        let is_load = if is_simd {
            opc == 1 || opc == 3
        } else {
            opc != 0
        };
        let rt_mask = if is_simd { simd_reg(rt) } else { gpr_or_zr(rt) };
        let addr_reads = gpr_or_sp(rn) | gpr_or_zr(rm);
        let class = match (is_load, is_simd) {
            (true, false) => InstructionSchedulingClass::ScalarLoad,
            (true, true) => InstructionSchedulingClass::VecLoad,
            (false, false) => InstructionSchedulingClass::ScalarStore,
            (false, true) => InstructionSchedulingClass::VecStore,
        };
        return if is_load {
            DecodedInsn::memory_classed(
                addr_reads,
                rt_mask,
                MemAccess::Load(MemLoc::Unknown),
                class,
                model,
            )
        } else {
            DecodedInsn::memory_classed(
                addr_reads | rt_mask,
                0,
                MemAccess::Store(MemLoc::Unknown),
                class,
                model,
            )
        };
    }

    // Add/Sub immediate (`add`/`adds`/`sub`/`subs`).
    if (word & 0x1f80_0000) == 0x1100_0000 && ((word >> 22) & 3) <= 1 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let sets_flags = (word & 0x2000_0000) != 0;
        let writes = if sets_flags {
            gpr_or_zr(rd) | REG_FLAGS
        } else {
            gpr_or_sp(rd)
        };
        return DecodedInsn::pure_classed(
            gpr_or_sp(rn),
            writes,
            InstructionSchedulingClass::ScalarAlu,
            model,
        );
    }

    // Add/Sub shifted register (`add`/`adds`/`sub`/`subs`).
    if (word & 0x1f20_0000) == 0x0b00_0000 && ((word >> 22) & 3) != 3 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        let sets_flags = (word & 0x2000_0000) != 0;
        let writes = gpr_or_zr(rd) | if sets_flags { REG_FLAGS } else { 0 };
        let is_shifted = ((word >> 10) & 0x3f) != 0;
        let class = if is_shifted {
            InstructionSchedulingClass::ScalarShiftedAlu
        } else {
            InstructionSchedulingClass::ScalarAlu
        };
        return DecodedInsn::pure_classed(gpr_or_zr(rn) | gpr_or_zr(rm), writes, class, model);
    }

    // Logical shifted register (`and`/`orr`/`eor`/`ands`/`mov`).
    if (word & 0x1f00_0000) == 0x0a00_0000 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        let sets_flags = ((word >> 29) & 3) == 3;
        let writes = gpr_or_zr(rd) | if sets_flags { REG_FLAGS } else { 0 };
        return DecodedInsn::pure_classed(
            gpr_or_zr(rn) | gpr_or_zr(rm),
            writes,
            InstructionSchedulingClass::ScalarAlu,
            model,
        );
    }

    // Logical immediate (`and`/`orr`/`eor`/`ands`; `sf == 0 && N == 1` is unallocated).
    if (word & 0x1f80_0000) == 0x1200_0000 && (word & 0x8040_0000) != 0x0040_0000 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let sets_flags = ((word >> 29) & 3) == 3;
        let writes = if sets_flags {
            gpr_or_zr(rd) | REG_FLAGS
        } else {
            gpr_or_sp(rd)
        };
        return DecodedInsn::pure_classed(
            gpr_or_zr(rn),
            writes,
            InstructionSchedulingClass::ScalarAlu,
            model,
        );
    }

    // Move wide immediate (`movz`/`movn`/`movk`; `sf == 0 && hw >= 2` is unallocated).
    if (word & 0x1f80_0000) == 0x1280_0000 && (word & 0x8040_0000) != 0x0040_0000 {
        let rd = word & 0x1f;
        let opc = (word >> 29) & 3;
        if opc == 1 {
            return DecodedInsn::BARRIER;
        }
        let reads = if opc == 3 { gpr_or_zr(rd) } else { 0 };
        return DecodedInsn::pure_classed(
            reads,
            gpr_or_zr(rd),
            InstructionSchedulingClass::ScalarMove,
            model,
        );
    }

    // Bitfield (`sbfm`/`bfm`/`ubfm`, includes `lsl`/`lsr`/`asr`/`uxtb`/`sxtw`; `sf != N` is unallocated).
    if (word & 0x1f80_0000) == 0x1300_0000 && ((word >> 31) & 1) == ((word >> 22) & 1) {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let opc = (word >> 29) & 3;
        if opc == 3 {
            return DecodedInsn::BARRIER;
        }
        let reads = gpr_or_zr(rn) | if opc == 1 { gpr_or_zr(rd) } else { 0 };
        return DecodedInsn::pure_classed(
            reads,
            gpr_or_zr(rd),
            InstructionSchedulingClass::ScalarShift,
            model,
        );
    }

    // Data-processing 2-source (`udiv`/`sdiv`/`lslv`/`lsrv`/`asrv`/`rorv`).
    // Require `op = 0, S = 0` (`0x7fe0_0000`) and a known pure opcode so flag-setting
    // extensions (such as `subps`) and unmodeled opcodes fail closed as barriers.
    if (word & 0x7fe0_0000) == 0x1ac0_0000 {
        let opcode = (word >> 10) & 0x3f;
        if !matches!(opcode, 2 | 3 | 8..=11) {
            return DecodedInsn::BARRIER;
        }
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        let class = if opcode == 2 || opcode == 3 {
            InstructionSchedulingClass::ScalarDiv
        } else {
            InstructionSchedulingClass::ScalarShift
        };
        return DecodedInsn::pure_classed(
            gpr_or_zr(rn) | gpr_or_zr(rm),
            gpr_or_zr(rd),
            class,
            model,
        );
    }

    // Data-processing 3-source (`madd`/`msub`/`mul`/`smaddl`/`umaddl`/`smulh`/`umulh`).
    if (word & 0x7f00_0000) == 0x1b00_0000 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let ra = (word >> 10) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        return DecodedInsn::pure_classed(
            gpr_or_zr(rn) | gpr_or_zr(rm) | gpr_or_zr(ra),
            gpr_or_zr(rd),
            InstructionSchedulingClass::ScalarMadd,
            model,
        );
    }

    // Conditional select (`csel`/`csinc`/`csinv`/`csneg`/`cset`).
    if (word & 0x3fe0_0800) == 0x1a80_0000 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        return DecodedInsn::pure_classed(
            gpr_or_zr(rn) | gpr_or_zr(rm) | REG_FLAGS,
            gpr_or_zr(rd),
            InstructionSchedulingClass::ScalarSelect,
            model,
        );
    }

    // Scalar FP 2-source (`fmul`/`fdiv`/`fadd`/`fsub`/`fmax`/`fmin`).
    if (word & 0xff20_0c00) == 0x1e20_0800 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        let opcode = (word >> 12) & 0xf;
        let class = match opcode {
            0 | 8 => InstructionSchedulingClass::ScalarFpMul, // fmul / fnmul
            1 => InstructionSchedulingClass::ScalarFpDiv,     // fdiv
            _ => InstructionSchedulingClass::ScalarFpAlu,
        };
        return DecodedInsn::pure_classed(simd_reg(rn) | simd_reg(rm), simd_reg(rd), class, model);
    }

    // Scalar FP 3-source (`fmadd`/`fmsub`/`fnmadd`/`fnmsub`).
    if (word & 0xff00_0000) == 0x1f00_0000 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let ra = (word >> 10) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        return DecodedInsn::pure_classed(
            simd_reg(rn) | simd_reg(rm) | simd_reg(ra),
            simd_reg(rd),
            InstructionSchedulingClass::ScalarFpFma,
            model,
        );
    }

    // Scalar FP compare (`fcmp`).
    if (word & 0xff20_fc07) == 0x1e20_2000 {
        let rn = (word >> 5) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        let is_zero = (word & 0x0000_0008) != 0;
        let reads = simd_reg(rn) | if is_zero { 0 } else { simd_reg(rm) };
        return DecodedInsn::pure_classed(
            reads,
            REG_FLAGS,
            InstructionSchedulingClass::ScalarFpAlu,
            model,
        );
    }

    // AdvSIMD modified-immediate MOVI (`movi.8b`/`16b`/`d`/`2d` with cmode=1110,
    // and unshifted `movi.2s`/`4s` with op=0, cmode=0000): pure write, zero reads.
    if (word & 0x9ff8_fc00) == 0x0f00_e400 || (word & 0xbff8_fc00) == 0x0f00_0400 {
        let rd = word & 0x1f;
        return DecodedInsn::pure_classed(
            0,
            simd_reg(rd),
            InstructionSchedulingClass::VecIntAlu,
            model,
        );
    }

    // DUP (general) broadcasts a W or X register into a vector.
    if word & 0xbfe0_fc00 == 0x0e00_0c00
        && matches!((word >> 16) & 31, 1 | 2 | 4 | 8)
        && (word & (1 << 19) == 0 || word & (1 << 30) != 0)
    {
        return DecodedInsn::pure_classed(
            gpr_or_zr((word >> 5) & 31),
            simd_reg(word & 31),
            InstructionSchedulingClass::VecGprTransfer,
            model,
        );
    }

    // Scalar FP/SIMD <-> GPR lane transfers (`fmov x/w, d/s`, `fmov d/s, x/w`,
    // `mov x, v.d[1]`, `ins v.d[1], x`).
    if matches!(word & 0xffff_fc00, 0x9e66_0000 | 0x1e26_0000 | 0x4e18_3c00) {
        return DecodedInsn::pure_classed(
            simd_reg((word >> 5) & 31),
            gpr_or_zr(word & 31),
            InstructionSchedulingClass::VecGprTransfer,
            model,
        );
    }
    if matches!(word & 0xffff_fc00, 0x9e67_0000 | 0x1e27_0000) {
        return DecodedInsn::pure_classed(
            gpr_or_zr((word >> 5) & 31),
            simd_reg(word & 31),
            InstructionSchedulingClass::VecGprTransfer,
            model,
        );
    }
    if (word & 0xffff_fc00) == 0x4e18_1c00 {
        let rd = word & 31;
        return DecodedInsn::pure_classed(
            gpr_or_zr((word >> 5) & 31) | simd_reg(rd),
            simd_reg(rd),
            InstructionSchedulingClass::VecGprTransfer,
            model,
        );
    }

    // ASIMD / NEON 3-same (`add`/`sub`/`mul`/`mla`/`bsl`/`bit`/`bif`/`saba`/`uaba`/`fadd`/`fmul`/`fmla`).
    if (word & 0x9f20_0400) == 0x0e20_0400 {
        let rd = word & 0x1f;
        let rn = (word >> 5) & 0x1f;
        let rm = (word >> 16) & 0x1f;
        let u_bit = (word & 0x2000_0000) != 0;
        let size = (word >> 22) & 3;
        let opcode = (word >> 11) & 0x1f;
        // `saba`/`uaba` (0x0f), `mla`/`mls` (0x12), `fmla`/`fmls` (0x19), and `bsl`/`bit`/`bif` (U=1, size!=0, 0x03) read Rd.
        let is_accum =
            matches!(opcode, 0x0f | 0x12 | 0x19) || (opcode == 0x03 && u_bit && size != 0);
        let class = match opcode {
            0x12 => InstructionSchedulingClass::VecMlaI32,
            0x13 | 0x1b => InstructionSchedulingClass::VecMulI32,
            0x19 => InstructionSchedulingClass::VecFpFma,
            _ => InstructionSchedulingClass::VecIntAlu,
        };
        let reads = simd_reg(rn) | simd_reg(rm) | if is_accum { simd_reg(rd) } else { 0 };
        return DecodedInsn::pure_classed(reads, simd_reg(rd), class, model);
    }

    DecodedInsn::BARRIER
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn register_offset_decoder_rejects_unallocated_option_and_simd_opc() {
        // Valid: `ldr x0, [x1, x2, lsl #3]` (option=011, S=1 -> bit 14 set)
        let ldr_x = 0xf862_7820u32;
        let decoded = decode_aarch64(ldr_x);
        assert!(!decoded.is_barrier);
        assert_eq!(decoded.writes, gpr_or_zr(0));
        assert_eq!(decoded.reads, gpr_or_sp(1) | gpr_or_zr(2));

        // Valid: `ldr q0, [x1, x2, lsl #4]` (size=00, V=1, opc=11, option=011)
        let ldr_q = 0x3ce2_7820u32;
        let decoded_q = decode_aarch64(ldr_q);
        assert!(!decoded_q.is_barrier);
        assert_eq!(decoded_q.writes, simd_reg(0));

        // Unallocated `option = 001` (bit 14 == 0) must fail closed as a barrier.
        let bad_option = ldr_x & !(1 << 14);
        assert!(decode_aarch64(bad_option).is_barrier);

        // Unallocated SIMD register-offset with `size != 0 && opc >= 2` must fail closed.
        let bad_simd = ldr_q | (1 << 30);
        assert!(decode_aarch64(bad_simd).is_barrier);
    }

    #[test]
    fn scalar_fp_gpr_transfers_decode_exact_footprints() {
        // `fmov x0, d1`, `fmov w2, s3`, `mov x4, v5.d[1]`
        for (word, src_v, dst_x) in [
            (0x9e66_0020u32, 1, 0),
            (0x1e26_0062u32, 3, 2),
            (0x4e18_3ca4u32, 5, 4),
        ] {
            let decoded = decode_aarch64(word);
            assert!(!decoded.is_barrier);
            assert_eq!(decoded.reads, simd_reg(src_v));
            assert_eq!(decoded.writes, gpr_or_zr(dst_x));
        }

        // `fmov d1, x0`, `fmov s3, w2`
        for (word, src_x, dst_v) in [(0x9e67_0001u32, 0, 1), (0x1e27_0043u32, 2, 3)] {
            let decoded = decode_aarch64(word);
            assert!(!decoded.is_barrier);
            assert_eq!(decoded.reads, gpr_or_zr(src_x));
            assert_eq!(decoded.writes, simd_reg(dst_v));
        }

        // `ins v6.d[1], x7` preserves lane 0 so it reads v6 as well as x7.
        let ins = decode_aarch64(0x4e18_1ce6u32);
        assert!(!ins.is_barrier);
        assert_eq!(ins.reads, gpr_or_zr(7) | simd_reg(6));
        assert_eq!(ins.writes, simd_reg(6));

        // Negative: mismatched `sf=1, type=00` (`0x9e26_0000`) fails closed.
        assert!(decode_aarch64(0x9e26_0000u32).is_barrier);
    }
}
