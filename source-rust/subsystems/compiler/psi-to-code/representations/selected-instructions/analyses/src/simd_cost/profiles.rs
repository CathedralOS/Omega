// Target-indexed SIMD latency, throughput, and register-budget profiles for native selectors.
//
// A deployment target fixes an ISA and object format rather than a specific CPU, so
// `SimdProfile::for_target` is a tuning default only and never admits an instruction or
// queries the host. Source rows, input dependencies, and spill estimates live in
// `wiki/benchmarks/simd_target_costs.md`. Arithmetic issue times round to quarter cycles,
// while memory and dispatch ceilings divide whole groups by exact port rates.

use super::{FrontendBudget, OpCost, RegisterBudget};
use target::{Architecture, NativeTarget, ObjectFormat};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SimdProfile {
    pub registers: RegisterBudget,
    pub frontend: FrontendBudget,
    pub zero: OpCost,
    pub copy: OpCost,
    pub int_alu: OpCost,
    pub saturating_alu: OpCost,
    pub shift: OpCost,
    pub mul_i16: OpCost,
    pub mul_i32: OpCost,
    // The scaled 128-bit x86 loop uses a tied SSE PMULLD operand.
    pub(crate) sse_mul_i32: Option<OpCost>,
    pub mla_i16: OpCost,
    pub mla_i32: OpCost,
    mla_i32_accumulator_latency: u32,
    // SADALP/UADALP with the preceding result as the next accumulator.
    // Neoverse V2 table 3-15 and N2 table 3-27, note 2.
    pub(crate) recurrent_pairwise_add: Option<OpCost>,
    pub f32_alu: OpCost,
    pub f64_alu: OpCost,
    pub f32_mul: OpCost,
    pub f64_mul: OpCost,
    pub fp_fma: OpCost,
    pub narrow: OpCost,
    pub widen: OpCost,
    pub widen_high: OpCost,
    /// In-lane byte/element shuffle (`vpshufb`, `vpunpck*`, NEON `TBL`/`UZP`/`TRN`).
    pub shuffle_in_lane: OpCost,
    /// Cross-128-bit-lane permute (`vpermq`, `vperm2i128`, `vpermd`).
    pub permute_cross_lane: OpCost,
    /// 128-bit lane insert from register (`vinserti128 ymm, ymm, xmm, 1`).
    pub lane_insert_reg: OpCost,
    /// 128-bit lane insert from memory (`vinserti128 ymm, ymm, m128, 1`).
    pub lane_insert_mem: OpCost,
    /// 128-bit lane extract to register (`vextracti128 xmm, ymm, 1`).
    pub lane_extract_reg: OpCost,
    /// 128-bit lane extract to memory (`vextracti128 m128, ymm, 1`).
    pub lane_extract_mem: OpCost,
    /// Number of independent shuffle/permute execution ports per cycle.
    pub shuffle_ports: u32,
    // Peak independent register transfers and front-end instructions per
    // cycle. A pair consumes one instruction and two transfer slots.
    loads: u32,
    stores: u32,
    transfers: u32,
    dispatch: u32,
}

impl SimdProfile {
    // The f32x4 chains in wiki/benchmarks/simd_f32_m4.md match the integer
    // issue rates. They do not measure f64x2 or fused operations.
    pub const APPLE_M4: Self = Self {
        registers: RegisterBudget::M4,
        frontend: FrontendBudget {
            issue_width: 10,
            hot_loop_op_limit: 192,
            hot_loop_byte_limit: 768,
            excess_op_penalty_q4: 1,
        },
        zero: OpCost::new(1, 1),
        copy: OpCost::new(1, 1),
        int_alu: OpCost::M4_VECTOR_ALU,
        saturating_alu: OpCost::M4_VECTOR_ALU,
        shift: OpCost::M4_VECTOR_ALU,
        mul_i16: OpCost::M4_VECTOR_MUL,
        mul_i32: OpCost::M4_VECTOR_MUL,
        sse_mul_i32: None,
        mla_i16: OpCost::M4_VECTOR_MLA,
        mla_i32: OpCost::M4_VECTOR_MLA,
        mla_i32_accumulator_latency: OpCost::M4_VECTOR_MLA.latency,
        recurrent_pairwise_add: Some(OpCost::M4_VECTOR_ALU),
        f32_alu: OpCost::M4_VECTOR_ALU,
        f64_alu: OpCost::new(2, 2),
        f32_mul: OpCost::M4_VECTOR_MUL,
        f64_mul: OpCost::new(3, 2),
        fp_fma: OpCost::new(3, 2),
        narrow: OpCost::new(2, 2),
        widen: OpCost::new(2, 2),
        widen_high: OpCost::new(2, 2),
        shuffle_in_lane: OpCost::new(2, 1),
        permute_cross_lane: OpCost::new(2, 2),
        lane_insert_reg: OpCost::new(2, 1),
        lane_insert_mem: OpCost::new(4, 2),
        lane_extract_reg: OpCost::new(2, 1),
        lane_extract_mem: OpCost::new(2, 2),
        shuffle_ports: 4,
        loads: 3,
        stores: 2,
        transfers: 4,
        dispatch: 10,
    };

    // Arm Neoverse V2 r0p2 SOG, issue 3.0, tables 2-1, 3-13..16, 3-18
    // and §4.1. https://support.arm.com/documentation/109898/0300/
    // MLA and FMLA can forward the accumulator earlier. Any input can be
    // critical in the graph, so use full latency. SQXTUN/SQSHRUN saturate.
    pub const ARM64_NEOVERSE_V2: Self = Self {
        registers: RegisterBudget {
            gpr: 24,
            vector: 28,
            gpr_spill_cycles: 5,
            vector_spill_cycles: 8,
        },
        frontend: FrontendBudget {
            issue_width: 8,
            hot_loop_op_limit: 128,
            hot_loop_byte_limit: 512,
            excess_op_penalty_q4: 1,
        },
        zero: OpCost::new(2, 1),
        copy: OpCost::new(2, 1),
        int_alu: OpCost::new(2, 1),
        saturating_alu: OpCost::new(2, 1),
        shift: OpCost::new(2, 2),
        mul_i16: OpCost::new(4, 2),
        mul_i32: OpCost::new(4, 2),
        sse_mul_i32: None,
        mla_i16: OpCost::new(4, 2),
        mla_i32: OpCost::new(4, 2),
        mla_i32_accumulator_latency: 1,
        recurrent_pairwise_add: Some(OpCost::new(1, 2)),
        f32_alu: OpCost::new(2, 1),
        f64_alu: OpCost::new(2, 1),
        f32_mul: OpCost::new(3, 1),
        f64_mul: OpCost::new(3, 1),
        fp_fma: OpCost::new(4, 1),
        narrow: OpCost::new(4, 2),
        widen: OpCost::new(2, 2),
        widen_high: OpCost::new(2, 2),
        shuffle_in_lane: OpCost::new(2, 2),
        permute_cross_lane: OpCost::new(2, 2),
        lane_insert_reg: OpCost::new(2, 2),
        lane_insert_mem: OpCost::new(5, 2),
        lane_extract_reg: OpCost::new(2, 2),
        lane_extract_mem: OpCost::new(3, 2),
        shuffle_ports: 2,
        loads: 3,
        stores: 2,
        transfers: 3,
        dispatch: 8,
    };

    // Arm Neoverse N2 r0p3 SOG, issue 5.0, tables 3-23, 3-25, 3-27,
    // 3-29, 3-33 and §4.1. https://support.arm.com/documentation/109914/0500/
    pub const ARM64_NEOVERSE_N2: Self = Self {
        frontend: FrontendBudget {
            issue_width: 5,
            hot_loop_op_limit: 96,
            hot_loop_byte_limit: 384,
            excess_op_penalty_q4: 2,
        },
        zero: OpCost::new(2, 2),
        copy: OpCost::new(2, 2),
        int_alu: OpCost::new(2, 2),
        saturating_alu: OpCost::new(2, 2),
        shift: OpCost::new(2, 4),
        mul_i16: OpCost::new(4, 4),
        mul_i32: OpCost::new(4, 4),
        mla_i16: OpCost::new(4, 4),
        mla_i32: OpCost::new(4, 4),
        recurrent_pairwise_add: Some(OpCost::new(1, 4)),
        f32_alu: OpCost::new(2, 2),
        f64_alu: OpCost::new(2, 2),
        f32_mul: OpCost::new(3, 2),
        f64_mul: OpCost::new(3, 2),
        fp_fma: OpCost::new(4, 2),
        narrow: OpCost::new(4, 4),
        widen: OpCost::new(2, 4),
        widen_high: OpCost::new(2, 4),
        shuffle_in_lane: OpCost::new(2, 4),
        permute_cross_lane: OpCost::new(2, 4),
        lane_insert_reg: OpCost::new(2, 4),
        lane_insert_mem: OpCost::new(5, 4),
        lane_extract_reg: OpCost::new(2, 4),
        lane_extract_mem: OpCost::new(3, 4),
        shuffle_ports: 1,
        dispatch: 5,
        ..Self::ARM64_NEOVERSE_V2
    };

    // https://uops.info/csv/instructions.csv identifies the VEX forms by
    // row in https://uops.info/csv/ZEN4-Measurements.csv (fields 1 and 3).
    // VPMULLW/D followed by VPADDW/D or VPSUBW/D has no fused equivalent.
    // Widening high uses VPUNPCKHQDQ before VPMOVSXWD. AMD Zen 4 SOG
    // §§2.9.8, 2.10.2 and 2.12 describe dispatch and the shared AGUs.
    pub const X86_64_ZEN4: Self = Self {
        registers: RegisterBudget {
            gpr: 12,
            vector: 14,
            gpr_spill_cycles: 6,
            vector_spill_cycles: 6, // Direct L1 spill estimate, plus one for YMM.
        },
        frontend: FrontendBudget {
            issue_width: 6,
            hot_loop_op_limit: 96,
            hot_loop_byte_limit: 512,
            excess_op_penalty_q4: 2,
        },
        zero: OpCost::new(0, 1),
        copy: OpCost::new(0, 1),
        int_alu: OpCost::new(1, 1),
        saturating_alu: OpCost::new(2, 2),
        shift: OpCost::new(1, 2),
        mul_i16: OpCost::new(3, 2),
        mul_i32: OpCost::new(3, 2),
        sse_mul_i32: Some(OpCost::new(3, 2)),
        mla_i16: OpCost::new(4, 3),
        mla_i32: OpCost::new(4, 3),
        // An independent multiply leaves only the add on the recurrence.
        mla_i32_accumulator_latency: 1,
        recurrent_pairwise_add: None,
        f32_alu: OpCost::new(3, 2),
        f64_alu: OpCost::new(3, 2),
        f32_mul: OpCost::new(3, 2),
        f64_mul: OpCost::new(3, 2),
        fp_fma: OpCost::new(4, 2),
        narrow: OpCost::new(2, 2),
        widen: OpCost::new(2, 2),
        widen_high: OpCost::new(3, 3),
        shuffle_in_lane: OpCost::new(1, 2),
        permute_cross_lane: OpCost::new(3, 2),
        lane_insert_reg: OpCost::new(3, 2),
        lane_insert_mem: OpCost::new(7, 2),
        lane_extract_reg: OpCost::new(3, 2),
        lane_extract_mem: OpCost::new(3, 4),
        shuffle_ports: 2,
        loads: 3,
        stores: 2,
        transfers: 3,
        dispatch: 6,
    };

    // https://uops.info/csv/SKL-Measurements.csv
    // https://uops.info/html-instr/VPMULLD_XMM_XMM_XMM.html
    pub const X86_64_SKYLAKE: Self = Self {
        registers: RegisterBudget {
            vector_spill_cycles: 5,
            ..Self::X86_64_ZEN4.registers
        },
        frontend: FrontendBudget {
            issue_width: 4,
            hot_loop_op_limit: 64,
            hot_loop_byte_limit: 384,
            excess_op_penalty_q4: 2,
        },
        // VMOVAPS can take zero or one cycle on Intel.
        copy: OpCost::new(1, 1),
        saturating_alu: OpCost::new(1, 2),
        mul_i16: OpCost::new(5, 2),
        mul_i32: OpCost::new(10, 4),
        sse_mul_i32: Some(OpCost::new(10, 5)),
        mla_i16: OpCost::new(6, 3),
        mla_i32: OpCost::new(11, 5),
        f32_alu: OpCost::new(4, 2),
        f64_alu: OpCost::new(4, 2),
        f32_mul: OpCost::new(4, 2),
        f64_mul: OpCost::new(4, 2),
        narrow: OpCost::new(1, 4),
        widen: OpCost::new(1, 4),
        widen_high: OpCost::new(2, 8),
        shuffle_in_lane: OpCost::new(1, 4),
        permute_cross_lane: OpCost::new(3, 4),
        lane_insert_reg: OpCost::new(3, 4),
        lane_insert_mem: OpCost::new(7, 4),
        lane_extract_reg: OpCost::new(3, 4),
        lane_extract_mem: OpCost::new(3, 4),
        shuffle_ports: 1,
        loads: 2,
        stores: 1,
        transfers: 3,
        dispatch: 4,
        ..Self::X86_64_ZEN4
    };

    // https://uops.info/csv/ADL-P-Measurements.csv
    // Alder Lake performance cores. No separate Raptor Lake dataset.
    pub const X86_64_ALDER_LAKE_P: Self = Self {
        frontend: FrontendBudget {
            issue_width: 6,
            hot_loop_op_limit: 80,
            hot_loop_byte_limit: 448,
            excess_op_penalty_q4: 2,
        },
        sse_mul_i32: Some(OpCost::new(10, 4)),
        f32_alu: OpCost::new(2, 2),
        f64_alu: OpCost::new(2, 2),
        narrow: OpCost::new(3, 4),
        widen: OpCost::new(1, 2),
        widen_high: OpCost::new(2, 4),
        lane_extract_mem: OpCost::new(3, 2),
        loads: 3,
        stores: 2,
        transfers: 5,
        ..Self::X86_64_SKYLAKE
    };

    // SiFive Performance P600/P670 RVV 1.0 (VLEN=128, DLEN=128, LMUL=1) from
    // LLVM `llvm/lib/Target/RISCV/RISCVSchedSiFiveP600.td`: 4-wide OoO
    // dispatch, 2x 128-bit vector ALU pipes (VEXQ0/VEXQ1, 2-cycle integer ALU),
    // 6-cycle vector integer multiply/MAC and FP add/mul/FMA, 32 architectural
    // vector registers (v0..v31) leaving 4 headroom.
    pub const RISCV64_RVV: Self = Self {
        registers: RegisterBudget {
            gpr: 24,
            vector: 28,
            gpr_spill_cycles: 5,
            vector_spill_cycles: 8,
        },
        frontend: FrontendBudget {
            issue_width: 4,
            hot_loop_op_limit: 64,
            hot_loop_byte_limit: 256,
            excess_op_penalty_q4: 2,
        },
        zero: OpCost::new(2, 2),
        copy: OpCost::new(2, 2),
        int_alu: OpCost::new(2, 2),
        saturating_alu: OpCost::new(2, 2),
        shift: OpCost::new(2, 2),
        mul_i16: OpCost::new(6, 4),
        mul_i32: OpCost::new(6, 4),
        sse_mul_i32: None,
        mla_i16: OpCost::new(6, 4),
        mla_i32: OpCost::new(6, 4),
        mla_i32_accumulator_latency: 6,
        recurrent_pairwise_add: None,
        f32_alu: OpCost::new(6, 2),
        f64_alu: OpCost::new(6, 2),
        f32_mul: OpCost::new(6, 2),
        f64_mul: OpCost::new(6, 2),
        fp_fma: OpCost::new(6, 2),
        narrow: OpCost::new(4, 4),
        widen: OpCost::new(2, 2),
        widen_high: OpCost::new(2, 2),
        shuffle_in_lane: OpCost::new(3, 4),
        permute_cross_lane: OpCost::new(4, 4),
        lane_insert_reg: OpCost::new(4, 4),
        lane_insert_mem: OpCost::new(6, 4),
        lane_extract_reg: OpCost::new(4, 4),
        lane_extract_mem: OpCost::new(4, 4),
        shuffle_ports: 1,
        loads: 2,
        stores: 1,
        transfers: 2,
        dispatch: 4,
    };

    pub const GENERIC: Self = Self {
        f32_alu: OpCost::new(2, 2),
        f32_mul: OpCost::new(3, 2),
        recurrent_pairwise_add: None,
        registers: RegisterBudget {
            gpr: 16,
            vector: 16,
            gpr_spill_cycles: 5,
            vector_spill_cycles: 6,
        },
        frontend: FrontendBudget {
            issue_width: 4,
            hot_loop_op_limit: 64,
            hot_loop_byte_limit: 256,
            excess_op_penalty_q4: 2,
        },
        shuffle_in_lane: OpCost::new(2, 4),
        permute_cross_lane: OpCost::new(3, 4),
        lane_insert_reg: OpCost::new(3, 4),
        lane_insert_mem: OpCost::new(6, 4),
        lane_extract_reg: OpCost::new(3, 4),
        lane_extract_mem: OpCost::new(3, 4),
        shuffle_ports: 1,
        ..Self::APPLE_M4
    };

    pub const fn for_target(target: NativeTarget) -> &'static Self {
        match (target.architecture, target.object_format) {
            (Architecture::Aarch64, ObjectFormat::MachO) => &Self::APPLE_M4,
            (Architecture::Aarch64, ObjectFormat::Elf | ObjectFormat::Coff) => {
                &Self::ARM64_NEOVERSE_V2
            }
            (Architecture::X86_64, _) => &Self::X86_64_ZEN4,
            (Architecture::Riscv64, _) => &Self::RISCV64_RVV,
            _ => &Self::GENERIC,
        }
    }

    // Only an uninterrupted MLA-to-MLA accumulator chain gets the short
    // forwarding path (V2 table 3-15 and N2 table 3-27, note 1). A general
    // expression may instead depend on a multiplicand or the final result.
    pub(crate) const fn recurrent_mla_i32(&self) -> OpCost {
        OpCost {
            latency: self.mla_i32_accumulator_latency,
            ..self.mla_i32
        }
    }

    // Wide groups use YMM registers. All three x86-64 dependency chains
    // measure one more cycle for 256-bit data in the same register bank.
    pub(crate) const fn loop_registers(&self, wide: bool) -> RegisterBudget {
        RegisterBudget {
            vector_spill_cycles: self.registers.vector_spill_cycles + wide as u32,
            ..self.registers
        }
    }

    pub(crate) fn loop_issue_q4(&self, loads: u32, stores: u32, instructions: u32) -> u32 {
        loads
            .saturating_mul(4)
            .div_ceil(self.loads)
            .max(stores.saturating_mul(4).div_ceil(self.stores))
            .max(
                loads
                    .saturating_add(stores)
                    .saturating_mul(4)
                    .div_ceil(self.transfers),
            )
            .max(instructions.saturating_mul(4).div_ceil(self.dispatch))
    }

    /// Quarter-cycles of shuffle/permute port pressure for `shuffles` independent ops.
    pub const fn shuffle_issue_q4(&self, shuffles: u32) -> u32 {
        let ports = if self.shuffle_ports == 0 {
            1
        } else {
            self.shuffle_ports
        };
        shuffles.saturating_mul(4).div_ceil(ports)
    }

    /// Quarter-cycle penalty for a loop body exceeding the front-end op-cache or byte ceiling.
    pub const fn frontend_penalty_q4(&self, decoded_ops: u32, encoded_bytes: u32) -> u32 {
        self.frontend.penalty_q4(decoded_ops, encoded_bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deployment_selects_costs_without_changing_the_generic_fallback() {
        for (target, expected) in [
            (NativeTarget::macos_arm64(), SimdProfile::APPLE_M4),
            (NativeTarget::linux_arm64(), SimdProfile::ARM64_NEOVERSE_V2),
            (
                NativeTarget::windows_arm64(),
                SimdProfile::ARM64_NEOVERSE_V2,
            ),
            (NativeTarget::linux_x64(), SimdProfile::X86_64_ZEN4),
            (NativeTarget::macos_x64(), SimdProfile::X86_64_ZEN4),
            (NativeTarget::windows_x64(), SimdProfile::X86_64_ZEN4),
            (NativeTarget::wasm32_wasi(), SimdProfile::GENERIC),
            (NativeTarget::wasm64_wasi(), SimdProfile::GENERIC),
            (NativeTarget::alpha_bootstrap(), SimdProfile::GENERIC),
            (NativeTarget::linux_riscv64(), SimdProfile::RISCV64_RVV),
        ] {
            assert_eq!(*SimdProfile::for_target(target), expected);
        }
    }

    #[test]
    fn x86_multiply_add_charges_both_instructions_at_the_selected_lane_width() {
        for (profile, halfword, word) in [
            (SimdProfile::X86_64_SKYLAKE, 5, 10),
            (SimdProfile::X86_64_ALDER_LAKE_P, 5, 10),
            (SimdProfile::X86_64_ZEN4, 3, 3),
        ] {
            for (multiply, accumulate, latency) in [
                (profile.mul_i16, profile.mla_i16, halfword),
                (profile.mul_i32, profile.mla_i32, word),
            ] {
                assert_eq!(multiply.latency, latency);
                assert_eq!(accumulate.latency, latency + profile.int_alu.latency);
                assert_eq!(
                    accumulate.recip_throughput_q4,
                    multiply.recip_throughput_q4 + profile.int_alu.recip_throughput_q4
                );
            }
        }
    }

    #[test]
    fn measured_m4_f32_issue_costs_leave_double_precision_and_other_targets_alone() {
        let apple = SimdProfile::APPLE_M4;
        assert_eq!(apple.f32_alu, OpCost::new(2, 1));
        assert_eq!(apple.f32_mul, OpCost::new(3, 1));
        assert_eq!(apple.f64_alu, OpCost::new(2, 2));
        assert_eq!(apple.f64_mul, OpCost::new(3, 2));
        for profile in [
            SimdProfile::GENERIC,
            SimdProfile::ARM64_NEOVERSE_V2,
            SimdProfile::ARM64_NEOVERSE_N2,
            SimdProfile::X86_64_ZEN4,
            SimdProfile::X86_64_SKYLAKE,
            SimdProfile::X86_64_ALDER_LAKE_P,
            SimdProfile::RISCV64_RVV,
        ] {
            assert_eq!(profile.f32_alu, profile.f64_alu);
            assert_eq!(profile.f32_mul, profile.f64_mul);
        }
    }

    #[test]
    fn dependent_chains_and_independent_issue_have_different_costs() {
        for (profile, multiply, add, fp_add, narrow, spill) in [
            (SimdProfile::APPLE_M4, (3, 1), (2, 1), (2, 2), (2, 2), 6),
            (
                SimdProfile::ARM64_NEOVERSE_N2,
                (4, 4),
                (2, 2),
                (2, 2),
                (4, 4),
                5,
            ),
            (
                SimdProfile::ARM64_NEOVERSE_V2,
                (4, 2),
                (2, 1),
                (2, 1),
                (4, 2),
                5,
            ),
            (SimdProfile::X86_64_ZEN4, (3, 2), (1, 1), (3, 2), (2, 2), 6),
            (
                SimdProfile::X86_64_SKYLAKE,
                (10, 4),
                (1, 1),
                (4, 2),
                (1, 4),
                6,
            ),
            (
                SimdProfile::X86_64_ALDER_LAKE_P,
                (10, 4),
                (1, 1),
                (2, 2),
                (3, 4),
                6,
            ),
            (SimdProfile::RISCV64_RVV, (6, 4), (2, 2), (6, 2), (4, 4), 5),
        ] {
            for (operation, (latency, issue)) in [
                (profile.mul_i32, multiply),
                (profile.int_alu, add),
                (profile.f64_alu, fp_add),
                (profile.narrow, narrow),
            ] {
                assert_eq!(operation, OpCost::new(latency, issue));
            }
            let registers = profile.registers;
            assert_eq!(registers.spill_cycles(registers.gpr, registers.vector), 0);
            assert_eq!(registers.spill_cycles(registers.gpr + 1, 0), spill);
        }
        assert_eq!(
            SimdProfile::ARM64_NEOVERSE_V2.recurrent_pairwise_add,
            Some(OpCost::new(1, 2))
        );
        assert_eq!(
            SimdProfile::ARM64_NEOVERSE_N2.recurrent_pairwise_add,
            Some(OpCost::new(1, 4))
        );
        assert_eq!(SimdProfile::X86_64_ZEN4.recurrent_pairwise_add, None);
        assert_eq!(
            SimdProfile::X86_64_SKYLAKE.sse_mul_i32,
            Some(OpCost::new(10, 5))
        );
        assert_eq!(
            SimdProfile::X86_64_ALDER_LAKE_P.sse_mul_i32,
            Some(OpCost::new(10, 4))
        );
        // Three Q loads in one cycle must not cost three quarter cycles.
        assert_eq!(SimdProfile::ARM64_NEOVERSE_V2.loop_issue_q4(3, 0, 3), 4);
        assert_eq!(SimdProfile::ARM64_NEOVERSE_V2.loop_issue_q4(3, 1, 4), 6);
        let zen4 = SimdProfile::X86_64_ZEN4;
        assert_eq!(zen4.loop_issue_q4(0, 0, 6), 4);
        assert_eq!(zen4.loop_issue_q4(3, 0, 3), 4);
        assert_eq!(zen4.loop_issue_q4(2, 1, 3), 4);
        assert_eq!(zen4.loop_issue_q4(0, 2, 2), 4);
        assert_eq!(zen4.loop_issue_q4(3, 1, 4), 6);
        let skylake = SimdProfile::X86_64_SKYLAKE;
        let alder_lake = SimdProfile::X86_64_ALDER_LAKE_P;
        assert_eq!(skylake.loop_issue_q4(3, 0, 3), 6);
        assert_eq!(skylake.loop_issue_q4(0, 2, 2), 8);
        assert_eq!(alder_lake.loop_issue_q4(3, 2, 5), 5);
        for intel in [skylake, alder_lake] {
            assert_eq!(intel.loop_issue_q4(0, 0, 6), 6);
            assert_eq!(intel.loop_registers(false).vector_spill_cycles, 5);
            assert_eq!(intel.loop_registers(true).vector_spill_cycles, 6);
        }
        assert_eq!(
            SimdProfile::ARM64_NEOVERSE_V2.recurrent_mla_i32(),
            OpCost::new(1, 2)
        );
        assert_eq!(zen4.loop_registers(true).vector_spill_cycles, 7);
        assert_eq!(zen4.loop_registers(false).vector_spill_cycles, 6);
        assert_eq!(
            SimdProfile::X86_64_ZEN4.loop_issue_q4(u32::MAX, 0, 0),
            u32::MAX.div_ceil(3)
        );
        assert_eq!(
            SimdProfile::X86_64_ZEN4.loop_issue_q4(0, u32::MAX, 0),
            u32::MAX.div_ceil(2)
        );
        assert_eq!(
            SimdProfile::RISCV64_RVV.recurrent_mla_i32(),
            OpCost::new(6, 4)
        );
        assert_eq!(SimdProfile::RISCV64_RVV.loop_issue_q4(2, 0, 4), 4);
        assert_eq!(SimdProfile::RISCV64_RVV.loop_issue_q4(2, 1, 4), 6);
    }

    #[test]
    fn lane_insert_extract_shuffle_ports_and_frontend_budgets_distinguish_zen4_and_m4() {
        let zen4 = SimdProfile::X86_64_ZEN4;
        let m4 = SimdProfile::APPLE_M4;
        let skylake = SimdProfile::X86_64_SKYLAKE;

        // Zen 4 has 2 shuffle ports vs Skylake's 1 and Apple M4's 4.
        assert_eq!(zen4.shuffle_issue_q4(4), 8);
        assert_eq!(skylake.shuffle_issue_q4(4), 16);
        assert_eq!(m4.shuffle_issue_q4(4), 4);

        // Memory-form lane insert carries load latency on top of reg-form insert.
        assert!(zen4.lane_insert_mem.latency > zen4.lane_insert_reg.latency);
        assert!(m4.lane_insert_mem.latency > m4.lane_insert_reg.latency);

        // Frontend hot-loop budget: zero penalty inside limit, nonzero above.
        assert_eq!(zen4.frontend_penalty_q4(96, 512), 0);
        assert!(zen4.frontend_penalty_q4(112, 512) > 0);
        assert!(zen4.frontend_penalty_q4(96, 600) > 0);
        assert_eq!(m4.frontend_penalty_q4(128, 600), 0);
        assert!(m4.frontend_penalty_q4(220, 800) > 0);
    }
}
