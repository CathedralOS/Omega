// Target-indexed unified microarchitectural latency, throughput, execution-port, and
// register-budget profiles (`SimdProfile` / `MicroarchModel`) for native selectors and
// post-allocation scheduling.
//
// A deployment target fixes an ISA and object format rather than a specific CPU, so
// `SimdProfile::for_target` is a tuning default only and never admits an instruction or
// queries the host. Source rows, input dependencies, and spill estimates live in
// `wiki/benchmarks/simd_target_costs.md`. Arithmetic issue times round to quarter cycles,
// while memory, execution-port, and dispatch ceilings divide whole groups by exact port rates.

use super::{
    ExecutionPortMask, FrontendBudget, OpCost, PortPressure, RegisterBudget, ScheduleEntry,
};
use selected_instructions::{InstructionSchedulingClass, SelectedInstructionKind};
use target::{MicroarchProfile, NativeTarget};

/// Unified microarchitectural cost and execution-port model.
pub type MicroarchModel = SimdProfile;

// Port index conventions per microarchitecture family (0..PORT_COUNT = 0..12):
// - AMD Zen 4 (SOG §§2.9.8, 2.10.2, 2.12): FP0..FP3 = 0..3, AGU0..AGU2 = 4..6, ALU0..ALU3 = 7..10.
// - Intel Skylake (uops.info SKL): P0=0, P1=1, P5=2, P6=3, P2=4, P3=5, P4=6, P7=7.
// - Intel Alder Lake-P (uops.info ADL-P): P0=0, P1=1, P5=2, P6=3, P10=4, P2=5, P3=6, P11=7, P4=8, P9=9.
// - Apple M4 (measured M4 bounds): V0..V3 = 0..3, LD0..LD2 = 4..6, ST0..ST1 = 7..8, INT0..INT2 = 9..11.
// - Arm Neoverse V2 (r0p2 SOG): V0..V3 = 0..3, LS0..LS2 = 4..6, INT0..INT3 = 7..10.
// - Arm Neoverse N2 (r0p3 SOG): V0..V1 = 0..1, LS0..LS2 = 2..4, INT0..INT2 = 5..7.
// - RISC-V SiFive P600/P670 RVV: V0..V1 = 0..1, LS0..LS1 = 2..3, INT0..INT2 = 4..6.

const P0: ExecutionPortMask = ExecutionPortMask::single(0);
const P1: ExecutionPortMask = ExecutionPortMask::single(1);
const P2: ExecutionPortMask = ExecutionPortMask::single(2);
const P3: ExecutionPortMask = ExecutionPortMask::single(3);
const P4: ExecutionPortMask = ExecutionPortMask::single(4);
const P5: ExecutionPortMask = ExecutionPortMask::single(5);
const P6: ExecutionPortMask = ExecutionPortMask::single(6);
const P7: ExecutionPortMask = ExecutionPortMask::single(7);
const P8: ExecutionPortMask = ExecutionPortMask::single(8);
const P9: ExecutionPortMask = ExecutionPortMask::single(9);
const P10: ExecutionPortMask = ExecutionPortMask::single(10);
const P11: ExecutionPortMask = ExecutionPortMask::single(11);

const fn mask2(first: ExecutionPortMask, second: ExecutionPortMask) -> ExecutionPortMask {
    first.union(second)
}

const fn mask3(
    first: ExecutionPortMask,
    second: ExecutionPortMask,
    third: ExecutionPortMask,
) -> ExecutionPortMask {
    first.union(second).union(third)
}

const fn mask4(
    first: ExecutionPortMask,
    second: ExecutionPortMask,
    third: ExecutionPortMask,
    fourth: ExecutionPortMask,
) -> ExecutionPortMask {
    first.union(second).union(third).union(fourth)
}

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
    /// Single-source-of-truth per-`InstructionSchedulingClass` timing and execution-port table.
    schedule: [ScheduleEntry; InstructionSchedulingClass::COUNT],
}

const fn zen4_entry(class: InstructionSchedulingClass) -> ScheduleEntry {
    // AMD Zen 4 SOG §§2.9.8, 2.10.2, 2.12 and uops.info ZEN4 measurements:
    // FP0..FP3 = P0..P3, AGU0..AGU2 = P4..P6, ALU0..ALU3 = P7..P10.
    let fp01 = mask2(P0, P1);
    let fp12 = mask2(P1, P2);
    let fp23 = mask2(P2, P3);
    let fp03 = mask2(P0, P3);
    let fp_all = mask4(P0, P1, P2, P3);
    let agu_load = mask3(P4, P5, P6);
    let agu_store = mask2(P4, P5);
    let alu_all = mask4(P7, P8, P9, P10);
    let alu01 = mask2(P7, P8);
    let alu1 = P8;

    use InstructionSchedulingClass as Class;
    match class {
        Class::ZeroIdiom => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::ScalarMove => ScheduleEntry::new(1, 1, 1, alu_all),
        Class::ScalarAlu => ScheduleEntry::new(1, 1, 1, alu_all),
        Class::ScalarLea => ScheduleEntry::new(1, 2, 1, alu01),
        Class::ScalarShift => ScheduleEntry::new(1, 2, 1, alu01),
        Class::ScalarShiftedAlu => ScheduleEntry::new(2, 4, 2, alu01),
        Class::ScalarSelect => ScheduleEntry::new(1, 1, 1, alu_all),
        Class::ScalarMul => ScheduleEntry::new(3, 4, 1, alu1),
        Class::ScalarMadd => ScheduleEntry::new(4, 4, 2, alu1),
        Class::ScalarDiv => ScheduleEntry::new(14, 16, 2, alu1),
        Class::ScalarLoad => ScheduleEntry::new(4, 2, 1, agu_load),
        Class::ScalarStore => ScheduleEntry::new(1, 2, 1, agu_store),
        Class::ScalarFpMove => ScheduleEntry::new(1, 1, 1, fp_all),
        Class::ScalarFpAlu => ScheduleEntry::new(3, 2, 1, fp23),
        Class::ScalarFpMul => ScheduleEntry::new(3, 2, 1, fp01),
        Class::ScalarFpFma => ScheduleEntry::new(4, 2, 1, fp01),
        Class::ScalarFpDiv => ScheduleEntry::new(11, 16, 1, P1),
        Class::VecZero => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::VecCopy => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::VecIntAlu => ScheduleEntry::new(1, 1, 1, fp_all),
        Class::VecSatAlu => ScheduleEntry::new(2, 2, 1, fp01),
        Class::VecShift => ScheduleEntry::new(1, 2, 1, fp12),
        Class::VecMulI16 => ScheduleEntry::new(3, 2, 1, fp03),
        Class::VecMulI32 => ScheduleEntry::new(3, 2, 1, fp03),
        Class::VecMlaI16 => ScheduleEntry::new(4, 3, 2, fp03),
        Class::VecMlaI32 => ScheduleEntry::new(4, 3, 2, fp03),
        Class::VecF32Alu => ScheduleEntry::new(3, 2, 1, fp23),
        Class::VecF64Alu => ScheduleEntry::new(3, 2, 1, fp23),
        Class::VecF32Mul => ScheduleEntry::new(3, 2, 1, fp01),
        Class::VecF64Mul => ScheduleEntry::new(3, 2, 1, fp01),
        Class::VecFpFma => ScheduleEntry::new(4, 2, 1, fp01),
        Class::VecFpDiv => ScheduleEntry::new(11, 16, 1, P1),
        Class::VecConvert => ScheduleEntry::new(3, 2, 1, fp23),
        Class::VecNarrow => ScheduleEntry::new(2, 2, 1, fp12),
        Class::VecWiden => ScheduleEntry::new(2, 2, 1, fp12),
        Class::VecWidenHigh => ScheduleEntry::new(3, 3, 2, fp12),
        Class::VecShuffleInLane => ScheduleEntry::new(1, 2, 1, fp12),
        Class::VecPermuteCrossLane => ScheduleEntry::new(3, 2, 1, fp12),
        Class::VecLaneInsertReg => ScheduleEntry::new(3, 2, 1, fp12),
        Class::VecLaneInsertMem => ScheduleEntry::fused(7, 2, 2, agu_load, fp12),
        Class::VecLaneExtractReg => ScheduleEntry::new(3, 2, 1, fp12),
        Class::VecLaneExtractMem => ScheduleEntry::fused(3, 4, 2, fp12, agu_store),
        Class::VecTernlog => ScheduleEntry::new(1, 1, 1, fp_all),
        Class::VecCrypto => ScheduleEntry::new(4, 2, 1, fp01),
        Class::VecGprTransfer => ScheduleEntry::new(3, 2, 1, fp12),
        Class::VecReduce => ScheduleEntry::new(5, 4, 3, fp12),
        Class::VecLoad => ScheduleEntry::new(7, 2, 1, agu_load),
        Class::VecStore => ScheduleEntry::new(1, 2, 1, agu_store),
        Class::Branch => ScheduleEntry::new(1, 2, 1, alu01),
        Class::CallOrBarrier => ScheduleEntry::new(1, 4, 1, alu_all),
        Class::ScalarAluMem => ScheduleEntry::fused(5, 2, 2, agu_load, alu_all),
        Class::ScalarMulMem => ScheduleEntry::fused(7, 4, 2, agu_load, alu1),
        Class::ScalarRmwMem => ScheduleEntry::fused(6, 4, 3, agu_store, alu_all),
        Class::VecIntAluMem => ScheduleEntry::fused(8, 2, 2, agu_load, fp_all),
        Class::VecSatAluMem => ScheduleEntry::fused(9, 2, 2, agu_load, fp01),
        Class::VecShiftMem => ScheduleEntry::fused(8, 2, 2, agu_load, fp12),
        Class::VecMulI16Mem => ScheduleEntry::fused(10, 2, 2, agu_load, fp03),
        Class::VecMulI32Mem => ScheduleEntry::fused(10, 2, 2, agu_load, fp03),
        Class::VecMlaI16Mem => ScheduleEntry::fused(11, 3, 2, agu_load, fp03),
        Class::VecF32AluMem => ScheduleEntry::fused(10, 2, 2, agu_load, fp23),
        Class::VecF64AluMem => ScheduleEntry::fused(10, 2, 2, agu_load, fp23),
        Class::VecF32MulMem => ScheduleEntry::fused(10, 2, 2, agu_load, fp01),
        Class::VecF64MulMem => ScheduleEntry::fused(10, 2, 2, agu_load, fp01),
        Class::VecFpFmaMem => ScheduleEntry::fused(11, 2, 2, agu_load, fp01),
        Class::VecFpDivMem => ScheduleEntry::fused(18, 16, 2, agu_load, P1),
        Class::VecConvertMem => ScheduleEntry::fused(10, 2, 2, agu_load, fp23),
        Class::VecNarrowMem => ScheduleEntry::fused(9, 2, 2, agu_load, fp12),
        Class::VecWidenMem => ScheduleEntry::fused(9, 2, 2, agu_load, fp12),
        Class::VecShuffleInLaneMem => ScheduleEntry::fused(8, 2, 2, agu_load, fp12),
        Class::VecPermuteCrossLaneMem => ScheduleEntry::fused(10, 2, 2, agu_load, fp12),
        Class::VecBroadcastMem => ScheduleEntry::fused(8, 2, 2, agu_load, fp12),
    }
}

const fn skylake_entry(class: InstructionSchedulingClass) -> ScheduleEntry {
    // uops.info SKL measurements:
    // P0=0, P1=1, P5=2 (shuffle bottleneck!), P6=3, P2=4, P3=5 (loads), P4=6 (store), P7=7.
    let p0 = P0;
    let p1 = P1;
    let p5 = P2;
    let p6 = P3;
    let p01 = mask2(p0, p1);
    let p06 = mask2(p0, p6);
    let p15 = mask2(p1, p5);
    let p015 = mask3(p0, p1, p5);
    let p0156 = mask4(p0, p1, p5, p6);
    let p23 = mask2(P4, P5);
    let p4 = P6;

    use InstructionSchedulingClass as Class;
    match class {
        Class::ZeroIdiom => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::ScalarMove => ScheduleEntry::new(1, 1, 1, p0156),
        Class::ScalarAlu => ScheduleEntry::new(1, 1, 1, p0156),
        Class::ScalarLea => ScheduleEntry::new(1, 2, 1, p15),
        Class::ScalarShift => ScheduleEntry::new(1, 2, 1, p06),
        Class::ScalarShiftedAlu => ScheduleEntry::new(2, 4, 2, p06),
        Class::ScalarSelect => ScheduleEntry::new(1, 2, 1, p06),
        Class::ScalarMul => ScheduleEntry::new(3, 4, 1, p1),
        Class::ScalarMadd => ScheduleEntry::new(4, 4, 2, p1),
        Class::ScalarDiv => ScheduleEntry::new(26, 24, 4, p0),
        Class::ScalarLoad => ScheduleEntry::new(4, 2, 1, p23),
        Class::ScalarStore => ScheduleEntry::new(1, 4, 1, p4),
        Class::ScalarFpMove => ScheduleEntry::new(1, 1, 1, p015),
        Class::ScalarFpAlu => ScheduleEntry::new(4, 2, 1, p01),
        Class::ScalarFpMul => ScheduleEntry::new(4, 2, 1, p01),
        Class::ScalarFpFma => ScheduleEntry::new(4, 2, 1, p01),
        Class::ScalarFpDiv => ScheduleEntry::new(11, 16, 1, p0),
        Class::VecZero => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::VecCopy => ScheduleEntry::new(1, 1, 1, p015),
        Class::VecIntAlu => ScheduleEntry::new(1, 1, 1, p015),
        Class::VecSatAlu => ScheduleEntry::new(1, 2, 1, p01),
        Class::VecShift => ScheduleEntry::new(1, 2, 1, p01),
        Class::VecMulI16 => ScheduleEntry::new(5, 2, 1, p01),
        Class::VecMulI32 => ScheduleEntry::new(10, 4, 2, p01),
        Class::VecMlaI16 => ScheduleEntry::new(6, 3, 2, p01),
        Class::VecMlaI32 => ScheduleEntry::new(11, 5, 3, p01),
        Class::VecF32Alu => ScheduleEntry::new(4, 2, 1, p01),
        Class::VecF64Alu => ScheduleEntry::new(4, 2, 1, p01),
        Class::VecF32Mul => ScheduleEntry::new(4, 2, 1, p01),
        Class::VecF64Mul => ScheduleEntry::new(4, 2, 1, p01),
        Class::VecFpFma => ScheduleEntry::new(4, 2, 1, p01),
        Class::VecFpDiv => ScheduleEntry::new(11, 16, 1, p0),
        Class::VecConvert => ScheduleEntry::new(4, 2, 1, p01),
        Class::VecNarrow => ScheduleEntry::new(1, 4, 1, p5),
        Class::VecWiden => ScheduleEntry::new(1, 4, 1, p5),
        Class::VecWidenHigh => ScheduleEntry::new(2, 8, 2, p5),
        Class::VecShuffleInLane => ScheduleEntry::new(1, 4, 1, p5),
        Class::VecPermuteCrossLane => ScheduleEntry::new(3, 4, 1, p5),
        Class::VecLaneInsertReg => ScheduleEntry::new(3, 4, 1, p5),
        Class::VecLaneInsertMem => ScheduleEntry::fused(7, 4, 2, p23, p5),
        Class::VecLaneExtractReg => ScheduleEntry::new(3, 4, 1, p5),
        Class::VecLaneExtractMem => ScheduleEntry::fused(3, 4, 2, p5, p4),
        Class::VecTernlog => ScheduleEntry::new(1, 2, 1, p015),
        Class::VecCrypto => ScheduleEntry::new(4, 4, 1, p0),
        Class::VecGprTransfer => ScheduleEntry::new(2, 4, 1, p5),
        Class::VecReduce => ScheduleEntry::new(6, 8, 3, p5),
        Class::VecLoad => ScheduleEntry::new(4, 2, 1, p23),
        Class::VecStore => ScheduleEntry::new(1, 4, 1, p4),
        Class::Branch => ScheduleEntry::new(1, 2, 1, p06),
        Class::CallOrBarrier => ScheduleEntry::new(1, 4, 1, p0156),
        Class::ScalarAluMem => ScheduleEntry::fused(5, 2, 2, p23, p0156),
        Class::ScalarMulMem => ScheduleEntry::fused(7, 4, 2, p23, p1),
        Class::ScalarRmwMem => ScheduleEntry::fused(6, 4, 3, p4, p0156),
        Class::VecIntAluMem => ScheduleEntry::fused(5, 2, 2, p23, p015),
        Class::VecSatAluMem => ScheduleEntry::fused(5, 2, 2, p23, p01),
        Class::VecShiftMem => ScheduleEntry::fused(5, 2, 2, p23, p01),
        Class::VecMulI16Mem => ScheduleEntry::fused(9, 2, 2, p23, p01),
        Class::VecMulI32Mem => ScheduleEntry::fused(14, 4, 3, p23, p01),
        Class::VecMlaI16Mem => ScheduleEntry::fused(10, 3, 2, p23, p01),
        Class::VecF32AluMem => ScheduleEntry::fused(8, 2, 2, p23, p01),
        Class::VecF64AluMem => ScheduleEntry::fused(8, 2, 2, p23, p01),
        Class::VecF32MulMem => ScheduleEntry::fused(8, 2, 2, p23, p01),
        Class::VecF64MulMem => ScheduleEntry::fused(8, 2, 2, p23, p01),
        Class::VecFpFmaMem => ScheduleEntry::fused(8, 2, 2, p23, p01),
        Class::VecFpDivMem => ScheduleEntry::fused(15, 16, 2, p23, p0),
        Class::VecConvertMem => ScheduleEntry::fused(8, 2, 2, p23, p01),
        Class::VecNarrowMem => ScheduleEntry::fused(5, 4, 2, p23, p5),
        Class::VecWidenMem => ScheduleEntry::fused(5, 4, 2, p23, p5),
        Class::VecShuffleInLaneMem => ScheduleEntry::fused(5, 4, 2, p23, p5),
        Class::VecPermuteCrossLaneMem => ScheduleEntry::fused(7, 4, 2, p23, p5),
        Class::VecBroadcastMem => ScheduleEntry::fused(5, 4, 2, p23, p5),
    }
}

const fn alder_lake_p_entry(class: InstructionSchedulingClass) -> ScheduleEntry {
    // uops.info ADL-P measurements:
    // P0=0, P1=1, P5=2 (shuffle/narrow), P6=3, P10=4, P2/P3/P11=5..7 (3 loads), P4/P9=8..9 (2 stores).
    let p0 = P0;
    let p1 = P1;
    let p5 = P2;
    let p6 = P3;
    let p01 = mask2(p0, p1);
    let p15 = mask2(p1, p5);
    let p015 = mask3(p0, p1, p5);
    let p_alu = mask4(p0, p1, p5, p6).union(P4);
    let p_load = mask3(P5, P6, P7);
    let p_store = mask2(P8, P9);

    use InstructionSchedulingClass as Class;
    match class {
        Class::ScalarAlu | Class::ScalarMove => ScheduleEntry::new(1, 1, 1, p_alu),
        Class::ScalarLoad => ScheduleEntry::new(4, 2, 1, p_load),
        Class::ScalarStore => ScheduleEntry::new(1, 2, 1, p_store),
        Class::VecLoad => ScheduleEntry::new(4, 2, 1, p_load),
        Class::VecStore => ScheduleEntry::new(1, 2, 1, p_store),
        Class::VecF32Alu | Class::VecF64Alu => ScheduleEntry::new(2, 2, 1, p01),
        Class::VecNarrow => ScheduleEntry::new(3, 4, 1, p5),
        Class::VecWiden => ScheduleEntry::new(1, 2, 1, p15),
        Class::VecWidenHigh => ScheduleEntry::new(2, 4, 2, p15),
        Class::VecLaneInsertMem => ScheduleEntry::fused(7, 4, 2, p_load, p5),
        Class::VecLaneExtractMem => ScheduleEntry::fused(3, 2, 2, p5, p_store),
        Class::VecIntAlu | Class::VecCopy | Class::VecTernlog => ScheduleEntry::new(1, 1, 1, p015),
        Class::ScalarAluMem => ScheduleEntry::fused(5, 2, 2, p_load, p_alu),
        Class::ScalarMulMem => ScheduleEntry::fused(7, 4, 2, p_load, p1),
        Class::ScalarRmwMem => ScheduleEntry::fused(6, 2, 3, p_store, p_alu),
        Class::VecIntAluMem => ScheduleEntry::fused(5, 2, 2, p_load, p015),
        Class::VecSatAluMem | Class::VecShiftMem => ScheduleEntry::fused(5, 2, 2, p_load, p01),
        Class::VecMulI16Mem => ScheduleEntry::fused(9, 2, 2, p_load, p01),
        Class::VecMulI32Mem => ScheduleEntry::fused(14, 4, 3, p_load, p01),
        Class::VecMlaI16Mem => ScheduleEntry::fused(10, 3, 2, p_load, p01),
        Class::VecF32AluMem | Class::VecF64AluMem => ScheduleEntry::fused(6, 2, 2, p_load, p01),
        Class::VecF32MulMem | Class::VecF64MulMem | Class::VecFpFmaMem | Class::VecConvertMem => {
            ScheduleEntry::fused(8, 2, 2, p_load, p01)
        }
        Class::VecFpDivMem => ScheduleEntry::fused(15, 16, 2, p_load, p0),
        Class::VecNarrowMem => ScheduleEntry::fused(7, 4, 2, p_load, p5),
        Class::VecWidenMem => ScheduleEntry::fused(5, 2, 2, p_load, p15),
        Class::VecShuffleInLaneMem | Class::VecBroadcastMem => {
            ScheduleEntry::fused(5, 4, 2, p_load, p5)
        }
        Class::VecPermuteCrossLaneMem => ScheduleEntry::fused(7, 4, 2, p_load, p5),
        Class::ZeroIdiom
        | Class::ScalarLea
        | Class::ScalarShift
        | Class::ScalarShiftedAlu
        | Class::ScalarSelect
        | Class::ScalarMul
        | Class::ScalarMadd
        | Class::ScalarDiv
        | Class::ScalarFpMove
        | Class::ScalarFpAlu
        | Class::ScalarFpMul
        | Class::ScalarFpFma
        | Class::ScalarFpDiv
        | Class::VecZero
        | Class::VecSatAlu
        | Class::VecShift
        | Class::VecMulI16
        | Class::VecMulI32
        | Class::VecMlaI16
        | Class::VecMlaI32
        | Class::VecF32Mul
        | Class::VecF64Mul
        | Class::VecFpFma
        | Class::VecFpDiv
        | Class::VecConvert
        | Class::VecShuffleInLane
        | Class::VecPermuteCrossLane
        | Class::VecLaneInsertReg
        | Class::VecLaneExtractReg
        | Class::VecCrypto
        | Class::VecGprTransfer
        | Class::VecReduce
        | Class::Branch
        | Class::CallOrBarrier => skylake_entry(class),
    }
}

const fn apple_m4_entry(class: InstructionSchedulingClass) -> ScheduleEntry {
    // Apple M4 measured bounds (wiki/benchmarks/simd_unroll_m4.md, simd_f32_m4.md):
    // V0..V3 = P0..P3 (4 full NEON/FP pipes incl. 4 shuffle pipes), LD0..LD2 = P4..P6,
    // ST0..ST1 = P7..P8, INT0..INT2 = P9..P11.
    let v_all = mask4(P0, P1, P2, P3);
    let v01 = mask2(P0, P1);
    let ld_all = mask3(P4, P5, P6);
    let st_all = mask2(P7, P8);
    let int_all = mask3(P9, P10, P11);
    let int01 = mask2(P9, P10);

    use InstructionSchedulingClass as Class;
    match class {
        Class::ZeroIdiom => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::ScalarMove => ScheduleEntry::new(1, 1, 1, int_all),
        Class::ScalarAlu => ScheduleEntry::new(1, 1, 1, int_all),
        Class::ScalarLea => ScheduleEntry::new(1, 2, 1, int01),
        Class::ScalarShift => ScheduleEntry::new(1, 1, 1, int_all),
        Class::ScalarShiftedAlu => ScheduleEntry::new(1, 2, 1, int01),
        Class::ScalarSelect => ScheduleEntry::new(1, 2, 1, int01),
        Class::ScalarMul => ScheduleEntry::new(3, 2, 1, int01),
        Class::ScalarMadd => ScheduleEntry::new(3, 2, 1, int01),
        Class::ScalarDiv => ScheduleEntry::new(10, 12, 1, P9),
        Class::ScalarLoad => ScheduleEntry::new(4, 2, 1, ld_all),
        Class::ScalarStore => ScheduleEntry::new(1, 2, 1, st_all),
        Class::ScalarFpMove => ScheduleEntry::new(1, 1, 1, v_all),
        Class::ScalarFpAlu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::ScalarFpMul => ScheduleEntry::new(3, 1, 1, v_all),
        Class::ScalarFpFma => ScheduleEntry::new(3, 2, 1, v01),
        Class::ScalarFpDiv => ScheduleEntry::new(10, 12, 1, P0),
        Class::VecZero => ScheduleEntry::new(1, 1, 1, v_all),
        Class::VecCopy => ScheduleEntry::new(1, 1, 1, v_all),
        Class::VecIntAlu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecSatAlu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecShift => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecMulI16 => ScheduleEntry::new(3, 1, 1, v_all),
        Class::VecMulI32 => ScheduleEntry::new(3, 1, 1, v_all),
        Class::VecMlaI16 => ScheduleEntry::new(3, 1, 1, v_all),
        Class::VecMlaI32 => ScheduleEntry::new(3, 1, 1, v_all),
        Class::VecF32Alu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecF64Alu => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecF32Mul => ScheduleEntry::new(3, 1, 1, v_all),
        Class::VecF64Mul => ScheduleEntry::new(3, 2, 1, v01),
        Class::VecFpFma => ScheduleEntry::new(3, 2, 1, v01),
        Class::VecFpDiv => ScheduleEntry::new(10, 12, 1, P0),
        Class::VecConvert => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecNarrow => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecWiden => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecWidenHigh => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecShuffleInLane => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecPermuteCrossLane => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecLaneInsertReg => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecLaneInsertMem => ScheduleEntry::fused(4, 2, 2, ld_all, v01),
        Class::VecLaneExtractReg => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecLaneExtractMem => ScheduleEntry::fused(2, 2, 2, v01, st_all),
        Class::VecTernlog => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecCrypto => ScheduleEntry::new(3, 1, 1, v_all),
        Class::VecGprTransfer => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecReduce => ScheduleEntry::new(4, 2, 1, v01),
        Class::VecLoad => ScheduleEntry::new(4, 2, 1, ld_all),
        Class::VecStore => ScheduleEntry::new(1, 2, 1, st_all),
        Class::Branch => ScheduleEntry::new(1, 2, 1, int01),
        Class::CallOrBarrier => ScheduleEntry::new(1, 4, 1, int_all),
        Class::ScalarAluMem => ScheduleEntry::fused(5, 2, 2, ld_all, int_all),
        Class::ScalarMulMem => ScheduleEntry::fused(7, 2, 2, ld_all, int01),
        Class::ScalarRmwMem => ScheduleEntry::fused(6, 2, 3, st_all, int_all),
        Class::VecIntAluMem
        | Class::VecSatAluMem
        | Class::VecShiftMem
        | Class::VecF32AluMem
        | Class::VecShuffleInLaneMem
        | Class::VecBroadcastMem => ScheduleEntry::fused(6, 2, 2, ld_all, v_all),
        Class::VecMulI16Mem | Class::VecMulI32Mem | Class::VecMlaI16Mem | Class::VecF32MulMem => {
            ScheduleEntry::fused(7, 2, 2, ld_all, v_all)
        }
        Class::VecF64AluMem
        | Class::VecConvertMem
        | Class::VecNarrowMem
        | Class::VecWidenMem
        | Class::VecPermuteCrossLaneMem => ScheduleEntry::fused(6, 2, 2, ld_all, v01),
        Class::VecF64MulMem | Class::VecFpFmaMem => ScheduleEntry::fused(7, 2, 2, ld_all, v01),
        Class::VecFpDivMem => ScheduleEntry::fused(14, 12, 2, ld_all, P0),
    }
}

const fn neoverse_v2_entry(class: InstructionSchedulingClass) -> ScheduleEntry {
    // Arm Neoverse V2 r0p2 SOG, issue 3.0, tables 2-1, 3-13..16, 3-18:
    // V0..V3 = P0..P3 (4 ALU/FMA pipes; 2 mul/shift/narrow/widen/shuffle pipes on V0|V1),
    // LS0..LS2 = P4..P6 (3 loads, 2 stores on LS0|LS1), INT0..INT3 = P7..P10.
    let v_all = mask4(P0, P1, P2, P3);
    let v01 = mask2(P0, P1);
    let ls_load = mask3(P4, P5, P6);
    let ls_store = mask2(P4, P5);
    let int_all = mask4(P7, P8, P9, P10);
    let int01 = mask2(P7, P8);

    use InstructionSchedulingClass as Class;
    match class {
        Class::ZeroIdiom => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::ScalarMove => ScheduleEntry::new(1, 1, 1, int_all),
        Class::ScalarAlu => ScheduleEntry::new(1, 1, 1, int_all),
        Class::ScalarLea => ScheduleEntry::new(1, 2, 1, int01),
        Class::ScalarShift => ScheduleEntry::new(1, 1, 1, int_all),
        Class::ScalarShiftedAlu => ScheduleEntry::new(1, 2, 1, int01),
        Class::ScalarSelect => ScheduleEntry::new(1, 2, 1, int01),
        Class::ScalarMul => ScheduleEntry::new(3, 2, 1, int01),
        Class::ScalarMadd => ScheduleEntry::new(3, 2, 1, int01),
        Class::ScalarDiv => ScheduleEntry::new(12, 16, 1, P7),
        Class::ScalarLoad => ScheduleEntry::new(4, 2, 1, ls_load),
        Class::ScalarStore => ScheduleEntry::new(1, 2, 1, ls_store),
        Class::ScalarFpMove => ScheduleEntry::new(2, 1, 1, v_all),
        Class::ScalarFpAlu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::ScalarFpMul => ScheduleEntry::new(3, 1, 1, v_all),
        Class::ScalarFpFma => ScheduleEntry::new(4, 1, 1, v_all),
        Class::ScalarFpDiv => ScheduleEntry::new(10, 12, 1, v01),
        Class::VecZero => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecCopy => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecIntAlu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecSatAlu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecShift => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecMulI16 => ScheduleEntry::new(4, 2, 1, v01),
        Class::VecMulI32 => ScheduleEntry::new(4, 2, 1, v01),
        Class::VecMlaI16 => ScheduleEntry::new(4, 2, 1, v01),
        Class::VecMlaI32 => ScheduleEntry::new(4, 2, 1, v01),
        Class::VecF32Alu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecF64Alu => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecF32Mul => ScheduleEntry::new(3, 1, 1, v_all),
        Class::VecF64Mul => ScheduleEntry::new(3, 1, 1, v_all),
        Class::VecFpFma => ScheduleEntry::new(4, 1, 1, v_all),
        Class::VecFpDiv => ScheduleEntry::new(10, 12, 1, v01),
        Class::VecConvert => ScheduleEntry::new(3, 2, 1, v01),
        Class::VecNarrow => ScheduleEntry::new(4, 2, 1, v01),
        Class::VecWiden => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecWidenHigh => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecShuffleInLane => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecPermuteCrossLane => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecLaneInsertReg => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecLaneInsertMem => ScheduleEntry::fused(5, 2, 2, ls_load, v01),
        Class::VecLaneExtractReg => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecLaneExtractMem => ScheduleEntry::fused(3, 2, 2, v01, ls_store),
        Class::VecTernlog => ScheduleEntry::new(2, 1, 1, v_all),
        Class::VecCrypto => ScheduleEntry::new(3, 2, 1, v01),
        Class::VecGprTransfer => ScheduleEntry::new(2, 2, 1, v01),
        Class::VecReduce => ScheduleEntry::new(4, 2, 1, v01),
        Class::VecLoad => ScheduleEntry::new(4, 2, 1, ls_load),
        Class::VecStore => ScheduleEntry::new(1, 2, 1, ls_store),
        Class::Branch => ScheduleEntry::new(1, 2, 1, int01),
        Class::CallOrBarrier => ScheduleEntry::new(1, 4, 1, int_all),
        Class::ScalarAluMem => ScheduleEntry::fused(5, 2, 2, ls_load, int_all),
        Class::ScalarMulMem => ScheduleEntry::fused(7, 2, 2, ls_load, int01),
        Class::ScalarRmwMem => ScheduleEntry::fused(6, 2, 3, ls_store, int_all),
        Class::VecIntAluMem | Class::VecSatAluMem | Class::VecF32AluMem | Class::VecF64AluMem => {
            ScheduleEntry::fused(6, 2, 2, ls_load, v_all)
        }
        Class::VecF32MulMem | Class::VecF64MulMem => ScheduleEntry::fused(7, 2, 2, ls_load, v_all),
        Class::VecFpFmaMem => ScheduleEntry::fused(8, 2, 2, ls_load, v_all),
        Class::VecShiftMem
        | Class::VecWidenMem
        | Class::VecShuffleInLaneMem
        | Class::VecPermuteCrossLaneMem
        | Class::VecBroadcastMem => ScheduleEntry::fused(6, 2, 2, ls_load, v01),
        Class::VecConvertMem => ScheduleEntry::fused(7, 2, 2, ls_load, v01),
        Class::VecMulI16Mem | Class::VecMulI32Mem | Class::VecMlaI16Mem | Class::VecNarrowMem => {
            ScheduleEntry::fused(8, 2, 2, ls_load, v01)
        }
        Class::VecFpDivMem => ScheduleEntry::fused(14, 12, 2, ls_load, v01),
    }
}

const fn neoverse_n2_entry(class: InstructionSchedulingClass) -> ScheduleEntry {
    // Arm Neoverse N2 r0p3 SOG, issue 5.0:
    // V0..V1 = P0..P1 (2 ALU/FMA pipes; 1 mul/shift/narrow/widen/shuffle pipe on V0),
    // LS0..LS2 = P2..P4, INT0..INT2 = P5..P7.
    let v01 = mask2(P0, P1);
    let v0 = P0;
    let ls_load = mask3(P2, P3, P4);
    let ls_store = mask2(P2, P3);
    let int_all = mask3(P5, P6, P7);

    use InstructionSchedulingClass as Class;
    match class {
        Class::ZeroIdiom => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::ScalarMove | Class::ScalarAlu | Class::ScalarShift => {
            ScheduleEntry::new(1, 2, 1, int_all)
        }
        Class::ScalarLea | Class::ScalarShiftedAlu | Class::ScalarSelect => {
            ScheduleEntry::new(1, 2, 1, mask2(P5, P6))
        }
        Class::ScalarMul | Class::ScalarMadd => ScheduleEntry::new(3, 4, 1, P5),
        Class::ScalarDiv => ScheduleEntry::new(12, 16, 1, P5),
        Class::ScalarLoad | Class::VecLoad => ScheduleEntry::new(4, 2, 1, ls_load),
        Class::ScalarStore | Class::VecStore => ScheduleEntry::new(1, 2, 1, ls_store),
        Class::ScalarFpMove
        | Class::ScalarFpAlu
        | Class::VecZero
        | Class::VecCopy
        | Class::VecIntAlu
        | Class::VecSatAlu
        | Class::VecF32Alu
        | Class::VecF64Alu
        | Class::VecTernlog => ScheduleEntry::new(2, 2, 1, v01),
        Class::ScalarFpMul | Class::VecF32Mul | Class::VecF64Mul => {
            ScheduleEntry::new(3, 2, 1, v01)
        }
        Class::ScalarFpFma | Class::VecFpFma => ScheduleEntry::new(4, 2, 1, v01),
        Class::ScalarFpDiv | Class::VecFpDiv => ScheduleEntry::new(10, 16, 1, v0),
        Class::VecShift
        | Class::VecWiden
        | Class::VecWidenHigh
        | Class::VecShuffleInLane
        | Class::VecPermuteCrossLane
        | Class::VecLaneInsertReg
        | Class::VecLaneExtractReg
        | Class::VecGprTransfer => ScheduleEntry::new(2, 4, 1, v0),
        Class::VecMulI16
        | Class::VecMulI32
        | Class::VecMlaI16
        | Class::VecMlaI32
        | Class::VecNarrow
        | Class::VecReduce => ScheduleEntry::new(4, 4, 1, v0),
        Class::VecConvert | Class::VecCrypto => ScheduleEntry::new(3, 4, 1, v0),
        Class::VecLaneInsertMem => ScheduleEntry::fused(5, 4, 2, ls_load, v0),
        Class::VecLaneExtractMem => ScheduleEntry::fused(3, 4, 2, v0, ls_store),
        Class::Branch => ScheduleEntry::new(1, 2, 1, mask2(P5, P6)),
        Class::CallOrBarrier => ScheduleEntry::new(1, 4, 1, int_all),
        Class::ScalarAluMem => ScheduleEntry::fused(5, 2, 2, ls_load, int_all),
        Class::ScalarMulMem => ScheduleEntry::fused(7, 4, 2, ls_load, P5),
        Class::ScalarRmwMem => ScheduleEntry::fused(6, 2, 3, ls_store, int_all),
        Class::VecIntAluMem | Class::VecSatAluMem | Class::VecF32AluMem | Class::VecF64AluMem => {
            ScheduleEntry::fused(6, 2, 2, ls_load, v01)
        }
        Class::VecF32MulMem | Class::VecF64MulMem => ScheduleEntry::fused(7, 2, 2, ls_load, v01),
        Class::VecFpFmaMem => ScheduleEntry::fused(8, 2, 2, ls_load, v01),
        Class::VecShiftMem
        | Class::VecWidenMem
        | Class::VecShuffleInLaneMem
        | Class::VecPermuteCrossLaneMem
        | Class::VecBroadcastMem => ScheduleEntry::fused(6, 4, 2, ls_load, v0),
        Class::VecConvertMem => ScheduleEntry::fused(7, 4, 2, ls_load, v0),
        Class::VecMulI16Mem | Class::VecMulI32Mem | Class::VecMlaI16Mem | Class::VecNarrowMem => {
            ScheduleEntry::fused(8, 4, 2, ls_load, v0)
        }
        Class::VecFpDivMem => ScheduleEntry::fused(14, 16, 2, ls_load, v0),
    }
}

const fn riscv_rvv_entry(class: InstructionSchedulingClass) -> ScheduleEntry {
    // SiFive P600/P670 RVV 1.0: 2 vector ALU pipes (VEXQ0..1 = P0..P1),
    // 2 load / 1 store (P2..P3), 3 scalar int pipes (P4..P6).
    let v01 = mask2(P0, P1);
    let v0 = P0;
    let ls_load = mask2(P2, P3);
    let ls_store = P2;
    let int_all = mask3(P4, P5, P6);

    use InstructionSchedulingClass as Class;
    match class {
        Class::ZeroIdiom => ScheduleEntry::new(0, 1, 1, ExecutionPortMask::EMPTY),
        Class::ScalarMove | Class::ScalarAlu | Class::ScalarShift => {
            ScheduleEntry::new(1, 2, 1, int_all)
        }
        Class::ScalarLea | Class::ScalarShiftedAlu | Class::ScalarSelect => {
            ScheduleEntry::new(1, 2, 1, mask2(P4, P5))
        }
        Class::ScalarMul | Class::ScalarMadd => ScheduleEntry::new(3, 4, 1, P4),
        Class::ScalarDiv => ScheduleEntry::new(14, 16, 1, P4),
        Class::ScalarLoad | Class::VecLoad => ScheduleEntry::new(4, 2, 1, ls_load),
        Class::ScalarStore | Class::VecStore => ScheduleEntry::new(1, 4, 1, ls_store),
        Class::ScalarFpMove
        | Class::VecZero
        | Class::VecCopy
        | Class::VecIntAlu
        | Class::VecSatAlu
        | Class::VecShift
        | Class::VecWiden
        | Class::VecWidenHigh
        | Class::VecTernlog => ScheduleEntry::new(2, 2, 1, v01),
        Class::ScalarFpAlu
        | Class::ScalarFpMul
        | Class::ScalarFpFma
        | Class::VecF32Alu
        | Class::VecF64Alu
        | Class::VecF32Mul
        | Class::VecF64Mul
        | Class::VecFpFma => ScheduleEntry::new(6, 2, 1, v01),
        Class::ScalarFpDiv | Class::VecFpDiv => ScheduleEntry::new(14, 16, 1, v0),
        Class::VecMulI16 | Class::VecMulI32 | Class::VecMlaI16 | Class::VecMlaI32 => {
            ScheduleEntry::new(6, 4, 1, v0)
        }
        Class::VecConvert | Class::VecShuffleInLane | Class::VecGprTransfer => {
            ScheduleEntry::new(3, 4, 1, v0)
        }
        Class::VecNarrow
        | Class::VecPermuteCrossLane
        | Class::VecLaneInsertReg
        | Class::VecLaneExtractReg
        | Class::VecCrypto
        | Class::VecReduce => ScheduleEntry::new(4, 4, 1, v0),
        Class::VecLaneInsertMem => ScheduleEntry::fused(6, 4, 2, ls_load, v0),
        Class::VecLaneExtractMem => ScheduleEntry::fused(4, 4, 2, v0, ls_store),
        Class::Branch => ScheduleEntry::new(1, 2, 1, mask2(P4, P5)),
        Class::CallOrBarrier => ScheduleEntry::new(1, 4, 1, int_all),
        Class::ScalarAluMem => ScheduleEntry::fused(5, 2, 2, ls_load, int_all),
        Class::ScalarMulMem => ScheduleEntry::fused(7, 4, 2, ls_load, P4),
        Class::ScalarRmwMem => ScheduleEntry::fused(6, 4, 3, ls_store, int_all),
        Class::VecIntAluMem | Class::VecSatAluMem | Class::VecShiftMem | Class::VecWidenMem => {
            ScheduleEntry::fused(6, 2, 2, ls_load, v01)
        }
        Class::VecF32AluMem
        | Class::VecF64AluMem
        | Class::VecF32MulMem
        | Class::VecF64MulMem
        | Class::VecFpFmaMem => ScheduleEntry::fused(10, 2, 2, ls_load, v01),
        Class::VecMulI16Mem | Class::VecMulI32Mem | Class::VecMlaI16Mem => {
            ScheduleEntry::fused(10, 4, 2, ls_load, v0)
        }
        Class::VecConvertMem | Class::VecShuffleInLaneMem | Class::VecBroadcastMem => {
            ScheduleEntry::fused(7, 4, 2, ls_load, v0)
        }
        Class::VecNarrowMem | Class::VecPermuteCrossLaneMem => {
            ScheduleEntry::fused(8, 4, 2, ls_load, v0)
        }
        Class::VecFpDivMem => ScheduleEntry::fused(18, 16, 2, ls_load, v0),
    }
}

const fn generic_entry(class: InstructionSchedulingClass) -> ScheduleEntry {
    let base = apple_m4_entry(class);
    use InstructionSchedulingClass as Class;
    match class {
        Class::VecF32Alu => ScheduleEntry::new(2, 2, 1, mask2(P0, P1)),
        Class::VecF32Mul => ScheduleEntry::new(3, 2, 1, mask2(P0, P1)),
        Class::VecShuffleInLane => ScheduleEntry::new(2, 4, 1, P0),
        Class::VecPermuteCrossLane | Class::VecLaneInsertReg | Class::VecLaneExtractReg => {
            ScheduleEntry::new(3, 4, 1, P0)
        }
        Class::VecLaneInsertMem => ScheduleEntry::fused(6, 4, 2, mask3(P4, P5, P6), P0),
        Class::VecLaneExtractMem => ScheduleEntry::fused(3, 4, 2, P0, P7),
        Class::ZeroIdiom
        | Class::ScalarMove
        | Class::ScalarAlu
        | Class::ScalarLea
        | Class::ScalarShift
        | Class::ScalarShiftedAlu
        | Class::ScalarSelect
        | Class::ScalarMul
        | Class::ScalarMadd
        | Class::ScalarDiv
        | Class::ScalarLoad
        | Class::ScalarStore
        | Class::ScalarFpMove
        | Class::ScalarFpAlu
        | Class::ScalarFpMul
        | Class::ScalarFpFma
        | Class::ScalarFpDiv
        | Class::VecZero
        | Class::VecCopy
        | Class::VecIntAlu
        | Class::VecSatAlu
        | Class::VecShift
        | Class::VecMulI16
        | Class::VecMulI32
        | Class::VecMlaI16
        | Class::VecMlaI32
        | Class::VecF64Alu
        | Class::VecF64Mul
        | Class::VecFpFma
        | Class::VecFpDiv
        | Class::VecConvert
        | Class::VecNarrow
        | Class::VecWiden
        | Class::VecWidenHigh
        | Class::VecTernlog
        | Class::VecCrypto
        | Class::VecGprTransfer
        | Class::VecReduce
        | Class::VecLoad
        | Class::VecStore
        | Class::Branch
        | Class::CallOrBarrier
        | Class::ScalarAluMem
        | Class::ScalarMulMem
        | Class::ScalarRmwMem
        | Class::VecIntAluMem
        | Class::VecSatAluMem
        | Class::VecShiftMem
        | Class::VecMulI16Mem
        | Class::VecMulI32Mem
        | Class::VecMlaI16Mem
        | Class::VecF32AluMem
        | Class::VecF64AluMem
        | Class::VecF32MulMem
        | Class::VecF64MulMem
        | Class::VecFpFmaMem
        | Class::VecFpDivMem
        | Class::VecConvertMem
        | Class::VecNarrowMem
        | Class::VecWidenMem
        | Class::VecShuffleInLaneMem
        | Class::VecPermuteCrossLaneMem
        | Class::VecBroadcastMem => base,
    }
}

macro_rules! tabulate {
    ($classify:ident) => {{
        let mut table = [ScheduleEntry::ZERO; InstructionSchedulingClass::COUNT];
        let mut index = 0;
        while index < InstructionSchedulingClass::COUNT {
            table[index] = $classify(InstructionSchedulingClass::ALL[index]);
            index += 1;
        }
        table
    }};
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
            excess_op_penalty_quarter_cycles: 1,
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
        schedule: tabulate!(apple_m4_entry),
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
            excess_op_penalty_quarter_cycles: 1,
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
        schedule: tabulate!(neoverse_v2_entry),
    };

    // Arm Neoverse N2 r0p3 SOG, issue 5.0, tables 3-23, 3-25, 3-27,
    // 3-29, 3-33 and §4.1. https://support.arm.com/documentation/109914/0500/
    pub const ARM64_NEOVERSE_N2: Self = Self {
        frontend: FrontendBudget {
            issue_width: 5,
            hot_loop_op_limit: 96,
            hot_loop_byte_limit: 384,
            excess_op_penalty_quarter_cycles: 2,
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
        schedule: tabulate!(neoverse_n2_entry),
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
            excess_op_penalty_quarter_cycles: 2,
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
        schedule: tabulate!(zen4_entry),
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
            excess_op_penalty_quarter_cycles: 2,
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
        schedule: tabulate!(skylake_entry),
        ..Self::X86_64_ZEN4
    };

    // https://uops.info/csv/ADL-P-Measurements.csv
    // Alder Lake performance cores. No separate Raptor Lake dataset.
    pub const X86_64_ALDER_LAKE_P: Self = Self {
        frontend: FrontendBudget {
            issue_width: 6,
            hot_loop_op_limit: 80,
            hot_loop_byte_limit: 448,
            excess_op_penalty_quarter_cycles: 2,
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
        schedule: tabulate!(alder_lake_p_entry),
        ..Self::X86_64_SKYLAKE
    };

    // SiFive Performance P600/P670 RVV 1.0 (VLEN=128, DLEN=128, LMUL=1):
    // 4-wide OoO dispatch, 2x 128-bit vector ALU pipes (VEXQ0/VEXQ1, 2-cycle
    // integer ALU), 6-cycle vector integer multiply/MAC and FP add/mul/FMA,
    // 32 architectural vector registers (v0..v31) leaving 4 headroom.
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
            excess_op_penalty_quarter_cycles: 2,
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
        schedule: tabulate!(riscv_rvv_entry),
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
            excess_op_penalty_quarter_cycles: 2,
        },
        shuffle_in_lane: OpCost::new(2, 4),
        permute_cross_lane: OpCost::new(3, 4),
        lane_insert_reg: OpCost::new(3, 4),
        lane_insert_mem: OpCost::new(6, 4),
        lane_extract_reg: OpCost::new(3, 4),
        lane_extract_mem: OpCost::new(3, 4),
        shuffle_ports: 1,
        schedule: tabulate!(generic_entry),
        ..Self::APPLE_M4
    };

    /// Look up the static microarchitecture cost model for a validated
    /// `MicroarchProfile`.
    pub const fn for_microarch(profile: MicroarchProfile) -> &'static Self {
        match profile {
            MicroarchProfile::AppleM4 => &Self::APPLE_M4,
            MicroarchProfile::Arm64NeoverseV2 => &Self::ARM64_NEOVERSE_V2,
            MicroarchProfile::Arm64NeoverseN2 => &Self::ARM64_NEOVERSE_N2,
            MicroarchProfile::X86_64Zen4 => &Self::X86_64_ZEN4,
            MicroarchProfile::X86_64Skylake => &Self::X86_64_SKYLAKE,
            MicroarchProfile::X86_64AlderLakeP => &Self::X86_64_ALDER_LAKE_P,
            MicroarchProfile::Riscv64Rvv => &Self::RISCV64_RVV,
            MicroarchProfile::Generic => &Self::GENERIC,
        }
    }

    pub const fn for_target(target: NativeTarget) -> &'static Self {
        Self::for_microarch(MicroarchProfile::default_for_target(target))
    }

    /// Look up the single-source-of-truth timing and execution-port entry for `class`.
    #[inline]
    pub const fn entry(&self, class: InstructionSchedulingClass) -> ScheduleEntry {
        self.schedule[class.index()]
    }

    /// Look up the timing and execution-port entry for a concrete `SelectedInstructionKind`.
    #[inline]
    pub const fn instruction_entry(&self, kind: SelectedInstructionKind) -> ScheduleEntry {
        self.entry(kind.scheduling_class())
    }

    /// Bottleneck issue time in quarter-cycles for an accumulated `PortPressure` vector:
    /// `max(total_uops / issue_width, max_over_ports(port_pressure[p]))`.
    #[inline]
    pub fn port_issue_quarter_cycles(&self, pressure: &PortPressure) -> u32 {
        pressure.bottleneck_issue_quarter_cycles(self.frontend.issue_width)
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

    pub(crate) fn loop_issue_quarter_cycles(
        &self,
        loads: u32,
        stores: u32,
        instructions: u32,
    ) -> u32 {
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
    pub const fn shuffle_issue_quarter_cycles(&self, shuffles: u32) -> u32 {
        let ports = if self.shuffle_ports == 0 {
            1
        } else {
            self.shuffle_ports
        };
        shuffles.saturating_mul(4).div_ceil(ports)
    }

    /// Quarter-cycle penalty for a loop body exceeding the front-end op-cache or byte ceiling.
    pub const fn frontend_penalty_quarter_cycles(
        &self,
        decoded_ops: u32,
        encoded_bytes: u32,
    ) -> u32 {
        self.frontend
            .penalty_quarter_cycles(decoded_ops, encoded_bytes)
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
        for (profile, expected) in [
            (MicroarchProfile::AppleM4, SimdProfile::APPLE_M4),
            (
                MicroarchProfile::Arm64NeoverseV2,
                SimdProfile::ARM64_NEOVERSE_V2,
            ),
            (
                MicroarchProfile::Arm64NeoverseN2,
                SimdProfile::ARM64_NEOVERSE_N2,
            ),
            (MicroarchProfile::X86_64Zen4, SimdProfile::X86_64_ZEN4),
            (MicroarchProfile::X86_64Skylake, SimdProfile::X86_64_SKYLAKE),
            (
                MicroarchProfile::X86_64AlderLakeP,
                SimdProfile::X86_64_ALDER_LAKE_P,
            ),
            (MicroarchProfile::Riscv64Rvv, SimdProfile::RISCV64_RVV),
            (MicroarchProfile::Generic, SimdProfile::GENERIC),
        ] {
            assert_eq!(*SimdProfile::for_microarch(profile), expected);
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
                    accumulate.cycles_per_issue_quarter_cycles,
                    multiply.cycles_per_issue_quarter_cycles
                        + profile.int_alu.cycles_per_issue_quarter_cycles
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
        assert_eq!(
            SimdProfile::ARM64_NEOVERSE_V2.loop_issue_quarter_cycles(3, 0, 3),
            4
        );
        assert_eq!(
            SimdProfile::ARM64_NEOVERSE_V2.loop_issue_quarter_cycles(3, 1, 4),
            6
        );
        let zen4 = SimdProfile::X86_64_ZEN4;
        assert_eq!(zen4.loop_issue_quarter_cycles(0, 0, 6), 4);
        assert_eq!(zen4.loop_issue_quarter_cycles(3, 0, 3), 4);
        assert_eq!(zen4.loop_issue_quarter_cycles(2, 1, 3), 4);
        assert_eq!(zen4.loop_issue_quarter_cycles(0, 2, 2), 4);
        assert_eq!(zen4.loop_issue_quarter_cycles(3, 1, 4), 6);
        let skylake = SimdProfile::X86_64_SKYLAKE;
        let alder_lake = SimdProfile::X86_64_ALDER_LAKE_P;
        assert_eq!(skylake.loop_issue_quarter_cycles(3, 0, 3), 6);
        assert_eq!(skylake.loop_issue_quarter_cycles(0, 2, 2), 8);
        assert_eq!(alder_lake.loop_issue_quarter_cycles(3, 2, 5), 5);
        for intel in [skylake, alder_lake] {
            assert_eq!(intel.loop_issue_quarter_cycles(0, 0, 6), 6);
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
            SimdProfile::X86_64_ZEN4.loop_issue_quarter_cycles(u32::MAX, 0, 0),
            u32::MAX.div_ceil(3)
        );
        assert_eq!(
            SimdProfile::X86_64_ZEN4.loop_issue_quarter_cycles(0, u32::MAX, 0),
            u32::MAX.div_ceil(2)
        );
        assert_eq!(
            SimdProfile::RISCV64_RVV.recurrent_mla_i32(),
            OpCost::new(6, 4)
        );
        assert_eq!(
            SimdProfile::RISCV64_RVV.loop_issue_quarter_cycles(2, 0, 4),
            4
        );
        assert_eq!(
            SimdProfile::RISCV64_RVV.loop_issue_quarter_cycles(2, 1, 4),
            6
        );
    }

    #[test]
    fn lane_insert_extract_shuffle_ports_and_frontend_budgets_distinguish_zen4_and_m4() {
        let zen4 = SimdProfile::X86_64_ZEN4;
        let m4 = SimdProfile::APPLE_M4;
        let skylake = SimdProfile::X86_64_SKYLAKE;

        // Zen 4 has 2 shuffle ports vs Skylake's 1 and Apple M4's 4.
        assert_eq!(zen4.shuffle_issue_quarter_cycles(4), 8);
        assert_eq!(skylake.shuffle_issue_quarter_cycles(4), 16);
        assert_eq!(m4.shuffle_issue_quarter_cycles(4), 4);

        // Memory-form lane insert carries load latency on top of reg-form insert.
        assert!(zen4.lane_insert_mem.latency > zen4.lane_insert_reg.latency);
        assert!(m4.lane_insert_mem.latency > m4.lane_insert_reg.latency);

        // Frontend hot-loop budget: zero penalty inside limit, nonzero above.
        assert_eq!(zen4.frontend_penalty_quarter_cycles(96, 512), 0);
        assert!(zen4.frontend_penalty_quarter_cycles(112, 512) > 0);
        assert!(zen4.frontend_penalty_quarter_cycles(96, 600) > 0);
        assert_eq!(m4.frontend_penalty_quarter_cycles(128, 600), 0);
        assert!(m4.frontend_penalty_quarter_cycles(220, 800) > 0);
    }

    #[test]
    fn unified_schedule_table_agrees_with_profile_op_costs() {
        for profile in [
            SimdProfile::APPLE_M4,
            SimdProfile::ARM64_NEOVERSE_V2,
            SimdProfile::ARM64_NEOVERSE_N2,
            SimdProfile::X86_64_ZEN4,
            SimdProfile::X86_64_SKYLAKE,
            SimdProfile::X86_64_ALDER_LAKE_P,
            SimdProfile::RISCV64_RVV,
            SimdProfile::GENERIC,
        ] {
            assert_eq!(
                profile.entry(InstructionSchedulingClass::VecZero).op_cost(),
                profile.zero
            );
            assert_eq!(
                profile.entry(InstructionSchedulingClass::VecCopy).op_cost(),
                profile.copy
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecIntAlu)
                    .op_cost(),
                profile.int_alu
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecSatAlu)
                    .op_cost(),
                profile.saturating_alu
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecShift)
                    .op_cost(),
                profile.shift
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecMulI16)
                    .op_cost(),
                profile.mul_i16
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecMulI32)
                    .op_cost(),
                profile.mul_i32
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecMlaI16)
                    .op_cost(),
                profile.mla_i16
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecMlaI32)
                    .op_cost(),
                profile.mla_i32
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecF32Alu)
                    .op_cost(),
                profile.f32_alu
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecF64Alu)
                    .op_cost(),
                profile.f64_alu
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecF32Mul)
                    .op_cost(),
                profile.f32_mul
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecF64Mul)
                    .op_cost(),
                profile.f64_mul
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecFpFma)
                    .op_cost(),
                profile.fp_fma
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecNarrow)
                    .op_cost(),
                profile.narrow
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecWiden)
                    .op_cost(),
                profile.widen
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecWidenHigh)
                    .op_cost(),
                profile.widen_high
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecShuffleInLane)
                    .op_cost(),
                profile.shuffle_in_lane
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecPermuteCrossLane)
                    .op_cost(),
                profile.permute_cross_lane
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecLaneInsertReg)
                    .op_cost(),
                profile.lane_insert_reg
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecLaneInsertMem)
                    .op_cost(),
                profile.lane_insert_mem
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecLaneExtractReg)
                    .op_cost(),
                profile.lane_extract_reg
            );
            assert_eq!(
                profile
                    .entry(InstructionSchedulingClass::VecLaneExtractMem)
                    .op_cost(),
                profile.lane_extract_mem
            );
        }
    }

    #[test]
    fn port_contention_distinguishes_skylake_p5_zen4_disjoint_fp_and_m4_four_pipe() {
        let skylake = SimdProfile::X86_64_SKYLAKE;
        let zen4 = SimdProfile::X86_64_ZEN4;
        let m4 = SimdProfile::APPLE_M4;
        let v2 = SimdProfile::ARM64_NEOVERSE_V2;

        // 4 independent in-lane shuffles (`vpshufb` / `tbl`):
        // Skylake saturates Port 5 (4.0 cycles = 16 q4), Zen 4 & Neoverse V2 use 2 pipes (8 q4),
        // Apple M4 uses all 4 vector pipes (4 q4).
        let shuffle_quarter_cycles = |profile: &SimdProfile| {
            let mut pressure = PortPressure::new();
            pressure.add_entry_repeated(
                profile.entry(InstructionSchedulingClass::VecShuffleInLane),
                4,
            );
            profile.port_issue_quarter_cycles(&pressure)
        };
        assert_eq!(shuffle_quarter_cycles(&skylake), 16);
        assert_eq!(shuffle_quarter_cycles(&zen4), 8);
        assert_eq!(shuffle_quarter_cycles(&v2), 8);
        assert_eq!(shuffle_quarter_cycles(&m4), 4);

        // On AMD Zen 4, `vpmullw` (FP0|FP3) and `vpshufb` (FP1|FP2) execute on completely
        // disjoint vector pipes: 2x mul + 2x shuffle completes in 1.0 cycle (4 q4), whereas
        // 4x mul contending on FP0|FP3 takes 2.0 cycles (8 q4).
        let mut zen4_disjoint = PortPressure::new();
        zen4_disjoint.add_entry_repeated(zen4.entry(InstructionSchedulingClass::VecMulI16), 2);
        zen4_disjoint
            .add_entry_repeated(zen4.entry(InstructionSchedulingClass::VecShuffleInLane), 2);
        assert_eq!(zen4.port_issue_quarter_cycles(&zen4_disjoint), 4);

        let mut zen4_contending = PortPressure::new();
        zen4_contending.add_entry_repeated(zen4.entry(InstructionSchedulingClass::VecMulI16), 4);
        assert_eq!(zen4.port_issue_quarter_cycles(&zen4_contending), 8);

        // On Intel Skylake, the same 2x mul (P0|P1) + 2x shuffle (P5) kernel is bottlenecked
        // by Port 5 at 2.0 cycles (8 q4).
        let mut skylake_mixed = PortPressure::new();
        skylake_mixed.add_entry_repeated(skylake.entry(InstructionSchedulingClass::VecMulI16), 2);
        skylake_mixed.add_entry_repeated(
            skylake.entry(InstructionSchedulingClass::VecShuffleInLane),
            2,
        );
        assert_eq!(skylake.port_issue_quarter_cycles(&skylake_mixed), 8);

        // Instruction-kind lookup routes through the same unified table.
        assert_eq!(
            zen4.instruction_entry(SelectedInstructionKind::PackedShuffleBytesU8x32Reg),
            zen4.entry(InstructionSchedulingClass::VecShuffleInLane)
        );
        assert_eq!(
            zen4.instruction_entry(SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg),
            zen4.entry(InstructionSchedulingClass::VecMlaI16)
        );
    }

    #[test]
    fn x86_microarch_vecload_cmov_and_dual_port_fused_entries_match_hardware() {
        let zen4 = SimdProfile::X86_64_ZEN4;
        let skylake = SimdProfile::X86_64_SKYLAKE;
        let alder_lake = SimdProfile::X86_64_ALDER_LAKE_P;

        // Zen 4 XMM/YMM L1D load-to-use latency is 7 cycles, matching VecLaneInsertMem.
        assert_eq!(
            zen4.entry(InstructionSchedulingClass::VecLoad)
                .latency_cycles,
            7
        );
        // cmovcc r, r is 1 cycle on Zen 4 (4 ALU pipes), Skylake (p06), and Alder Lake-P (p06).
        assert_eq!(
            zen4.entry(InstructionSchedulingClass::ScalarSelect),
            ScheduleEntry::new(1, 1, 1, mask4(P7, P8, P9, P10))
        );
        assert_eq!(
            skylake.entry(InstructionSchedulingClass::ScalarSelect),
            ScheduleEntry::new(1, 2, 1, mask2(P0, P3))
        );
        assert_eq!(
            alder_lake.entry(InstructionSchedulingClass::ScalarSelect),
            ScheduleEntry::new(1, 2, 1, mask2(P0, P3))
        );

        // Multi-port micro-fused load+op / op+store entries split port pressure across both pipes.
        let zen4_insert_mem = zen4.entry(InstructionSchedulingClass::VecLaneInsertMem);
        assert_eq!(zen4_insert_mem.execution_port_mask, mask3(P4, P5, P6));
        assert_eq!(zen4_insert_mem.secondary_port_mask, mask2(P1, P2));
        let zen4_extract_mem = zen4.entry(InstructionSchedulingClass::VecLaneExtractMem);
        assert_eq!(zen4_extract_mem.execution_port_mask, mask2(P1, P2));
        assert_eq!(zen4_extract_mem.secondary_port_mask, mask2(P4, P5));

        let skl_insert_mem = skylake.entry(InstructionSchedulingClass::VecLaneInsertMem);
        assert_eq!(skl_insert_mem.execution_port_mask, mask2(P4, P5));
        assert_eq!(skl_insert_mem.secondary_port_mask, P2);
        let skl_extract_mem = skylake.entry(InstructionSchedulingClass::VecLaneExtractMem);
        assert_eq!(skl_extract_mem.execution_port_mask, P2);
        assert_eq!(skl_extract_mem.secondary_port_mask, P6);

        // Folded scalar R, M ops carry load + op latency and split AGU + ALU/mul port masks.
        let zen4_alu_mem = zen4.entry(InstructionSchedulingClass::ScalarAluMem);
        assert_eq!(zen4_alu_mem.latency_cycles, 5);
        assert_eq!(zen4_alu_mem.execution_port_mask, mask3(P4, P5, P6));
        assert_eq!(zen4_alu_mem.secondary_port_mask, mask4(P7, P8, P9, P10));

        let zen4_mul_mem = zen4.entry(InstructionSchedulingClass::ScalarMulMem);
        assert_eq!(zen4_mul_mem.latency_cycles, 7);
        assert_eq!(zen4_mul_mem.execution_port_mask, mask3(P4, P5, P6));
        assert_eq!(zen4_mul_mem.secondary_port_mask, P8);

        let skl_mul_mem = skylake.entry(InstructionSchedulingClass::ScalarMulMem);
        assert_eq!(skl_mul_mem.latency_cycles, 7);
        assert_eq!(skl_mul_mem.execution_port_mask, mask2(P4, P5));
        assert_eq!(skl_mul_mem.secondary_port_mask, P1);

        // Folded vector load+op entries carry VecLoad + op latency and split load + FP pipes.
        let zen4_vec_alu_mem = zen4.entry(InstructionSchedulingClass::VecIntAluMem);
        assert_eq!(zen4_vec_alu_mem.latency_cycles, 8);
        assert_eq!(zen4_vec_alu_mem.execution_port_mask, mask3(P4, P5, P6));
        assert_eq!(zen4_vec_alu_mem.secondary_port_mask, mask4(P0, P1, P2, P3));

        let zen4_vec_fma_mem = zen4.entry(InstructionSchedulingClass::VecFpFmaMem);
        assert_eq!(zen4_vec_fma_mem.latency_cycles, 11);
        assert_eq!(zen4_vec_fma_mem.execution_port_mask, mask3(P4, P5, P6));
        assert_eq!(zen4_vec_fma_mem.secondary_port_mask, mask2(P0, P1));
    }
}
