// Bottom-up Sethi-Ullman register-pressure-aware DP extractor over `AeGraph`.
// We run in topological order over canonical e-classes, tracking GPR and vector
// register-file pressure independently via the generalized Ershov recurrence
// (`1` for leaves, `r_a` for unary, `max(r_a, r_b)` or `r_a + 1` for binary,
// and `max_i (r_i + i)` over descending distinct child needs for k-ary nodes)
// and charging `max(0, needed - budget) * spill_penalty` per file. For native
// SIMD roots we rank on `bottleneck_quarter_cycles` (the greater of critical path and issue
// demand, plus vector spills via `simd.rs`) before encoded bytes; x86 scalar
// regions compare excess GPR demand before size. Shared subgraphs can beat
// the tree winner, so we score sharing-aware re-solves and — when enabled —
// bounded-treewidth exact byte extraction (`bounded.rs`) on the same complete-
// schedule `ForestScore`, then reconstruct evaluation order by scheduling
// children in descending `regs_needed` order to minimize peak live pressure.

// Scope boundary: we only rank legal alternatives admitted by the caller's
// `can_emit` predicate and never introduce rewrites. Pricing is all-or-nothing:
// if any legal competing node lacks a byte price, we clear the entire price
// table and fall back to the latency/pressure objective rather than dropping
// unpriced alternatives.

// Provenance: scalar latency and throughput constants were calibrated with
// `aegraph/bytes/cost_calibrator.rs` (M4 baseline: 0.254 ns 1-cycle `add`),
// SIMD operation and spill costs come from `SimdProfile`. The function
// machine context supplies the physical budgets at each extraction block.

use selected_instruction_analyses::FunctionMachineContext;
pub(crate) use selected_instruction_analyses::simd_cost::OpCost;
use selected_instruction_analyses::simd_cost::{
    PortPressure, RegisterBudget, ScheduleEntry, SimdProfile,
};
use selected_instructions::{InstructionSchedulingClass, SelectedBlockId};
use target::{Architecture, NativeTarget};

pub(crate) mod bitwise;
mod bounded;
mod simd;
pub(super) use simd::{placed_gpr_pressure, placed_scalar_score, placed_score};

use super::egraph::{AeGraph, EClassId, ENode, ENodeId, RegFileClass};
use crate::selected_rewrites::vector_promotion::ScratchArena;

/// Calibrated per-ISA instruction latency, reciprocal-throughput, and register
/// file budget table for bottom-up Sethi-Ullman DP extraction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct IsaCostTable {
    pub(crate) simd: SimdProfile,
    /// Simple scalar ALU (`add`, `sub`, `and`, `or`, `xor`, `not`, `zext`, `sext`).
    pub(crate) alu: OpCost,
    /// Scalar immediate shift / bitfield mask (`lsl`, `lsr`, `asr`, `shl`, `shr`, `and mask`).
    pub(crate) shift_bitwise: OpCost,
    /// AArch64 shifted-operand ALU (`add/sub/and/orr/eor Xd, Xn, Xm, shift #k`).
    pub(crate) shifted_alu: OpCost,
    /// Scaled-add / 3-operand `lea` (`add Xd, Xn, Xm, lsl #k` or `lea dst, [base + idx*scale]`).
    pub(crate) lea_3op: OpCost,
    /// Scalar 64-bit multiply (`mul` / `imul`).
    pub(crate) mul: OpCost,
    /// Scalar fused multiply-add (`madd`: 3 cycles on AArch64, beating `mul`+`add` = 4).
    pub(crate) madd: OpCost,
    /// Scalar fused multiply-subtract (`msub`: 3 cycles on AArch64, beating `mul`+`sub` = 4).
    pub(crate) msub: OpCost,
    /// Conditional select (`csel` = 1 cyc on AArch64; `cmovcc` = 2 cyc on x86-64).
    pub(crate) select: OpCost,
}

impl IsaCostTable {
    // Keep the existing scalar assumptions independent of SIMD tuning.
    // The M4 host calibration used a 0.254 ns add as one cycle. Dependent
    // add/shift/select took one cycle, mul/madd/msub three. Independent
    // mul, madd and select took 0.40, 0.54 and 0.53 cycles respectively.
    // See aegraph/bytes/cost_calibrator.rs for the chains.
    pub(crate) const fn for_microarch(profile: target::MicroarchProfile) -> Self {
        let simd = *SimdProfile::for_microarch(profile);
        Self {
            simd,
            alu: simd.entry(InstructionSchedulingClass::ScalarAlu).op_cost(),
            shift_bitwise: simd
                .entry(InstructionSchedulingClass::ScalarShift)
                .op_cost(),
            shifted_alu: simd
                .entry(InstructionSchedulingClass::ScalarShiftedAlu)
                .op_cost(),
            lea_3op: simd.entry(InstructionSchedulingClass::ScalarLea).op_cost(),
            mul: simd.entry(InstructionSchedulingClass::ScalarMul).op_cost(),
            madd: simd.entry(InstructionSchedulingClass::ScalarMadd).op_cost(),
            msub: simd.entry(InstructionSchedulingClass::ScalarMadd).op_cost(),
            select: simd
                .entry(InstructionSchedulingClass::ScalarSelect)
                .op_cost(),
        }
    }
}

/// The implicit scalar normalization and vector paths retain both existing
/// algorithms. An explicit graph selection can run either one in isolation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SearchPolicy {
    pub(crate) exact: bool, // Enables bounded-treewidth exact byte extraction (`bounded.rs`).
    pub(crate) revisit: bool, // Enables post-placement copy/reuse revisit passes.
    pub(crate) extended: bool, // Scales `bounded.rs` row and work budgets by 8x.
    pub(crate) lookback: bool, // Enables cross-barrier lookback folding into the preceding pure producer.
}

impl SearchPolicy {
    pub(crate) const BASELINE: Self = Self {
        exact: true,
        revisit: true,
        extended: false,
        lookback: cfg!(feature = "region-lookback"),
    };

    pub(crate) fn resolved(self) -> Self {
        if !self.exact && !self.revisit {
            Self {
                extended: self.extended,
                lookback: self.lookback,
                ..Self::BASELINE
            }
        } else {
            self
        }
    }
}

/// Hardware cost model for bottom-up Sethi-Ullman DP extraction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct TargetCostModel {
    pub(crate) search: SearchPolicy,
    pub(crate) arch: Architecture,
    /// Available general-purpose register budget before spills occur
    /// after applying the function context at the extraction block.
    pub(crate) target_reg_budget: u16,
    /// Penalty in cycles per GPR exceeding `target_reg_budget`.
    pub(crate) spill_penalty_per_reg: u32,
    /// XMM and YMM views share one physical vector register budget.
    pub(crate) target_vec_reg_budget: u16,
    pub(super) wide_region: bool,
    /// Penalty in cycles per vector register exceeding `target_vec_reg_budget`.
    pub(crate) vec_spill_penalty_per_reg: u32,
    /// When true (hot loops / PGO-hot blocks), rank scalar GPR regions by
    /// `MicroarchModel` critical-path latency + execution-port pressure rather
    /// than encoded byte size, still keeping GPR spill pressure first.
    pub(crate) optimize_scalar_for_speed: bool,
    /// Per-ISA calibrated latency and reciprocal-throughput table.
    pub(crate) table: IsaCostTable,
}

impl TargetCostModel {
    fn scalar_pressure(&self, needed: u16) -> u16 {
        if self.arch == Architecture::X86_64 {
            needed.saturating_sub(self.target_reg_budget)
        } else {
            0
        }
    }

    fn register_budget(&self) -> RegisterBudget {
        RegisterBudget {
            gpr: self.target_reg_budget,
            vector: self.target_vec_reg_budget,
            gpr_spill_cycles: self.spill_penalty_per_reg,
            vector_spill_cycles: self.vec_spill_penalty_per_reg,
        }
    }

    // Architecture-only test fixtures use the historical Arm baseline.
    #[cfg(test)]
    pub(crate) fn for_architecture(architecture: Architecture) -> Self {
        Self::for_target(match architecture {
            Architecture::Aarch64 => NativeTarget::macos_arm64(),
            Architecture::X86_64 => NativeTarget::linux_x64(),
            Architecture::Alpha => NativeTarget::alpha_bootstrap(),
            Architecture::Riscv64 => NativeTarget::linux_riscv64(),
            Architecture::Wasm32 => NativeTarget::wasm32_wasi(),
            Architecture::Wasm64 => NativeTarget::wasm64_wasi(),
        })
    }

    #[cfg(test)]
    pub(crate) const fn for_target(target: NativeTarget) -> Self {
        Self::for_target_and_profile(target, target::MicroarchProfile::default_for_target(target))
    }

    pub(crate) const fn for_target_and_profile(
        target: NativeTarget,
        profile: target::MicroarchProfile,
    ) -> Self {
        let table = IsaCostTable::for_microarch(profile);
        let registers = table.simd.registers;
        Self {
            arch: target.architecture,
            search: SearchPolicy::BASELINE,
            target_reg_budget: registers.gpr,
            spill_penalty_per_reg: registers.gpr_spill_cycles,
            target_vec_reg_budget: registers.vector,
            wide_region: false,
            vec_spill_penalty_per_reg: registers.vector_spill_cycles,
            optimize_scalar_for_speed: false,
            table,
        }
    }

    pub(crate) const fn for_hot_scalar(mut self, enabled: bool) -> Self {
        self.optimize_scalar_for_speed = enabled;
        self
    }

    pub(super) const fn prices_hot_scalar(&self) -> bool {
        self.optimize_scalar_for_speed
            && matches!(self.arch, Architecture::Aarch64 | Architecture::X86_64)
    }

    pub(crate) fn for_machine(machine: &FunctionMachineContext) -> Self {
        Self::for_target_and_profile(machine.target(), machine.microarch_profile())
    }

    pub(crate) fn at_block(
        mut self,
        machine: &FunctionMachineContext,
        block: SelectedBlockId,
    ) -> Self {
        let budget = machine.register_budget_at_block(block, &self.table.simd, true, false);
        self.target_reg_budget = budget.gpr;
        self.target_vec_reg_budget = budget.vector;
        // Keep the tuning budget in the profile. The physical model can expose
        // more registers than the effective YMM budget, especially with EVEX.
        self
    }

    pub(super) fn for_wide_region(mut self) -> Self {
        self.wide_region = true;
        self.target_vec_reg_budget = self
            .target_vec_reg_budget
            .min(self.table.simd.registers.vector);
        // Match SimdProfile::loop_registers(true) for a YMM spill and reload.
        self.vec_spill_penalty_per_reg = self.vec_spill_penalty_per_reg.saturating_add(1);
        self
    }

    pub(super) const fn prices_simd(&self) -> bool {
        matches!(self.arch, Architecture::Aarch64 | Architecture::X86_64)
    }

    /// Calibrated `(latency, cycles_per_issue_quarter_cycles)` of executing a single `ENode`
    /// on the target ISA.
    #[inline]
    pub(crate) const fn node_cost(&self, node: ENode) -> OpCost {
        let table = &self.table;
        let simd = &table.simd;
        match node {
            ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..) => {
                OpCost::new(0, 0)
            }
            ENode::PureOp(operation, _) => simd.entry(operation.schedule).op_cost(),
            ENode::Const(value) => {
                let latency = self.const_materialize_cost(value);
                OpCost::new(latency, (latency as u16).saturating_mul(2))
            }
            ENode::Add(_, _)
            | ENode::Sub(_, _)
            | ENode::SubImm(_, _)
            | ENode::And(_, _)
            | ENode::Or(_, _)
            | ENode::Xor(_, _)
            | ENode::Not(_)
            | ENode::Zext(_, _)
            | ENode::Sext(_, _) => table.alu,
            ENode::AddImm(_, _) | ENode::AddShiftedLeft { .. } => table.lea_3op,
            ENode::ShiftedAlu { .. } => table.shifted_alu,
            ENode::ShlImm(_, _)
            | ENode::ShrUImm(_, _)
            | ENode::ShrSImm(_, _)
            | ENode::AndMask(_, _)
            | ENode::ExtractBits(..) => table.shift_bitwise,
            ENode::Mul(_, _) | ENode::MulImm(_, _) => table.mul,
            ENode::Madd { .. } => table.madd,
            ENode::Select { .. } | ENode::MaterializeBool(_) => table.select,
            ENode::VecZero => simd.zero,
            ENode::VecAddI16x8(..)
            | ENode::VecSubI16x8(..)
            | ENode::VecAddU32x4(..)
            | ENode::VecSubI32x4(..)
            | ENode::VecXorU64x2(..)
            | ENode::VecXorU32x4(..)
            | ENode::VecAndU32x4(..)
            | ENode::VecOrU32x4(..)
            | ENode::VecAndI16x8(..) => simd.int_alu,
            ENode::VecSraI16x8(..) | ENode::VecSraI32x4(..) => simd.shift,
            ENode::VecSatAddI16x8(..) | ENode::VecSatSubI16x8(..) => simd.saturating_alu,
            ENode::VecMulI16x8(..) => simd.mul_i16,
            ENode::VecMulI32x4(..) => simd.mul_i32,
            ENode::VecMulAddI16x8 { .. } | ENode::VecMulSubI16x8 { .. } => simd.mla_i16,
            ENode::VecMulAddI32x4 { .. } | ENode::VecMulSubI32x4 { .. } => simd.mla_i32,
            ENode::VecNarrowI16x8ToU8x8Sat(_) | ENode::VecSraNarrowI16x8ToU8x8Sat(..) => {
                simd.narrow
            }
            ENode::VecWidenU8x8ToI16x8(_) | ENode::VecWidenLowI16x8ToI32x4(_) => simd.widen,
            ENode::VecWidenHighI16x8ToI32x4(_) => simd.widen_high,
            ENode::VecPackI32x4PairToI16x8Sat(..) => match self.arch {
                // AArch64 emits `sqxtn.4h` + `sqxtn2.8h` (2 narrowing ops).
                Architecture::Aarch64 => OpCost::new(
                    simd.narrow.latency.saturating_mul(2),
                    simd.narrow
                        .cycles_per_issue_quarter_cycles
                        .saturating_mul(2),
                ),
                Architecture::X86_64
                | Architecture::Alpha
                | Architecture::Riscv64
                | Architecture::Wasm32
                | Architecture::Wasm64 => simd.narrow,
            },
            ENode::VecAddF32x4(..) | ENode::VecSubF32x4(..) => simd.f32_alu,
            ENode::VecMulF32x4(..) => simd.f32_mul,
            ENode::VecAddF64x2(..) | ENode::VecSubF64x2(..) => simd.f64_alu,
            ENode::VecMulF64x2(..) => simd.f64_mul,
            ENode::VecFmaF32x4 { .. } | ENode::VecFmaF64x2 { .. } => simd.fp_fma,
        }
    }

    /// Exhaustive `InstructionSchedulingClass` for a single `ENode`.
    #[inline]
    pub(crate) const fn node_scheduling_class(node: ENode) -> InstructionSchedulingClass {
        use InstructionSchedulingClass as Class;
        match node {
            ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..) => {
                Class::ZeroIdiom
            }
            ENode::PureOp(operation, _) => operation.schedule,
            ENode::Const(_) => Class::ScalarMove,
            ENode::Add(_, _)
            | ENode::Sub(_, _)
            | ENode::SubImm(_, _)
            | ENode::And(_, _)
            | ENode::Or(_, _)
            | ENode::Xor(_, _)
            | ENode::Not(_)
            | ENode::Zext(_, _)
            | ENode::Sext(_, _) => Class::ScalarAlu,
            ENode::AddImm(_, _) | ENode::AddShiftedLeft { .. } => Class::ScalarLea,
            ENode::ShiftedAlu { .. } => Class::ScalarShiftedAlu,
            ENode::ShlImm(_, _)
            | ENode::ShrUImm(_, _)
            | ENode::ShrSImm(_, _)
            | ENode::AndMask(_, _)
            | ENode::ExtractBits(..) => Class::ScalarShift,
            ENode::Mul(_, _) | ENode::MulImm(_, _) => Class::ScalarMul,
            ENode::Madd { .. } => Class::ScalarMadd,
            ENode::Select { .. } | ENode::MaterializeBool(_) => Class::ScalarSelect,
            ENode::VecZero => Class::VecZero,
            ENode::VecAddI16x8(..)
            | ENode::VecSubI16x8(..)
            | ENode::VecAddU32x4(..)
            | ENode::VecSubI32x4(..)
            | ENode::VecXorU64x2(..)
            | ENode::VecXorU32x4(..)
            | ENode::VecAndU32x4(..)
            | ENode::VecOrU32x4(..)
            | ENode::VecAndI16x8(..) => Class::VecIntAlu,
            ENode::VecSraI16x8(..) | ENode::VecSraI32x4(..) => Class::VecShift,
            ENode::VecSatAddI16x8(..) | ENode::VecSatSubI16x8(..) => Class::VecSatAlu,
            ENode::VecMulI16x8(..) => Class::VecMulI16,
            ENode::VecMulI32x4(..) => Class::VecMulI32,
            ENode::VecMulAddI16x8 { .. } | ENode::VecMulSubI16x8 { .. } => Class::VecMlaI16,
            ENode::VecMulAddI32x4 { .. } | ENode::VecMulSubI32x4 { .. } => Class::VecMlaI32,
            ENode::VecNarrowI16x8ToU8x8Sat(_)
            | ENode::VecSraNarrowI16x8ToU8x8Sat(..)
            | ENode::VecPackI32x4PairToI16x8Sat(..) => Class::VecNarrow,
            ENode::VecWidenU8x8ToI16x8(_) | ENode::VecWidenLowI16x8ToI32x4(_) => Class::VecWiden,
            ENode::VecWidenHighI16x8ToI32x4(_) => Class::VecWidenHigh,
            ENode::VecAddF32x4(..) | ENode::VecSubF32x4(..) => Class::VecF32Alu,
            ENode::VecMulF32x4(..) => Class::VecF32Mul,
            ENode::VecAddF64x2(..) | ENode::VecSubF64x2(..) => Class::VecF64Alu,
            ENode::VecMulF64x2(..) => Class::VecF64Mul,
            ENode::VecFmaF32x4 { .. } | ENode::VecFmaF64x2 { .. } => Class::VecFpFma,
        }
    }

    /// Unified `ScheduleEntry` (latency, throughput, uops, execution port mask) for `node`.
    #[inline]
    pub(crate) const fn node_schedule_entry(&self, node: ENode) -> ScheduleEntry {
        if matches!(
            node,
            ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..)
        ) {
            return ScheduleEntry::ZERO;
        }
        let class = Self::node_scheduling_class(node);
        let base = self.table.simd.entry(class);
        let cost = self.node_cost(node);
        let uops = if matches!(node, ENode::VecPackI32x4PairToI16x8Sat(..))
            && matches!(self.arch, Architecture::Aarch64)
        {
            base.uops.saturating_mul(2)
        } else {
            base.uops
        };
        ScheduleEntry::fused(
            cost.latency as u16,
            cost.cycles_per_issue_quarter_cycles,
            uops,
            base.execution_port_mask,
            base.secondary_port_mask,
        )
    }

    /// Cycle latency of executing a single `ENode` on the target ISA.
    #[inline]
    pub(crate) const fn node_latency(&self, node: ENode) -> u32 {
        self.node_cost(node).latency
    }

    #[inline]
    pub(super) const fn const_materialize_cost(&self, value: u64) -> u32 {
        match self.arch {
            Architecture::Aarch64 => {
                selected_instructions::instructions::aarch64_materialization(value, 0).word_count()
                    as u32
            }
            Architecture::X86_64 => {
                if value <= u32::MAX as u64
                    || ((value as i64) >= i32::MIN as i64 && (value as i64) <= i32::MAX as i64)
                {
                    1
                } else {
                    2
                }
            }
            Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64 => 1,
        }
    }
}

/// Lexicographic schedule order. Excess GPR spills always lead on scalar
/// regions; native SIMD roots and hot scalar regions then rank by
/// `MicroarchModel` bottleneck quarter-cycles before encoded byte size, while
/// cold/warm scalar regions keep `bottleneck_quarter_cycles == 0` so encoded
/// bytes lead.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct ForestScore {
    excess_gprs: u16,
    bottleneck_quarter_cycles: u32, // Native SIMD roots and hot scalar roots.
    bytes: u64, // Sum of encoded byte prices across scheduled classes (0 if unpriced).
    penalized_cycles: u64, // `cycles` plus the peak per-class register-spill penalty.
    cycles: u64, // Sum of per-node cycle latencies across the schedule.
    throughput_quarter_cycles: u64, // Sum of reciprocal throughputs in quarter-cycles.
    exact_losses: u64, // Count of scheduled classes that dropped exact-arithmetic provenance.
}

/// Optimal DP solution for a single canonical e-class.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ClassCost {
    pub(crate) cycle_cost: u32,
    subtree_bytes: u64,
    pub(crate) throughput_quarter_cycles: u32,
    /// Peak register need in the winning node's own register file class.
    pub(crate) regs_needed: u16,
    pub(crate) gpr_regs_needed: u16,
    pub(crate) vec_regs_needed: u16,
    pub(crate) total_cost: u32,
    pub(crate) best_node: ENodeId,
}

/// Completed DP table over all canonical e-classes of an [`AeGraph`].
#[derive(Debug)]
pub(crate) struct DpExtraction {
    /// Indexed by `EClassId.0`. Only classes with a legal cover have a cost.
    costs: Vec<Option<ClassCost>>,
    pressure_overrode_bytes: bool,
}

/// Reuse topological traversal, price and sharing tables across pure regions.
#[derive(Default)]
pub(crate) struct DpScratch {
    topo_state: ScratchArena<u8>,
    topo_stack: ScratchArena<(EClassId, usize)>,
    order: ScratchArena<EClassId>,
    prices: ScratchArena<u32>,
    reachable: ScratchArena<bool>,
    shared: ScratchArena<bool>,
    last_parent: ScratchArena<Option<EClassId>>,
}

// No choice (None), priced extraction (Some), or a recorded fallback.
pub(super) type ExtractionRoute = Result<Option<u8>, &'static str>;

/// Legality, pricing, and checked-arithmetic preference callbacks for DP extraction.
pub(crate) struct DpSolveCallbacks<CanEmit, Price, PreservesExact> {
    pub(crate) can_emit: CanEmit,
    pub(crate) price: Price,
    pub(crate) preserves_exact: PreservesExact,
}

impl DpExtraction {
    /// Runs bottom-up Sethi-Ullman register-pressure-aware DP over `eg`.
    #[cfg(test)]
    pub(crate) fn solve(eg: &AeGraph, model: &TargetCostModel) -> Self {
        Self::solve_ordered(
            eg,
            model,
            &eg.topological_order(),
            &[],
            &|_| true,
            &[],
            &|_, _| true,
            &[],
        )
    }

    #[cfg(test)]
    pub(crate) fn solve_roots(eg: &AeGraph, model: &TargetCostModel, roots: &[EClassId]) -> Self {
        Self::solve_legal_roots(eg, model, roots, |_| true, |_| None)
            .expect("test graph has a cover")
    }

    /// Rank only existing legal alternatives. Neither instrumentation nor
    /// host resources can select a different algorithm or budget.
    #[cfg(test)]
    pub(crate) fn solve_legal_roots(
        eg: &AeGraph,
        model: &TargetCostModel,
        roots: &[EClassId],
        can_emit: impl Fn(ENode) -> bool,
        price: impl Fn(ENode) -> Option<u32>,
    ) -> Option<Self> {
        let mut scratch = DpScratch::default();
        Self::solve_legal_roots_in(
            eg,
            model,
            roots,
            DpSolveCallbacks {
                can_emit,
                price,
                preserves_exact: |_, _| true,
            },
            &mut scratch,
        )
    }

    /// Rank only existing legal alternatives using reusable `scratch`,
    /// breaking equal-cost ties in favor of alternatives that preserve checked
    /// exact arithmetic (`callbacks.preserves_exact`).
    pub(crate) fn solve_legal_roots_in<CanEmit, Price, PreservesExact>(
        eg: &AeGraph,
        model: &TargetCostModel,
        roots: &[EClassId],
        callbacks: DpSolveCallbacks<CanEmit, Price, PreservesExact>,
        scratch: &mut DpScratch,
    ) -> Option<Self>
    where
        CanEmit: Fn(ENode) -> bool,
        Price: Fn(ENode) -> Option<u32>,
        PreservesExact: Fn(EClassId, ENode) -> bool,
    {
        let mut route = Err("no_legal_plan");
        let result = Self::solve_recorded_in(
            eg,
            model,
            roots,
            callbacks,
            model.search.exact.then_some(&mut route),
            scratch,
        );
        {
            if model.search.exact {
                super::graph_event(format_args!(
                    "exact {}",
                    match route {
                        Err(reason) => reason,
                        Ok(None) => "no_choice",
                        Ok(Some(_)) => "certified",
                    }
                ));
            }
            static AUDIT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            if model.search.exact
                && *AUDIT.get_or_init(|| {
                    std::env::var_os("OMEGA_DAG_EXTRACTION_AUDIT")
                        .is_some_and(|setting| setting == "1")
                })
            {
                match (result.is_some(), route) {
                    (false, _) => eprintln!("DAG rejected {:?} no_legal_plan", model.arch),
                    (true, Err(reason)) => eprintln!(
                        "DAG fallback {:?} {reason} classes={} roots={roots:?}",
                        model.arch,
                        eg.class_count()
                    ),
                    (true, Ok(None)) => eprintln!("DAG fixed {:?} no_choice", model.arch),
                    (true, Ok(Some(width))) => eprintln!("DAG certified {:?} {width}", model.arch),
                }
            }
        }
        result
    }

    // Tests also run the previous sharing heuristic alone (None) for
    // differential measurements and explicit placement-only selections.
    #[cfg(test)]
    pub(crate) fn solve_recorded(
        eg: &AeGraph,
        model: &TargetCostModel,
        roots: &[EClassId],
        can_emit: impl Fn(ENode) -> bool,
        price: impl Fn(ENode) -> Option<u32>,
        route: Option<&mut ExtractionRoute>,
    ) -> Option<Self> {
        let mut scratch = DpScratch::default();
        Self::solve_recorded_in(
            eg,
            model,
            roots,
            DpSolveCallbacks {
                can_emit,
                price,
                preserves_exact: |_, _| true,
            },
            route,
            &mut scratch,
        )
    }

    fn solve_recorded_in<CanEmit, Price, PreservesExact>(
        eg: &AeGraph,
        model: &TargetCostModel,
        roots: &[EClassId],
        callbacks: DpSolveCallbacks<CanEmit, Price, PreservesExact>,
        mut route: Option<&mut ExtractionRoute>,
        scratch: &mut DpScratch,
    ) -> Option<Self>
    where
        CanEmit: Fn(ENode) -> bool,
        Price: Fn(ENode) -> Option<u32>,
        PreservesExact: Fn(EClassId, ENode) -> bool,
    {
        let DpSolveCallbacks {
            can_emit,
            price,
            preserves_exact,
        } = callbacks;
        let order = scratch.order.reset();
        eg.topological_order_into(
            scratch.topo_state.reset(),
            scratch.topo_stack.reset(),
            order,
        );
        let competing = order.iter().any(|&class| eg.class_nodes(class).len() > 1);
        let prices = scratch.prices.reset();
        if competing {
            for &node_id in order.iter().flat_map(|&class| eg.class_nodes(class)) {
                let node = eg.node(node_id);
                if !can_emit(node) {
                    continue;
                }
                let Some(bytes) = price(node) else {
                    prices.clear();
                    break;
                };
                let index = node_id.0 as usize;
                if prices.len() <= index {
                    prices.resize(index + 1, 0);
                }
                prices[index] = bytes;
            }
        }
        let tree = Self::solve_ordered(
            eg,
            model,
            order,
            &[],
            &can_emit,
            prices,
            &preserves_exact,
            &[],
        );
        for &root in roots {
            tree.class_cost(eg, root)?;
        }
        if roots.is_empty() || !competing {
            if let Some(report) = route {
                *report = Ok(None);
            }
            return Some(tree);
        }

        if prices.is_empty()
            && let Some(report) = route.take()
        {
            *report = Err(if simd::vector_roots(eg, &tree, model, roots) {
                "simd_bottleneck"
            } else if simd::hot_scalar_roots(eg, &tree, model, roots) {
                "hot_scalar_bottleneck"
            } else {
                "unknown_price"
            });
        }
        let class_count = eg.class_count();
        let reachable = scratch.reachable.filled(class_count, false);
        let shared = scratch.shared.filled(class_count, false);
        let last_parent = scratch.last_parent.filled(class_count, None);
        for &root in roots {
            reachable[eg.find_const(root).0 as usize] = true;
        }
        // Only realizable alternatives can contribute consumers. This still
        // includes unfused operands absent from the tree winner.
        for &class in order.iter().rev() {
            if !reachable[class.0 as usize] {
                continue;
            }
            for &id in eg.class_nodes(class) {
                let node = eg.node(id);
                let (children, arity) = node.children();
                if !can_emit(node)
                    || children[..arity]
                        .iter()
                        .any(|&child| tree.class_cost(eg, child).is_none())
                {
                    continue;
                }
                for &child in &children[..arity] {
                    let child_index = eg.find_const(child).0 as usize;
                    if last_parent[child_index] != Some(class) {
                        shared[child_index] |= reachable[child_index];
                        reachable[child_index] = true;
                        last_parent[child_index] = Some(class);
                    }
                }
            }
        }
        if !shared.iter().enumerate().any(|(class_index, &share)| {
            share
                && tree.costs[class_index].is_some_and(|cost| {
                    cost.cycle_cost > 0 || (route.is_some() && cost.subtree_bytes != 0)
                })
        }) {
            if let Some(report) = route {
                *report = if simd::vector_roots(eg, &tree, model, roots) {
                    // Tree DP optimized the bottleneck, so it cannot certify
                    // a minimum byte count even for a single producer tree.
                    Err("simd_bottleneck")
                } else if simd::hot_scalar_roots(eg, &tree, model, roots) {
                    Err("hot_scalar_bottleneck")
                } else if tree.pressure_overrode_bytes {
                    Err("gpr_pressure")
                } else {
                    Ok(Some(1))
                };
            }
            return Some(tree);
        }
        let exact = route.as_ref().map(|_| {
            super::graph_event(format_args!(
                "exact attempt extended={}",
                model.search.extended
            ));
            bounded::extract(
                eg,
                roots,
                order,
                &tree,
                reachable,
                &can_emit,
                prices,
                model.search.extended,
            )
        });
        let proposal = Self::solve_ordered(
            eg,
            model,
            order,
            shared,
            &can_emit,
            prices,
            &preserves_exact,
            &[],
        );
        let tree_score = tree.forest_score(eg, model, roots, prices, &preserves_exact);
        let proposal_score = proposal.forest_score(eg, model, roots, prices, &preserves_exact);
        let (mut winner, mut score) = if proposal_score < tree_score {
            (proposal, proposal_score)
        } else {
            (tree, tree_score)
        };

        // A new consumer can reuse any selected value. The old consumer
        // can also remove its private producer by changing its encoding.
        // Price both opportunities, then compare complete schedules.
        if !prices.is_empty() {
            reachable.fill(false);
            shared.fill(false);
            last_parent.fill(None);
            for &root in roots {
                shared[eg.find_const(root).0 as usize] = true;
            }
            let schedule = winner.schedule_roots(eg, roots);
            for &parent in &schedule {
                reachable[parent.0 as usize] = true;
                let cost = winner.class_cost(eg, parent)?;
                let (children, count) = eg.node(cost.best_node).children();
                for &child in &children[..count] {
                    let index = eg.find_const(child).0 as usize;
                    shared[index] |= last_parent[index]
                        .replace(parent)
                        .is_some_and(|previous| previous != parent);
                }
            }
            let has_private_work = schedule.iter().any(|class| {
                let index = class.0 as usize;
                !shared[index] && winner.costs[index].is_some_and(|cost| cost.cycle_cost != 0)
            });
            for available in [&*reachable, &*shared]
                .into_iter()
                .take(1 + usize::from(has_private_work))
            {
                let reuse = Self::solve_ordered(
                    eg,
                    model,
                    order,
                    available,
                    &can_emit,
                    prices,
                    &preserves_exact,
                    &[],
                );
                let reuse_score = reuse.forest_score(eg, model, roots, prices, &preserves_exact);
                if reuse_score < score {
                    winner = reuse;
                    score = reuse_score;
                }
            }
            // Treat only required results as free. Two users can switch
            // together and discard their shared intermediate, even when
            // either user alone would prefer to keep it.
            if roots.len() > 1 {
                reachable.fill(false);
                for &root in roots {
                    reachable[eg.find_const(root).0 as usize] = true;
                }
                if schedule.iter().any(|class| {
                    let index = class.0 as usize;
                    shared[index]
                        && !reachable[index]
                        && winner.costs[index].is_some_and(|cost| cost.cycle_cost != 0)
                }) {
                    let outputs = Self::solve_ordered(
                        eg,
                        model,
                        order,
                        reachable,
                        &can_emit,
                        prices,
                        &preserves_exact,
                        &[],
                    );
                    let output_score =
                        outputs.forest_score(eg, model, roots, prices, &preserves_exact);
                    if output_score < score {
                        winner = outputs;
                        score = output_score;
                    }
                }
            }
        }
        // Bounded extraction certifies additive bytes only. Its witness
        // competes on the same terms as the other complete schedules.
        if let (Some(report), Some(exact)) = (route, exact) {
            match exact {
                Err(reason) => *report = Err(reason),
                Ok(plan) if plan.bytes > score.bytes => *report = Err("reconstruction"),
                Ok(plan) => {
                    *report = Ok(Some(plan.width));
                    if !plan
                        .selected
                        .iter()
                        .zip(&winner.costs)
                        .all(|(&node, &cost)| {
                            node.is_none()
                                || cost.is_some_and(|entry| Some(entry.best_node) == node)
                        })
                    {
                        let candidate = Self::solve_ordered(
                            eg,
                            model,
                            order,
                            &[],
                            &can_emit,
                            prices,
                            &preserves_exact,
                            &plan.selected,
                        );
                        let actual =
                            candidate.forest_score(eg, model, roots, prices, &preserves_exact);
                        if actual.bytes != plan.bytes {
                            *report = Err("reconstruction");
                        } else if actual < score {
                            super::graph_event(format_args!("exact improved"));
                            winner = candidate;
                        } else if plan.bytes < score.bytes {
                            *report = Err(if actual.excess_gprs > score.excess_gprs {
                                "gpr_pressure"
                            } else if simd::hot_scalar_roots(eg, &winner, model, roots) {
                                "hot_scalar_bottleneck"
                            } else {
                                "simd_bottleneck"
                            });
                        }
                    } else if plan.bytes != score.bytes {
                        *report = Err("reconstruction");
                    }
                }
            }
        }
        Some(winner)
    }

    // schedule_roots visits each canonical class once, irrespective of how
    // many roots use it. Preserve the register-budget penalty in this comparison.
    fn forest_score(
        &self,
        eg: &AeGraph,
        model: &TargetCostModel,
        roots: &[EClassId],
        prices: &[u32],
        preserves_exact: &impl Fn(EClassId, ENode) -> bool,
    ) -> ForestScore {
        let mut bytes = 0u64;
        let mut cycles = 0u64;
        let mut throughput = 0u64;
        let mut spill = 0u32;
        let mut peak_gprs = 0;
        let mut exact_losses = 0u64;
        let schedule = self.schedule_roots(eg, roots);
        for &class in &schedule {
            let cost = self.costs[class.0 as usize].expect("scheduled class has a selected node");
            if !prices.is_empty() {
                bytes += u64::from(prices[cost.best_node.0 as usize]);
            }
            let node = eg.node(cost.best_node);
            if !preserves_exact(class, node) {
                exact_losses += 1;
            }
            let node_cost = model.node_cost(node);
            cycles += u64::from(node_cost.latency);
            throughput += u64::from(node_cost.cycles_per_issue_quarter_cycles);
            peak_gprs = peak_gprs.max(cost.gpr_regs_needed);
            spill = spill.max(cost.total_cost - cost.cycle_cost);
        }
        let is_vector_forest = simd::vector_roots(eg, self, model, roots);
        let bottleneck_quarter_cycles = simd::graph_score(eg, self, model, &schedule, roots);
        ForestScore {
            excess_gprs: if is_vector_forest {
                0
            } else {
                model.scalar_pressure(peak_gprs)
            },
            bottleneck_quarter_cycles,
            bytes,
            penalized_cycles: cycles + u64::from(spill),
            cycles,
            throughput_quarter_cycles: throughput,
            exact_losses,
        }
    }

    fn solve_ordered(
        eg: &AeGraph,
        model: &TargetCostModel,
        order: &[EClassId],
        shared: &[bool],
        can_emit: &impl Fn(ENode) -> bool,
        prices: &[u32],
        preserves_exact: &impl Fn(EClassId, ENode) -> bool,
        selected: &[Option<ENodeId>],
    ) -> Self {
        let mut pressure_overrode_bytes = false;
        let mut costs: Vec<Option<ClassCost>> = vec![None; eg.class_count()];
        for &class in order {
            let mut minimum_bytes = u64::MAX;
            type Rank = (u16, u32, u64, u8, u32, u32, u32, u16, u8, u8);
            let mut best: Option<(Rank, ClassCost)> = None;
            let alternatives = match selected.get(class.0 as usize) {
                Some(Some(wanted)) => std::slice::from_ref(wanted),
                _ => eg.class_nodes(class),
            };
            for &node_id in alternatives {
                let node = eg.node(node_id);
                if !can_emit(node) {
                    continue;
                }
                let (raw_children, arity) = node.children();

                // Deduplicate canonical child classes for cycle sum and Ershov number.
                let mut uniq_children = [EClassId(0); 3];
                let mut uniq_len = 0usize;
                let mut all_ready = true;
                for &child in &raw_children[..arity] {
                    let canonical_child = eg.find_const(child);
                    if costs[canonical_child.0 as usize].is_none() {
                        all_ready = false;
                        break;
                    }
                    if !uniq_children[..uniq_len].contains(&canonical_child) {
                        uniq_children[uniq_len] = canonical_child;
                        uniq_len += 1;
                    }
                }
                if !all_ready {
                    continue;
                }

                let mut subtree_bytes = if prices.is_empty() {
                    0
                } else {
                    u64::from(prices[node_id.0 as usize])
                };
                let op_cost = model.node_cost(node);
                let vector = model.prices_simd()
                    && matches!(
                        node.reg_class(),
                        RegFileClass::Vec128
                            | RegFileClass::Vec256
                            | RegFileClass::Vec512
                            | RegFileClass::Float32
                            | RegFileClass::Float64
                    );
                let hot_scalar = !vector
                    && model.prices_hot_scalar()
                    && matches!(node.reg_class(), RegFileClass::Gpr);
                let use_critical_path = vector || hot_scalar;
                let mut cycle_cost = op_cost.latency;
                let mut literal_reads = 0u8;
                let mut throughput_quarter_cycles =
                    u32::from(op_cost.cycles_per_issue_quarter_cycles);
                let mut child_gpr_regs = [0u16; 3];
                let mut child_vec_regs = [0u16; 3];
                let mut max_child_gpr = 0u16;
                let mut max_child_vec = 0u16;
                for child_index in 0..uniq_len {
                    let child_cost =
                        costs[uniq_children[child_index].0 as usize].expect("checked ready");
                    if !prices.is_empty()
                        && matches!(eg.node(child_cost.best_node), ENode::External(_))
                        && eg.const_val(uniq_children[child_index]).is_some()
                    {
                        literal_reads += 1;
                    }
                    if !shared
                        .get(uniq_children[child_index].0 as usize)
                        .copied()
                        .unwrap_or(false)
                    {
                        cycle_cost = if use_critical_path {
                            // Sibling producer chains can execute concurrently.
                            cycle_cost.max(op_cost.latency.saturating_add(child_cost.cycle_cost))
                        } else {
                            cycle_cost.saturating_add(child_cost.cycle_cost)
                        };
                        subtree_bytes = subtree_bytes.saturating_add(child_cost.subtree_bytes);
                    }
                    // A shared value may be ready, but producing it still takes
                    // execution resources. Keep that tie-breaker so a folded
                    // shift can win even when another producer benefits from reuse.
                    throughput_quarter_cycles = throughput_quarter_cycles
                        .saturating_add(child_cost.throughput_quarter_cycles);
                    child_gpr_regs[child_index] = child_cost.gpr_regs_needed;
                    child_vec_regs[child_index] = child_cost.vec_regs_needed;
                    max_child_gpr = max_child_gpr.max(child_cost.gpr_regs_needed);
                    max_child_vec = max_child_vec.max(child_cost.vec_regs_needed);
                }

                let (gpr_regs_needed, vec_regs_needed, regs_needed) = match node.reg_class() {
                    RegFileClass::Gpr => {
                        let gpr = sethi_ullman_regs(&mut child_gpr_regs[..uniq_len]);
                        (gpr, max_child_vec, gpr)
                    }
                    RegFileClass::Vec128
                    | RegFileClass::Vec256
                    | RegFileClass::Vec512
                    | RegFileClass::Float32
                    | RegFileClass::Float64 => {
                        let vec = sethi_ullman_regs(&mut child_vec_regs[..uniq_len]);
                        (max_child_gpr, vec, vec)
                    }
                };
                let budget = model.register_budget();
                let spill_penalty = budget.spill_cycles(gpr_regs_needed, vec_regs_needed);
                let bottleneck_quarter_cycles = if vector {
                    budget.bottleneck_quarter_cycles(
                        cycle_cost.saturating_mul(4),
                        throughput_quarter_cycles,
                        gpr_regs_needed,
                        vec_regs_needed,
                    )
                } else if hot_scalar {
                    budget.bottleneck_quarter_cycles(
                        cycle_cost.saturating_mul(4),
                        throughput_quarter_cycles,
                        gpr_regs_needed,
                        0,
                    )
                } else {
                    0
                };
                let total_cost = cycle_cost.saturating_add(spill_penalty);
                let exact_penalty = u8::from(!preserves_exact(class, node));
                let tie_rank = node_tie_rank(node);

                let candidate = ClassCost {
                    subtree_bytes,
                    cycle_cost,
                    throughput_quarter_cycles,
                    regs_needed,
                    gpr_regs_needed,
                    vec_regs_needed,
                    total_cost,
                    best_node: node_id,
                };
                // An equally short immediate need not keep a constant's
                // external home live across an overlapping output copy.
                minimum_bytes = minimum_bytes.min(subtree_bytes);
                let key = (
                    if vector {
                        0
                    } else {
                        model.scalar_pressure(gpr_regs_needed)
                    },
                    bottleneck_quarter_cycles,
                    subtree_bytes,
                    literal_reads,
                    total_cost,
                    cycle_cost,
                    throughput_quarter_cycles,
                    regs_needed,
                    exact_penalty,
                    tie_rank,
                );
                if best.is_none_or(|(prior, _)| key < prior) {
                    best = Some((key, candidate));
                    if subtree_bytes == 0
                        && literal_reads == 0
                        && total_cost == 0
                        && cycle_cost == 0
                        && throughput_quarter_cycles == 0
                        && regs_needed == 1
                        && exact_penalty == 0
                        && tie_rank == 0
                    {
                        break;
                    }
                }
            }
            if let Some((_, chosen)) = best {
                pressure_overrode_bytes |= model.arch == Architecture::X86_64
                    && chosen.vec_regs_needed == 0
                    && chosen.subtree_bytes > minimum_bytes;
                costs[class.0 as usize] = Some(chosen);
            }
        }

        Self {
            costs,
            pressure_overrode_bytes,
        }
    }

    #[inline]
    pub(crate) fn class_cost(&self, eg: &AeGraph, class: EClassId) -> Option<ClassCost> {
        let root = eg.find_const(class);
        self.costs.get(root.0 as usize).copied().flatten()
    }

    /// Reconstructs a bottom-up evaluation schedule for `roots`,
    /// ordering children of each node by descending `regs_needed` (classic
    /// Sethi-Ullman ordering) and sharing DAG nodes across roots.
    pub(crate) fn schedule_roots(&self, eg: &AeGraph, roots: &[EClassId]) -> Vec<EClassId> {
        let mut schedule = Vec::new();
        let mut emitted = Vec::new();
        self.schedule_roots_into(eg, roots, &mut schedule, &mut emitted);
        schedule
    }

    pub(crate) fn schedule_roots_into<'a>(
        &self,
        eg: &AeGraph,
        roots: &[EClassId],
        schedule: &'a mut Vec<EClassId>,
        emitted: &mut Vec<bool>,
    ) -> &'a [EClassId] {
        schedule.clear();
        if roots.is_empty() {
            return schedule.as_slice();
        }
        let class_count = eg.class_count();
        if class_count <= 64 {
            let mut emitted_mask = 0u64;
            for &root in roots {
                let canon = eg.find_const(root);
                self.emit_recursive_small(eg, canon, &mut emitted_mask, schedule);
            }
            return schedule.as_slice();
        }
        emitted.clear();
        emitted.resize(class_count, false);
        for &root in roots {
            let canon = eg.find_const(root);
            self.emit_recursive(eg, canon, emitted, schedule);
        }
        schedule.as_slice()
    }

    fn ordered_children(&self, eg: &AeGraph, node: ENode) -> ([(EClassId, u16); 3], usize) {
        let (raw_children, arity) = node.children();
        // Sort children by descending `regs_needed` in the parent's register
        // file class (Sethi-Ullman order) so the heavier subexpression executes
        // first with minimal live siblings.
        let parent_class = node.reg_class();
        let mut ordered = [(EClassId(0), 0u16); 3];
        let mut count = 0usize;
        for &child in &raw_children[..arity] {
            let canonical_child = eg.find_const(child);
            if !ordered[..count]
                .iter()
                .any(|&(id, _)| id == canonical_child)
            {
                let needed =
                    self.costs[canonical_child.0 as usize].map_or(1, |cost| match parent_class {
                        RegFileClass::Gpr => cost.gpr_regs_needed,
                        RegFileClass::Vec128
                        | RegFileClass::Vec256
                        | RegFileClass::Vec512
                        | RegFileClass::Float32
                        | RegFileClass::Float64 => cost.vec_regs_needed,
                    });
                ordered[count] = (canonical_child, needed);
                count += 1;
            }
        }
        // Insertion sort for <= 3 elements (descending by `regs_needed`).
        for outer in 1..count {
            let mut inner = outer;
            while inner > 0 && ordered[inner].1 > ordered[inner - 1].1 {
                ordered.swap(inner, inner - 1);
                inner -= 1;
            }
        }
        (ordered, count)
    }

    fn emit_recursive_small(
        &self,
        eg: &AeGraph,
        class: EClassId,
        emitted_mask: &mut u64,
        schedule: &mut Vec<EClassId>,
    ) {
        let root = eg.find_const(class);
        let bit = 1u64 << root.0;
        if (*emitted_mask & bit) != 0 {
            return;
        }
        let Some(cost) = self.costs[root.0 as usize] else {
            return;
        };
        let (ordered, count) = self.ordered_children(eg, eg.node(cost.best_node));
        for &(child, _) in &ordered[..count] {
            self.emit_recursive_small(eg, child, emitted_mask, schedule);
        }
        *emitted_mask |= bit;
        schedule.push(root);
    }

    fn emit_recursive(
        &self,
        eg: &AeGraph,
        class: EClassId,
        emitted: &mut [bool],
        schedule: &mut Vec<EClassId>,
    ) {
        let root = eg.find_const(class);
        if emitted[root.0 as usize] {
            return;
        }
        let Some(cost) = self.costs[root.0 as usize] else {
            return;
        };
        let (ordered, count) = self.ordered_children(eg, eg.node(cost.best_node));
        for &(child, _) in &ordered[..count] {
            self.emit_recursive(eg, child, emitted, schedule);
        }
        emitted[root.0 as usize] = true;
        schedule.push(root);
    }
}

/// Computes the exact generalized Sethi-Ullman (Ershov) register count for a
/// node whose distinct children require `child_regs` registers.
#[inline]
pub(crate) fn sethi_ullman_regs(child_regs: &mut [u16]) -> u16 {
    match child_regs.len() {
        0 => 1,
        1 => child_regs[0].max(1),
        2 => {
            let (first, second) = (child_regs[0].max(1), child_regs[1].max(1));
            if first == second {
                first.saturating_add(1)
            } else {
                first.max(second)
            }
        }
        3 => {
            let (first, second, third) = (
                child_regs[0].max(1),
                child_regs[1].max(1),
                child_regs[2].max(1),
            );
            let (pair_high, pair_low) = if first >= second {
                (first, second)
            } else {
                (second, first)
            };
            let (top, middle_candidate) = if pair_high >= third {
                (pair_high, third)
            } else {
                (third, pair_high)
            };
            let (middle, lowest) = if pair_low >= middle_candidate {
                (pair_low, middle_candidate)
            } else {
                (middle_candidate, pair_low)
            };
            top.max(middle.saturating_add(1))
                .max(lowest.saturating_add(2))
        }
        _ => {
            // Sort descending and compute `max_i (r_i + i)`.
            for outer in 1..child_regs.len() {
                let mut inner = outer;
                while inner > 0 && child_regs[inner] > child_regs[inner - 1] {
                    child_regs.swap(inner, inner - 1);
                    inner -= 1;
                }
            }
            let mut peak = 1u16;
            for (index, &needed) in child_regs.iter().enumerate() {
                peak = peak.max(needed.max(1).saturating_add(index as u16));
            }
            peak
        }
    }
}

/// Deterministic tie-breaker when two e-nodes have identical `(total_cost, cycle_cost, throughput_quarter_cycles, regs_needed)`.
/// Prefers already-live `External` values, then `Const`/`VecZero`, then fused ISA ops.
#[inline]
const fn node_tie_rank(node: ENode) -> u8 {
    match node {
        ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..) => 0,
        ENode::PureOp(super::pure::PureOp::ZERO256 | super::pure::PureOp::ZERO512, _) => 1,
        ENode::PureOp(operation, _)
            if matches!(operation.schedule, InstructionSchedulingClass::VecFpFma) =>
        {
            2
        }
        ENode::PureOp(..) => 4,
        ENode::Const(_) | ENode::VecZero => 1,
        ENode::AddShiftedLeft { .. }
        | ENode::ShiftedAlu { .. }
        | ENode::Madd { .. }
        | ENode::MaterializeBool(_)
        | ENode::VecMulAddI16x8 { .. }
        | ENode::VecMulSubI16x8 { .. }
        | ENode::VecMulAddI32x4 { .. }
        | ENode::VecMulSubI32x4 { .. }
        | ENode::VecFmaF32x4 { .. }
        | ENode::VecFmaF64x2 { .. }
        | ENode::VecSraNarrowI16x8ToU8x8Sat(..) => 2,
        ENode::MulImm(_, _)
        | ENode::AddImm(_, _)
        | ENode::SubImm(_, _)
        | ENode::ShlImm(_, _)
        | ENode::ShrUImm(_, _)
        | ENode::ShrSImm(_, _)
        | ENode::AndMask(_, _)
        | ENode::ExtractBits(..)
        | ENode::Select { .. }
        | ENode::VecSraI16x8(..)
        | ENode::VecNarrowI16x8ToU8x8Sat(_)
        | ENode::VecWidenU8x8ToI16x8(_)
        | ENode::VecWidenLowI16x8ToI32x4(_)
        | ENode::VecWidenHighI16x8ToI32x4(_)
        | ENode::VecPackI32x4PairToI16x8Sat(..)
        | ENode::VecSraI32x4(..) => 3,
        ENode::Add(..)
        | ENode::Sub(..)
        | ENode::Mul(..)
        | ENode::And(..)
        | ENode::Or(..)
        | ENode::Xor(..)
        | ENode::Not(_)
        | ENode::Zext(..)
        | ENode::Sext(..)
        | ENode::VecAddI16x8(..)
        | ENode::VecSubI16x8(..)
        | ENode::VecMulI16x8(..)
        | ENode::VecSatAddI16x8(..)
        | ENode::VecSatSubI16x8(..)
        | ENode::VecAddU32x4(..)
        | ENode::VecSubI32x4(..)
        | ENode::VecMulI32x4(..)
        | ENode::VecAddF32x4(..)
        | ENode::VecSubF32x4(..)
        | ENode::VecMulF32x4(..)
        | ENode::VecAddF64x2(..)
        | ENode::VecSubF64x2(..)
        | ENode::VecMulF64x2(..)
        | ENode::VecXorU64x2(..)
        | ENode::VecXorU32x4(..)
        | ENode::VecAndU32x4(..)
        | ENode::VecOrU32x4(..)
        | ENode::VecAndI16x8(..) => 4,
    }
}

/// Measures the exact peak live register count of a scheduled list of e-classes
/// (counting each non-`External` result from its definition until its last use,
/// plus any live `External` leaves still needed). Useful for testing and
/// verifying Sethi-Ullman scheduling wins.
#[cfg(test)]
pub(crate) fn measure_peak_live_regs(
    eg: &AeGraph,
    dp: &DpExtraction,
    schedule: &[EClassId],
    roots: &[EClassId],
) -> usize {
    let class_count = eg.class_count();
    let mut remaining_uses = vec![0usize; class_count];
    for &class in schedule {
        if let Some(cost) = dp.class_cost(eg, class) {
            let (children, arity) = eg.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &child in &children[..arity] {
                let canonical_child = eg.find_const(child);
                if !seen[..seen_len].contains(&canonical_child) {
                    seen[seen_len] = canonical_child;
                    seen_len += 1;
                    remaining_uses[canonical_child.0 as usize] += 1;
                }
            }
        }
    }
    for &root in roots {
        let canonical_root = eg.find_const(root);
        remaining_uses[canonical_root.0 as usize] += 1;
    }

    let mut live = vec![false; class_count];
    let mut current_live = 0usize;
    let mut peak = 0usize;

    for &class in schedule {
        let root = eg.find_const(class);
        let Some(cost) = dp.class_cost(eg, root) else {
            continue;
        };
        let node = eg.node(cost.best_node);
        // Decrement uses of operands first: any operand dying at this
        // instruction frees its register for `root` to reuse (standard
        // Sethi-Ullman / 3-address register reuse).
        let (children, arity) = node.children();
        let mut seen = [EClassId(0); 3];
        let mut seen_len = 0usize;
        for &child in &children[..arity] {
            let canonical_child = eg.find_const(child);
            if !seen[..seen_len].contains(&canonical_child) {
                seen[seen_len] = canonical_child;
                seen_len += 1;
                if remaining_uses[canonical_child.0 as usize] > 0 {
                    remaining_uses[canonical_child.0 as usize] -= 1;
                    if remaining_uses[canonical_child.0 as usize] == 0
                        && live[canonical_child.0 as usize]
                    {
                        live[canonical_child.0 as usize] = false;
                        current_live -= 1;
                    }
                }
            }
        }
        // Result becomes live when produced (if it has uses).
        if !live[root.0 as usize] && remaining_uses[root.0 as usize] > 0 {
            live[root.0 as usize] = true;
            current_live += 1;
            peak = peak.max(current_live);
        }
    }
    peak
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aegraph::EmitRows;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::VirtualRegisterId;
    use target::NativeTarget;

    #[test]
    fn placed_scalar_pressure_counts_live_outputs_and_reuses_scratch() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let model = TargetCostModel::for_target(target);
        assert_eq!(model.target_reg_budget, 12);
        let outputs: Vec<_> = (2..14).map(|index| (VirtualRegisterId(index), 0)).collect();
        let mut tails = [0; 14];
        // Eleven other live outputs leave room for one input at this definition.
        for (node, excess) in [
            (ENode::And(EClassId(0), EClassId(1)), 1),
            (ENode::AndMask(EClassId(0), 8), 0),
        ] {
            let instruction = rows
                .build_instruction(
                    node,
                    VirtualRegisterId(2),
                    selected_instructions::SelectedInstructionId(0),
                    selected_instructions::SelectedInstructionProvenance::default(),
                    |child| Some(VirtualRegisterId(child.0)),
                )
                .unwrap();
            assert_eq!(
                placed_gpr_pressure(&model, &[instruction], &outputs, &mut tails),
                Some(excess)
            );
            assert_eq!(tails, [0; 14]);
        }
    }

    #[test]
    fn scalar_spills_precede_bytes_only_on_x86() {
        let mut graph = AeGraph::with_capacity(4);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let mask = graph.add(ENode::Const(255));
        let compact = ENode::And(input, mask);
        let immediate = ENode::AndMask(input, 8);
        let root = graph.add(compact);
        assert!(graph.add_equivalent(root, immediate));
        let choose = |arch, budget| {
            let mut model = TargetCostModel::for_architecture(arch);
            model.target_reg_budget = budget;
            let mut route = Ok(None);
            let plan = DpExtraction::solve_recorded(
                &graph,
                &model,
                &[root],
                |_| true,
                |node| {
                    Some(if node == immediate {
                        4
                    } else if node == compact {
                        3
                    } else {
                        0
                    })
                },
                Some(&mut route),
            )
            .unwrap();
            let cost = plan.class_cost(&graph, root).unwrap();
            (graph.node(cost.best_node), cost.gpr_regs_needed, route)
        };
        assert_eq!(
            choose(Architecture::X86_64, 1),
            (immediate, 1, Err("gpr_pressure"))
        );
        assert_eq!(choose(Architecture::X86_64, 2), (compact, 2, Ok(Some(1))));
        assert_eq!(choose(Architecture::Aarch64, 1), (compact, 2, Ok(Some(1))));
    }

    #[test]
    fn illegal_cheaper_mask_keeps_the_register_form_available() {
        let environment =
            baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            Architecture::X86_64,
        )
        .unwrap();
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let mut graph = AeGraph::with_capacity(6);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let mask = graph.add(ENode::Const((1u64 << 33) - 1));
        let register_form = ENode::And(input, mask);
        let root = graph.add(register_form);
        assert!(graph.add_equivalent(root, ENode::AndMask(input, 33)));
        let unsupported = graph.add(ENode::AndMask(input, 34));
        let dependent = graph.add(ENode::Not(unsupported));
        let solve = |roots: &[EClassId]| {
            DpExtraction::solve_legal_roots(
                &graph,
                &model,
                roots,
                |node| rows.can_emit_node(node, &[]),
                |node| super::super::byte_cost::node_bytes(&graph, &rows, node),
            )
        };
        let plan = solve(&[root]).unwrap();
        assert_eq!(
            graph.node(plan.class_cost(&graph, root).unwrap().best_node),
            register_form
        );
        assert!(solve(&[root, dependent]).is_none());
    }

    // Equal values written either directly or as a shared producer minus
    // the difference. These artificial prices make two direct tiles (14)
    // lose to two subtractions and one producer (10), even though either
    // direct tile beats a private producer and subtraction (9).
    #[test]
    fn sizes_tables_from_surviving_choices_and_keeps_fallback_separate() {
        let model = TargetCostModel::for_architecture(Architecture::Aarch64);
        for (inputs, padding, expected) in [
            (15, 111, Ok(Some(2))), // 128 classes, 15 tables of 16 by 16 rows
            (16, 0, Err("row_limit")),
            (15, 112, Err("class_limit")),
        ] {
            let mut graph = AeGraph::with_capacity(140);
            for value in 0..padding {
                graph.add(ENode::Const(value));
            }
            let producers = (0..inputs)
                .map(|offset| graph.add(ENode::Const(1000 + offset)))
                .collect::<Vec<_>>();
            let roots = [200, 300].map(|value| {
                let root = graph.add(ENode::Const(value));
                for (offset, &source) in producers.iter().enumerate() {
                    let difference = 1000 + offset as u32 - value as u32;
                    assert!(graph.add_equivalent(root, ENode::SubImm(source, difference)));
                }
                root
            });
            let price = |node| {
                Some(if matches!(node, ENode::Const(200 | 300)) {
                    7
                } else if matches!(node, ENode::Const(_)) {
                    8
                } else {
                    1
                })
            };
            let mut route = Err("unreported");
            let solve = |report| {
                DpExtraction::solve_recorded(&graph, &model, &roots, |_| true, price, report)
                    .unwrap()
            };
            let baseline = solve(None);
            let candidate = solve(Some(&mut route));
            assert_eq!(route, expected);
            let production =
                DpExtraction::solve_legal_roots(&graph, &model, &roots, |_| true, price).unwrap();
            assert_eq!(candidate.costs, production.costs);
            let mut heuristic = model;
            heuristic.search.exact = false;
            let ordinary =
                DpExtraction::solve_legal_roots(&graph, &heuristic, &roots, |_| true, price)
                    .unwrap();
            assert_eq!(ordinary.costs, baseline.costs);
            let mut extended = model;
            extended.search.extended = true;
            let mut extended_route = Err("unreported");
            let larger = DpExtraction::solve_recorded(
                &graph,
                &extended,
                &roots,
                |_| true,
                price,
                Some(&mut extended_route),
            )
            .unwrap();
            if expected == Err("row_limit") {
                assert_eq!(extended_route, Ok(Some(2)));
                // The fallback may already attain the minimum. Only the
                // extended search certifies this particular graph.
            } else {
                assert_eq!(extended_route, expected);
            }
            if expected.is_err() {
                assert_eq!(candidate.costs, baseline.costs);
            }
            for (result, extraction) in [(expected, &production), (extended_route, &larger)] {
                if result.is_err() {
                    continue;
                }
                let schedule = extraction.schedule_roots(&graph, &roots);
                let cost: u32 = schedule
                    .iter()
                    .map(|&class| {
                        let tile = extraction.class_cost(&graph, class).unwrap().best_node;
                        price(graph.node(tile)).unwrap()
                    })
                    .sum();
                assert_eq!(cost, 10);
            }
        }
    }

    #[test]
    fn bounded_work_rejects_large_domains_before_dominance_can_hide_them() {
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let mut graph = AeGraph::with_capacity(128);
        let zero = graph.add(ENode::Const(0));
        for bits in 1..=100 {
            let source = graph.add(ENode::Const(bits));
            assert!(graph.add_equivalent(zero, ENode::Sub(source, source)));
            assert!(graph.add_equivalent(zero, ENode::Xor(source, source)));
            assert!(graph.add_equivalent(zero, ENode::MulImm(source, 0)));
        }
        let roots = [zero, graph.add(ENode::Const(1))];
        let solve = |report| {
            DpExtraction::solve_recorded(&graph, &model, &roots, |_| true, |_| Some(4), report)
                .unwrap()
        };
        let mut route = Err("unreported");
        let baseline = solve(None);
        let fallback = solve(Some(&mut route));
        assert_eq!(route, Err("work_limit"));
        assert_eq!(fallback.costs, baseline.costs);
    }

    #[test]
    fn no_choice_never_claims_a_priced_certificate() {
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let mut graph = AeGraph::with_capacity(1);
        let root = graph.add(ENode::Const(7));
        let mut route = Err("unreported");
        DpExtraction::solve_recorded(
            &graph,
            &model,
            &[root],
            |_| true,
            |_| panic!("unexpected price"),
            Some(&mut route),
        )
        .unwrap();
        assert_eq!(route, Ok(None));
    }

    #[test]
    fn riscv64_cost_model_uses_generic_table_without_simd_pricing() {
        let model = TargetCostModel::for_architecture(Architecture::Riscv64);
        assert_eq!(model.arch, Architecture::Riscv64);
        assert!(!model.prices_simd());
        assert_eq!(model.const_materialize_cost(0), 1);
        assert_eq!(model.const_materialize_cost(u64::MAX), 1);
        assert_eq!(model.table.madd.latency, 3);
    }
}
