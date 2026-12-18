/*
  Bottom-up Sethi-Ullman register-pressure-aware DP extractor over `AeGraph`.

  AArch64 and x86-64 vector alternatives compete on the greater of critical path and
  issue demand, plus a spill estimate. Other alternatives keep size first.
  Shared subgraphs can change the result, so compare complete schedules too.

  - Sethi-Ullman (Ershov) register-need recurrence:
      - Leaf (`External` / `Const`): `regs = 1`
      - Unary `op(a)`:               `regs = r_a`
      - Binary `op(a, b)`:
          - `a == b`:                `regs = r_a` (shared subexpression)
          - `r_a != r_b`:            `regs = max(r_a, r_b)`
          - `r_a == r_b`:            `regs = r_a + 1`
      - k-ary (e.g. `Madd(a, b, c)`): sort distinct child register needs
        descending `r_0 >= r_1 >= ... >= r_{k-1}`, then
        `regs = max_i (r_i + i)`.

  - Register-pressure-aware objective (tracked independently for GPR and Vec128
    register files):
      `total_cost = execution_cost
                  + max(0, gpr_regs_needed - target_reg_budget) * spill_penalty_per_reg
                  + max(0, vec_regs_needed - target_vec_reg_budget) * vec_spill_penalty_per_reg`

  - Calibrated per-ISA latency + reciprocal-throughput tables:
      - `AArch64` (Apple M4 / Arm Neoverse V2): 24 GPR / 24 Vec128 budget,
        1-cycle ALU / shifted-ALU / `csel`, 3-cycle `mul`/`madd`/`msub`,
        2-cycle vector integer ALU, 3-cycle vector `mla`/`mls` and `fmla`.
      - `X86_64` (AMD Zen 4 / Intel Skylake): 12 GPR / 14 Vec128 budget,
        1-cycle ALU / 3-op `lea`, 3-cycle `imul`, 2-cycle `cmov`,
        2–3-cycle vector ALU, 4-cycle `vfmadd`.

  - Schedule reconstruction:
      Children of each selected e-node are scheduled in descending order of
      `regs_needed` in the parent's register file class (classic Sethi-Ullman
      ordering) to minimize peak live register pressure before physical
      register allocation.
*/

pub(crate) use selected_instruction_analyses::simd_cost::OpCost;
use selected_instruction_analyses::simd_cost::RegisterBudget;
use target::Architecture;

mod bounded;
mod simd;
pub(super) use simd::placed_score;

use super::egraph::{AeGraph, EClassId, ENode, ENodeId, RegFileClass};

/// Calibrated per-ISA instruction latency, reciprocal-throughput, and register
/// file budget table for bottom-up Sethi-Ullman DP extraction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct IsaCostTable {
    /// Available general-purpose register budget before spills occur.
    pub(crate) gpr_reg_budget: u16,
    /// Available 128-bit vector register budget before spills occur.
    pub(crate) vec_reg_budget: u16,
    /// Penalty in cycles per GPR exceeding `gpr_reg_budget`.
    pub(crate) gpr_spill_penalty_per_reg: u32,
    /// Penalty in cycles per vector register exceeding `vec_reg_budget`.
    pub(crate) vec_spill_penalty_per_reg: u32,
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
    /// 128-bit all-zero vector materialization (`movi v, #0` / `pxor xmm, xmm`).
    pub(crate) vec_zero: OpCost,
    /// 128-bit integer vector ALU (`add`/`sub`/`xor`/`and`/`or`/`sshr`).
    pub(crate) vec_int_alu: OpCost,
    /// 128-bit integer vector multiply (`mul.8h`, `mul.4s`, `pmullw`, `pmulld`).
    pub(crate) vec_int_mul: OpCost,
    /// 128-bit integer vector multiply-accumulate / subtract (`mla.8h`, `mls.8h`, `mla.4s`).
    pub(crate) vec_int_fma: OpCost,
    /// 128-bit floating-point vector ALU (`fadd`, `fsub`, `addps`, `subps`).
    pub(crate) vec_fp_alu: OpCost,
    /// 128-bit floating-point vector multiply (`fmul`, `mulps`, `mulpd`).
    pub(crate) vec_fp_mul: OpCost,
    /// 128-bit floating-point vector FMA (`fmla`, `vfmadd231ps`/`pd`).
    pub(crate) vec_fp_fma: OpCost,
    /// 128-bit vector narrowing / fused shift-narrow (`sqxtun`, `sqshrun`).
    pub(crate) vec_narrow: OpCost,
}

impl IsaCostTable {
    /// Calibrated for **Apple M4 / Arm Neoverse V2/N2** (AArch64) using the
    /// host calibrator (`src/aegraph/bytes/cost_calibrator.rs`) and the
    /// integer NEON chains in `wiki/benchmarks/simd_unroll_m4.md`.
    /// - Measured on Apple M4 (~3.94 GHz P-core, 1-cyc `add` = 0.254 ns):
    ///   - `alu`: 1.00 cyc lat / 0.25 cyc rcp-tput (`1/1 q4`)
    ///   - `shift_bitwise`: 1.00 cyc lat / 0.25 cyc rcp-tput (`1/1 q4`)
    ///   - `mul`: 3.00 cyc lat / 0.40 cyc rcp-tput (`3/2 q4`, 2 int mul pipes)
    ///   - `madd`/`msub`: 3 cyc fused lat (beats `mul`+`add` = 4) / 0.54 cyc rcp-tput (`3/2 q4`)
    ///   - `select` (`csel`): 1.00 cyc lat / 0.53 cyc rcp-tput (`1/2 q4`)
    ///   - Integer `add.4s` and `add.8h` use 2 cycles of latency and 1 quarter cycle of issue.
    ///   - Integer `mul` and `mla` use 3 cycles of latency and 1 quarter cycle of issue.
    ///     We use the same estimate for `mls`.
    ///   - `simd_fp_alu` (`fadd.4s`): 2.26 cyc lat / 0.38 cyc rcp-tput (`2/2 q4`)
    ///   - `simd_fp_fma` (`fmla.4s`): 3.28 cyc lat / 0.48 cyc rcp-tput (`3/2 q4`)
    ///   - L1D stack spill+reload round-trip: 6.22 cyc (`gpr_spill = 6`, `vec_spill = 7`)
    pub(crate) const AARCH64_M4_NEOVERSE: Self = Self {
        gpr_reg_budget: RegisterBudget::M4.gpr,
        vec_reg_budget: RegisterBudget::M4.vector,
        gpr_spill_penalty_per_reg: RegisterBudget::M4.gpr_spill_cycles,
        vec_spill_penalty_per_reg: RegisterBudget::M4.vector_spill_cycles,
        alu: OpCost::new(1, 1),
        shift_bitwise: OpCost::new(1, 1),
        shifted_alu: OpCost::new(1, 2),
        lea_3op: OpCost::new(1, 2),
        mul: OpCost::new(3, 2),
        madd: OpCost::new(3, 2),
        msub: OpCost::new(3, 2),
        select: OpCost::new(1, 2),
        vec_zero: OpCost::new(1, 1),
        vec_int_alu: OpCost::M4_VECTOR_ALU,
        vec_int_mul: OpCost::M4_VECTOR_MUL,
        vec_int_fma: OpCost::M4_VECTOR_MLA,
        vec_fp_alu: OpCost::new(2, 2),
        vec_fp_mul: OpCost::new(3, 2),
        vec_fp_fma: OpCost::new(3, 2),
        vec_narrow: OpCost::new(2, 2),
    };

    /// Calibrated for **AMD Zen 4 / Intel Skylake** (x86-64):
    /// - 12 allocatable GPR64, 14 allocatable XMM128 registers (tighter file -> higher spill penalty).
    /// - 1-cycle integer ALU and 3-op `lea` (`[base + idx*scale]`, `[base + disp]`).
    /// - 3-cycle `imul`; 2-cycle `cmovcc`; no scalar `madd`/`msub`.
    /// - 2-cycle int SIMD ALU, 3-cycle FP SIMD add/sub, 4-cycle FP SIMD mul/FMA.
    pub(crate) const X86_64_ZEN4_SKYLAKE: Self = Self {
        gpr_reg_budget: RegisterBudget::ZEN4_SKYLAKE.gpr,
        vec_reg_budget: RegisterBudget::ZEN4_SKYLAKE.vector,
        gpr_spill_penalty_per_reg: RegisterBudget::ZEN4_SKYLAKE.gpr_spill_cycles,
        vec_spill_penalty_per_reg: RegisterBudget::ZEN4_SKYLAKE.vector_spill_cycles,
        alu: OpCost::new(1, 1),
        shift_bitwise: OpCost::new(1, 2),
        shifted_alu: OpCost::new(2, 4),
        lea_3op: OpCost::new(1, 2),
        mul: OpCost::new(3, 4),
        madd: OpCost::new(4, 4),
        msub: OpCost::new(4, 4),
        select: OpCost::new(2, 2),
        vec_zero: OpCost::new(1, 1),
        vec_int_alu: OpCost::X86_VECTOR_ALU,
        vec_int_mul: OpCost::X86_VECTOR_MUL,
        // Existing i16x8 multiply-accumulate rows expand to VPMULLW
        // followed by VPADDW or VPSUBW. Charge both instructions.
        vec_int_fma: OpCost::new(
            OpCost::X86_VECTOR_MUL.latency + OpCost::X86_VECTOR_ALU.latency,
            OpCost::X86_VECTOR_MUL.recip_throughput_q4 + OpCost::X86_VECTOR_ALU.recip_throughput_q4,
        ),
        vec_fp_alu: OpCost::new(3, 2),
        vec_fp_mul: OpCost::new(4, 2),
        vec_fp_fma: OpCost::new(4, 2),
        vec_narrow: OpCost::new(3, 4),
    };

    /// Fallback conservative table for non-native targets.
    pub(crate) const GENERIC: Self = Self {
        gpr_reg_budget: 16,
        vec_reg_budget: 16,
        gpr_spill_penalty_per_reg: 5,
        vec_spill_penalty_per_reg: 6,
        ..Self::AARCH64_M4_NEOVERSE
    };

    pub(crate) const fn for_architecture(arch: Architecture) -> Self {
        match arch {
            Architecture::Aarch64 => Self::AARCH64_M4_NEOVERSE,
            Architecture::X86_64 => Self::X86_64_ZEN4_SKYLAKE,
            Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => Self::GENERIC,
        }
    }
}

/// The implicit scalar normalization and vector paths retain both existing
/// algorithms. An explicit graph selection can run either one in isolation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SearchPolicy {
    pub(crate) exact: bool,
    pub(crate) revisit: bool,
    pub(crate) extended: bool,
    pub(crate) lookback: bool,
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
    /// (defaults: `24` on AArch64, `12` on x86-64).
    pub(crate) target_reg_budget: u16,
    /// Penalty in cycles per GPR exceeding `target_reg_budget`.
    pub(crate) spill_penalty_per_reg: u32,
    /// Available 128-bit vector register budget before spills occur
    /// (defaults: `24` on AArch64, `14` on x86-64).
    pub(crate) target_vec_reg_budget: u16,
    /// Penalty in cycles per vector register exceeding `target_vec_reg_budget`.
    pub(crate) vec_spill_penalty_per_reg: u32,
    /// Per-ISA calibrated latency and reciprocal-throughput table.
    pub(crate) table: IsaCostTable,
}

impl TargetCostModel {
    pub(super) const fn prices_simd(&self) -> bool {
        matches!(self.arch, Architecture::Aarch64 | Architecture::X86_64)
    }

    fn register_budget(&self) -> RegisterBudget {
        RegisterBudget {
            gpr: self.target_reg_budget,
            vector: self.target_vec_reg_budget,
            gpr_spill_cycles: self.spill_penalty_per_reg,
            vector_spill_cycles: self.vec_spill_penalty_per_reg,
        }
    }

    pub(crate) const fn for_architecture(arch: Architecture) -> Self {
        let table = IsaCostTable::for_architecture(arch);
        Self {
            arch,
            search: SearchPolicy::BASELINE,
            target_reg_budget: table.gpr_reg_budget,
            spill_penalty_per_reg: table.gpr_spill_penalty_per_reg,
            target_vec_reg_budget: table.vec_reg_budget,
            vec_spill_penalty_per_reg: table.vec_spill_penalty_per_reg,
            table,
        }
    }

    /// Calibrated `(latency, recip_throughput_q4)` of executing a single `ENode`
    /// on the target ISA.
    #[inline]
    pub(crate) const fn node_cost(&self, node: ENode) -> OpCost {
        let t = &self.table;
        match node {
            ENode::External(_) | ENode::ExternalVec(_) => OpCost::new(0, 0),
            ENode::Const(c) => {
                let lat = self.const_materialize_cost(c);
                OpCost::new(lat, (lat as u16).saturating_mul(2))
            }
            ENode::Add(_, _)
            | ENode::Sub(_, _)
            | ENode::SubImm(_, _)
            | ENode::And(_, _)
            | ENode::Or(_, _)
            | ENode::Xor(_, _)
            | ENode::Not(_)
            | ENode::Zext(_, _)
            | ENode::Sext(_, _) => t.alu,
            ENode::AddImm(_, _) | ENode::AddShiftedLeft { .. } => t.lea_3op,
            ENode::ShiftedAlu { .. } => t.shifted_alu,
            ENode::ShlImm(_, _)
            | ENode::ShrUImm(_, _)
            | ENode::ShrSImm(_, _)
            | ENode::AndMask(_, _)
            | ENode::ExtractBits(..) => t.shift_bitwise,
            ENode::Mul(_, _) | ENode::MulImm(_, _) => t.mul,
            ENode::Madd { .. } => t.madd,
            ENode::Select { .. } => t.select,
            ENode::VecZero => t.vec_zero,
            ENode::VecAddI16x8(..)
            | ENode::VecSubI16x8(..)
            | ENode::VecSraI16x8(..)
            | ENode::VecSatAddI16x8(..)
            | ENode::VecSatSubI16x8(..)
            | ENode::VecAddU32x4(..)
            | ENode::VecSubI32x4(..)
            | ENode::VecSraI32x4(..)
            | ENode::VecXorU64x2(..)
            | ENode::VecXorU32x4(..)
            | ENode::VecAndU32x4(..)
            | ENode::VecOrU32x4(..)
            | ENode::VecAndI16x8(..) => t.vec_int_alu,
            ENode::VecMulI16x8(..) | ENode::VecMulI32x4(..) => t.vec_int_mul,
            ENode::VecMulAddI16x8 { .. }
            | ENode::VecMulSubI16x8 { .. }
            | ENode::VecMulAddI32x4 { .. } => t.vec_int_fma,
            ENode::VecNarrowI16x8ToU8x8Sat(_)
            | ENode::VecSraNarrowI16x8ToU8x8Sat(..)
            | ENode::VecWidenU8x8ToI16x8(_)
            | ENode::VecWidenLowI16x8ToI32x4(_)
            | ENode::VecWidenHighI16x8ToI32x4(_) => t.vec_narrow,
            ENode::VecPackI32x4PairToI16x8Sat(..) => match self.arch {
                // AArch64 emits `sqxtn.4h` + `sqxtn2.8h` (2 narrowing ops).
                Architecture::Aarch64 => OpCost::new(
                    t.vec_narrow.latency.saturating_mul(2),
                    t.vec_narrow.recip_throughput_q4.saturating_mul(2),
                ),
                Architecture::X86_64
                | Architecture::Alpha
                | Architecture::Wasm32
                | Architecture::Wasm64 => t.vec_narrow,
            },
            ENode::VecAddF32x4(..)
            | ENode::VecSubF32x4(..)
            | ENode::VecAddF64x2(..)
            | ENode::VecSubF64x2(..) => t.vec_fp_alu,
            ENode::VecMulF32x4(..) | ENode::VecMulF64x2(..) => t.vec_fp_mul,
            ENode::VecFmaF32x4 { .. } | ENode::VecFmaF64x2 { .. } => t.vec_fp_fma,
        }
    }

    /// Cycle latency of executing a single `ENode` on the target ISA.
    #[inline]
    pub(crate) const fn node_latency(&self, node: ENode) -> u32 {
        self.node_cost(node).latency
    }

    #[inline]
    const fn const_materialize_cost(&self, c: u64) -> u32 {
        match self.arch {
            Architecture::Aarch64 => {
                selected_instructions::instructions::aarch64_materialization(c, 0).word_count()
                    as u32
            }
            Architecture::X86_64 => {
                if c <= u32::MAX as u64
                    || ((c as i64) >= i32::MIN as i64 && (c as i64) <= i32::MAX as i64)
                {
                    1
                } else {
                    2
                }
            }
            Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => 1,
        }
    }
}

/// Lexicographic schedule order. A zero first component preserves the
/// existing encoded-size objective outside SIMD regions.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct ForestScore {
    bottleneck_q4: u32,
    bytes: u64,
    penalized_cycles: u64,
    cycles: u64,
    throughput_q4: u64,
    exact_losses: u64,
}

/// Optimal DP solution for a single canonical e-class.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ClassCost {
    pub(crate) cycle_cost: u32,
    subtree_bytes: u64,
    pub(crate) throughput_q4: u32,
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
}

// No choice (None), priced extraction (Some), or a recorded fallback.
pub(super) type ExtractionRoute = Result<Option<u8>, &'static str>;

impl DpExtraction {
    /// Runs bottom-up Sethi-Ullman register-pressure-aware DP over `eg`.
    #[cfg(any(test, feature = "dag-profile"))]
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
        Self::solve_legal_roots_with_exact_preference(eg, model, roots, can_emit, price, |_, _| {
            true
        })
    }

    /// Rank only existing legal alternatives, breaking equal-cost ties in favor
    /// of alternatives that preserve checked exact arithmetic (`preserves_exact`).
    pub(crate) fn solve_legal_roots_with_exact_preference(
        eg: &AeGraph,
        model: &TargetCostModel,
        roots: &[EClassId],
        can_emit: impl Fn(ENode) -> bool,
        price: impl Fn(ENode) -> Option<u32>,
        preserves_exact: impl Fn(EClassId, ENode) -> bool,
    ) -> Option<Self> {
        let mut route = Err("no_legal_plan");
        let result = Self::solve_recorded_with_exact_preference(
            eg,
            model,
            roots,
            can_emit,
            price,
            preserves_exact,
            model.search.exact.then_some(&mut route),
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
        Self::solve_recorded_with_exact_preference(
            eg,
            model,
            roots,
            can_emit,
            price,
            |_, _| true,
            route,
        )
    }

    pub(crate) fn solve_recorded_with_exact_preference(
        eg: &AeGraph,
        model: &TargetCostModel,
        roots: &[EClassId],
        can_emit: impl Fn(ENode) -> bool,
        price: impl Fn(ENode) -> Option<u32>,
        preserves_exact: impl Fn(EClassId, ENode) -> bool,
        mut route: Option<&mut ExtractionRoute>,
    ) -> Option<Self> {
        let order = eg.topological_order();
        let competing = order.iter().any(|&class| eg.class_nodes(class).len() > 1);
        // A single unknown price prevents a consistent comparison. In that
        // case the empty table keeps the existing latency objective for the
        // whole solve. Never remove an alternative because its cost is unknown.
        let mut prices = Vec::new();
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
            &order,
            &[],
            &can_emit,
            &prices,
            &preserves_exact,
            &[],
        );
        // A schedule omits classes with no cover. Reject incomplete plans
        // before comparing costs or recording a partial schedule.
        for &root in roots {
            tree.class_cost(eg, root)?;
        }
        // With only one encoding per value there is nothing to choose, even
        // for a DAG. A single output, on the other hand, can hide a diamond.
        if roots.is_empty() || !competing {
            if let Some(report) = route {
                *report = Ok(None);
            }
            return Some(tree);
        }

        if prices.is_empty()
            && let Some(report) = route.take()
        {
            *report = Err("unknown_price");
        }
        let mut reachable = vec![false; eg.class_count()];
        let mut shared = vec![false; eg.class_count()];
        let mut last_parent = vec![None; eg.class_count()];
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
                    let i = eg.find_const(child).0 as usize;
                    if last_parent[i] != Some(class) {
                        shared[i] |= reachable[i];
                        reachable[i] = true;
                        last_parent[i] = Some(class);
                    }
                }
            }
        }
        if !shared.iter().enumerate().any(|(i, &share)| {
            share
                && tree.costs[i].is_some_and(|cost| {
                    cost.cycle_cost > 0 || (route.is_some() && cost.subtree_bytes != 0)
                })
        }) {
            if let Some(report) = route {
                *report = if simd::vector_roots(eg, &tree, model, roots) {
                    // Tree DP optimized the bottleneck, so it cannot certify
                    // a minimum byte count even for a single producer tree.
                    Err("simd_bottleneck")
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
                &order,
                &tree,
                &reachable,
                &can_emit,
                &prices,
                model.search.extended,
            )
        });
        let proposal = Self::solve_ordered(
            eg,
            model,
            &order,
            &shared,
            &can_emit,
            &prices,
            &preserves_exact,
            &[],
        );
        let tree_score = tree.forest_score(eg, model, roots, &prices, &preserves_exact);
        let proposal_score = proposal.forest_score(eg, model, roots, &prices, &preserves_exact);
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
            for available in [&reachable, &shared]
                .into_iter()
                .take(1 + usize::from(has_private_work))
            {
                let reuse = Self::solve_ordered(
                    eg,
                    model,
                    &order,
                    available,
                    &can_emit,
                    &prices,
                    &preserves_exact,
                    &[],
                );
                let reuse_score = reuse.forest_score(eg, model, roots, &prices, &preserves_exact);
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
                        &order,
                        &reachable,
                        &can_emit,
                        &prices,
                        &preserves_exact,
                        &[],
                    );
                    let output_score =
                        outputs.forest_score(eg, model, roots, &prices, &preserves_exact);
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
                            &order,
                            &[],
                            &can_emit,
                            &prices,
                            &preserves_exact,
                            &plan.selected,
                        );
                        let actual =
                            candidate.forest_score(eg, model, roots, &prices, &preserves_exact);
                        if actual.bytes != plan.bytes {
                            *report = Err("reconstruction");
                        } else if actual < score {
                            super::graph_event(format_args!("exact improved"));
                            winner = candidate;
                        } else if plan.bytes < score.bytes {
                            *report = Err("simd_bottleneck");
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
            let op = model.node_cost(node);
            cycles += u64::from(op.latency);
            throughput += u64::from(op.recip_throughput_q4);
            spill = spill.max(cost.total_cost - cost.cycle_cost);
        }
        ForestScore {
            bottleneck_q4: simd::graph_score(eg, self, model, &schedule, roots),
            bytes,
            penalized_cycles: cycles + u64::from(spill),
            cycles,
            throughput_q4: throughput,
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
        let mut costs: Vec<Option<ClassCost>> = vec![None; eg.class_count()];
        for &class in order {
            type Rank = (u32, u64, u8, u32, u32, u32, u16, u8, u8);
            let mut best: Option<(Rank, ClassCost)> = None;
            let alternatives = match selected.get(class.0 as usize) {
                Some(Some(wanted)) => std::slice::from_ref(wanted),
                _ => eg.class_nodes(class),
            };
            for &nid in alternatives {
                let node = eg.node(nid);
                if !can_emit(node) {
                    continue;
                }
                let (raw_children, arity) = node.children();

                // Deduplicate canonical child classes for cycle sum and Ershov number.
                let mut uniq_children = [EClassId(0); 3];
                let mut uniq_len = 0usize;
                let mut all_ready = true;
                for &child in &raw_children[..arity] {
                    let cc = eg.find_const(child);
                    if costs[cc.0 as usize].is_none() {
                        all_ready = false;
                        break;
                    }
                    if !uniq_children[..uniq_len].contains(&cc) {
                        uniq_children[uniq_len] = cc;
                        uniq_len += 1;
                    }
                }
                if !all_ready {
                    continue;
                }

                let mut subtree_bytes = if prices.is_empty() {
                    0
                } else {
                    u64::from(prices[nid.0 as usize])
                };
                let op_cost = model.node_cost(node);
                let vector = model.prices_simd() && node.reg_class() == RegFileClass::Vec128;
                let mut cycle_cost = op_cost.latency;
                let mut literal_reads = 0u8;
                let mut throughput_q4 = u32::from(op_cost.recip_throughput_q4);
                let mut child_gpr_regs = [0u16; 3];
                let mut child_vec_regs = [0u16; 3];
                let mut max_child_gpr = 0u16;
                let mut max_child_vec = 0u16;
                for i in 0..uniq_len {
                    let cc = costs[uniq_children[i].0 as usize].expect("checked ready");
                    if !prices.is_empty()
                        && matches!(eg.node(cc.best_node), ENode::External(_))
                        && eg.const_val(uniq_children[i]).is_some()
                    {
                        literal_reads += 1;
                    }
                    if !shared
                        .get(uniq_children[i].0 as usize)
                        .copied()
                        .unwrap_or(false)
                    {
                        cycle_cost = if vector {
                            // Sibling producer chains can execute concurrently.
                            cycle_cost.max(op_cost.latency.saturating_add(cc.cycle_cost))
                        } else {
                            cycle_cost.saturating_add(cc.cycle_cost)
                        };
                        subtree_bytes = subtree_bytes.saturating_add(cc.subtree_bytes);
                    }
                    // A shared value may be ready, but producing it still takes
                    // execution resources. Keep that tie-breaker so a folded
                    // shift can win even when another producer benefits from reuse.
                    throughput_q4 = throughput_q4.saturating_add(cc.throughput_q4);
                    child_gpr_regs[i] = cc.gpr_regs_needed;
                    child_vec_regs[i] = cc.vec_regs_needed;
                    max_child_gpr = max_child_gpr.max(cc.gpr_regs_needed);
                    max_child_vec = max_child_vec.max(cc.vec_regs_needed);
                }

                let (gpr_regs_needed, vec_regs_needed, regs_needed) = match node.reg_class() {
                    RegFileClass::Gpr => {
                        let gpr = sethi_ullman_regs(&mut child_gpr_regs[..uniq_len]);
                        (gpr, max_child_vec, gpr)
                    }
                    RegFileClass::Vec128 => {
                        let vec = sethi_ullman_regs(&mut child_vec_regs[..uniq_len]);
                        (max_child_gpr, vec, vec)
                    }
                };
                let budget = model.register_budget();
                let spill_penalty = budget.spill_cycles(gpr_regs_needed, vec_regs_needed);
                let bottleneck_q4 = if vector {
                    budget.bottleneck_q4(
                        cycle_cost.saturating_mul(4),
                        throughput_q4,
                        gpr_regs_needed,
                        vec_regs_needed,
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
                    throughput_q4,
                    regs_needed,
                    gpr_regs_needed,
                    vec_regs_needed,
                    total_cost,
                    best_node: nid,
                };
                // An equally short immediate need not keep a constant's
                // external home live across an overlapping output copy.
                let key = (
                    bottleneck_q4,
                    subtree_bytes,
                    literal_reads,
                    total_cost,
                    cycle_cost,
                    throughput_q4,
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
                        && throughput_q4 == 0
                        && regs_needed == 1
                        && exact_penalty == 0
                        && tie_rank == 0
                    {
                        break;
                    }
                }
            }
            if let Some((_, chosen)) = best {
                costs[class.0 as usize] = Some(chosen);
            }
        }

        Self { costs }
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
        if roots.is_empty() {
            return Vec::new();
        }
        let class_count = eg.class_count();
        let mut schedule = Vec::with_capacity(class_count);
        if class_count <= 64 {
            let mut emitted_mask = 0u64;
            for &root in roots {
                let canon = eg.find_const(root);
                self.emit_recursive_small(eg, canon, &mut emitted_mask, &mut schedule);
            }
            return schedule;
        }
        let mut emitted = vec![false; class_count];
        for &root in roots {
            let canon = eg.find_const(root);
            self.emit_recursive(eg, canon, &mut emitted, &mut schedule);
        }
        schedule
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
            let cc = eg.find_const(child);
            if !ordered[..count].iter().any(|&(id, _)| id == cc) {
                let r = self.costs[cc.0 as usize].map_or(1, |c| match parent_class {
                    RegFileClass::Gpr => c.gpr_regs_needed,
                    RegFileClass::Vec128 => c.vec_regs_needed,
                });
                ordered[count] = (cc, r);
                count += 1;
            }
        }
        // Insertion sort for <= 3 elements (descending by `regs_needed`).
        for i in 1..count {
            let mut j = i;
            while j > 0 && ordered[j].1 > ordered[j - 1].1 {
                ordered.swap(j, j - 1);
                j -= 1;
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
            let (a, b) = (child_regs[0].max(1), child_regs[1].max(1));
            if a == b {
                a.saturating_add(1)
            } else {
                a.max(b)
            }
        }
        3 => {
            let (r0, r1, r2) = (
                child_regs[0].max(1),
                child_regs[1].max(1),
                child_regs[2].max(1),
            );
            let (a0, a1) = if r0 >= r1 { (r0, r1) } else { (r1, r0) };
            let (d0, b1) = if a0 >= r2 { (a0, r2) } else { (r2, a0) };
            let (d1, d2) = if a1 >= b1 { (a1, b1) } else { (b1, a1) };
            d0.max(d1.saturating_add(1)).max(d2.saturating_add(2))
        }
        _ => {
            // Sort descending and compute `max_i (r_i + i)`.
            for i in 1..child_regs.len() {
                let mut j = i;
                while j > 0 && child_regs[j] > child_regs[j - 1] {
                    child_regs.swap(j, j - 1);
                    j -= 1;
                }
            }
            let mut peak = 1u16;
            for (idx, &r) in child_regs.iter().enumerate() {
                peak = peak.max(r.max(1).saturating_add(idx as u16));
            }
            peak
        }
    }
}

/// Deterministic tie-breaker when two e-nodes have identical `(total_cost, cycle_cost, throughput_q4, regs_needed)`.
/// Prefers already-live `External` values, then `Const`/`VecZero`, then fused ISA ops.
#[inline]
const fn node_tie_rank(node: ENode) -> u8 {
    match node {
        ENode::External(_) | ENode::ExternalVec(_) => 0,
        ENode::Const(_) | ENode::VecZero => 1,
        ENode::AddShiftedLeft { .. }
        | ENode::ShiftedAlu { .. }
        | ENode::Madd { .. }
        | ENode::VecMulAddI16x8 { .. }
        | ENode::VecMulSubI16x8 { .. }
        | ENode::VecMulAddI32x4 { .. }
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
    let n = eg.class_count();
    let mut remaining_uses = vec![0usize; n];
    for &c in schedule {
        if let Some(cost) = dp.class_cost(eg, c) {
            let (children, arity) = eg.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &ch in &children[..arity] {
                let cc = eg.find_const(ch);
                if !seen[..seen_len].contains(&cc) {
                    seen[seen_len] = cc;
                    seen_len += 1;
                    remaining_uses[cc.0 as usize] += 1;
                }
            }
        }
    }
    for &r in roots {
        let rc = eg.find_const(r);
        remaining_uses[rc.0 as usize] += 1;
    }

    let mut live = vec![false; n];
    let mut cur_live = 0usize;
    let mut peak = 0usize;

    for &c in schedule {
        let root = eg.find_const(c);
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
        for &ch in &children[..arity] {
            let cc = eg.find_const(ch);
            if !seen[..seen_len].contains(&cc) {
                seen[seen_len] = cc;
                seen_len += 1;
                if remaining_uses[cc.0 as usize] > 0 {
                    remaining_uses[cc.0 as usize] -= 1;
                    if remaining_uses[cc.0 as usize] == 0 && live[cc.0 as usize] {
                        live[cc.0 as usize] = false;
                        cur_live -= 1;
                    }
                }
            }
        }
        // Result becomes live when produced (if it has uses).
        if !live[root.0 as usize] && remaining_uses[root.0 as usize] > 0 {
            live[root.0 as usize] = true;
            cur_live += 1;
            peak = peak.max(cur_live);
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
}
