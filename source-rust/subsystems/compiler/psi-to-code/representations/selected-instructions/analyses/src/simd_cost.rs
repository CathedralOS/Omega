// Shared arithmetic, issue-port, and spill-cost models for counted-loop selection and the
// selected-expression extractor. `OpCost` separates dependent-chain latency (whole cycles)
// from independent issue rate (`cycles_per_issue_quarter_cycles`, in quarter cycles) because rounding
// every operation to whole cycles erases the difference between 1-wide and 4-wide vector
// issue. `RegisterBudget` models GPR and vector register files as disjoint banks that cannot
// borrow capacity from each other, adding L1 spill/reload round-trip cycles on top of
// `max(critical_path, port_pressure)`. `WasmSimd128` compares unroll widths 1, 2, and 4 on
// equal work by doubling the narrower winner's `(cycles, instructions)` before comparing.
//
// Scope boundary: these tables are tuning estimates for loop-width and expression selection
// only. They never admit instructions, alter legality, or probe the host CPU at compile time.
//
// Provenance: Apple M4 integer and f32x4 kernel bounds live in
// `wiki/benchmarks/simd_unroll_m4.md` and `wiki/benchmarks/simd_f32_m4.md`; per-target CPU
// profiles and source spreadsheets live in `simd_cost/profiles.rs` and
// `wiki/benchmarks/simd_target_costs.md`.

mod port_model;
mod profiles;
pub use port_model::{ExecutionPortMask, PORT_COUNT, PortPressure, ScheduleEntry};
pub use profiles::{MicroarchModel, SimdProfile};

/// Front-end decode, op-cache, and loop-body byte budgets for one CPU microarchitecture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrontendBudget {
    /// Peak decoded instructions / micro-ops dispatched per cycle.
    pub issue_width: u32,
    /// Hot-loop decoded-op ceiling before op-cache / loop-stream-detector thrash penalty.
    pub hot_loop_op_limit: u32,
    /// Hot-loop encoded byte ceiling before I-cache / op-cache line pressure penalty.
    pub hot_loop_byte_limit: u32,
    /// Penalty in quarter-cycles per excess decoded op above `hot_loop_op_limit`.
    pub excess_op_penalty_quarter_cycles: u32,
}

impl FrontendBudget {
    /// Quarter-cycle penalty for a loop body exceeding the op-cache or byte budget.
    pub const fn penalty_quarter_cycles(self, decoded_ops: u32, encoded_bytes: u32) -> u32 {
        let excess_ops = decoded_ops.saturating_sub(self.hot_loop_op_limit);
        let op_penalty = excess_ops.saturating_mul(self.excess_op_penalty_quarter_cycles);
        let excess_bytes = encoded_bytes.saturating_sub(self.hot_loop_byte_limit);
        // Charge 1 quarter-cycle per 16 excess bytes (one cache-fetch granule).
        let byte_penalty = excess_bytes.div_ceil(16);
        op_penalty.saturating_add(byte_penalty)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpCost {
    /// Cycles from a ready input to a usable result.
    pub latency: u32,
    /// Quarter cycles of issue bandwidth per independent operation.
    pub cycles_per_issue_quarter_cycles: u16,
}

impl OpCost {
    // M4 i16x8 and i32x4 chains measure 2/3/3 cycles. With 16 independent
    // chains all three approach four instructions per cycle. See
    // wiki/benchmarks/simd_unroll_m4.md for the kernels and measurement bounds.
    // Independent f32x4 add/sub and multiply have the same issue rate and
    // respective 2/3 cycle latencies (wiki/benchmarks/simd_f32_m4.md).
    pub const M4_VECTOR_ALU: Self = Self::new(2, 1);
    pub const M4_VECTOR_MUL: Self = Self::new(3, 1);
    pub const M4_VECTOR_MLA: Self = Self::new(3, 1);

    pub const fn new(latency: u32, cycles_per_issue_quarter_cycles: u16) -> Self {
        Self {
            latency,
            cycles_per_issue_quarter_cycles,
        }
    }
}

/// Effective register budgets and estimated L1 spill/reload round trips.
/// The two banks cannot borrow spare capacity from one another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RegisterBudget {
    pub gpr: u16,                 // Effective allocatable GPRs before spilling starts.
    pub vector: u16,              // Effective allocatable vector registers; disjoint from `gpr`.
    pub gpr_spill_cycles: u32,    // Estimated L1 store+reload round-trip cycles per spilled GPR.
    pub vector_spill_cycles: u32, // Estimated L1 store+reload round-trip cycles per spilled vector.
}

impl RegisterBudget {
    pub const M4: Self = Self {
        gpr: 24,
        vector: 24,
        gpr_spill_cycles: 6,
        vector_spill_cycles: 7,
    };

    pub fn spill_cycles(self, gpr: u16, vector: u16) -> u32 {
        u32::from(gpr.saturating_sub(self.gpr))
            .saturating_mul(self.gpr_spill_cycles)
            .saturating_add(
                u32::from(vector.saturating_sub(self.vector))
                    .saturating_mul(self.vector_spill_cycles),
            )
    }

    /// Independent execution can overlap the critical path. A spilled value
    /// must still make a round trip through memory before its next use.
    pub fn bottleneck_quarter_cycles(
        self,
        critical_path_quarter_cycles: u32,
        port_pressure_quarter_cycles: u32,
        gpr: u16,
        vector: u16,
    ) -> u32 {
        critical_path_quarter_cycles
            .max(port_pressure_quarter_cycles)
            .saturating_add(self.spill_cycles(gpr, vector).saturating_mul(4))
    }
}

/// Per-vector work in an independent Wasm SIMD128 loop. These are portable
/// scheduling estimates, not measurements of a particular engine. Wasm has
/// no integer multiply-accumulate instruction. Charge both operations and
/// model a JIT overlapping independent load-to-store chains across copies.
#[derive(Clone, Copy, Debug, Default)]
pub struct WasmSimd128 {
    pub loads: u16,            // Vector loads per unrolled lane group.
    pub multiplies: u16, // Vector multiplies (charged separately from adds; Wasm lacks integer MLA).
    pub other_arithmetic: u16, // Non-multiply vector ALU ops per lane group.
    pub broadcasts: u16, // Loop-invariant splat vectors held live across the loop.
    pub peak_vectors: u16, // Peak live expression temporaries per unrolled copy (or shared in reductions).
    pub reduction: bool, // True when independent vector accumulators break a loop-carried add chain.
}

impl WasmSimd128 {
    const BUDGET: RegisterBudget = RegisterBudget {
        gpr: 10,
        vector: 12,
        gpr_spill_cycles: 5,
        vector_spill_cycles: 6,
    };

    /// Compare equal work at each doubling. At a tie in throughput prefer
    /// fewer dynamic instructions. A fixed trip bound limits the alternatives.
    pub fn group_width(self, max_vectors: u64) -> u32 {
        let mut best_width = 1;
        let mut best = self.cost(1);
        for width in [2, 4] {
            if u64::from(width) > max_vectors {
                break;
            }
            best = (best.0.saturating_mul(2), best.1.saturating_mul(2));
            let candidate = self.cost(width);
            if candidate < best {
                best = candidate;
                best_width = width;
            }
        }
        best_width
    }

    fn cost(self, width: u32) -> (u32, u32) {
        let loads = u32::from(self.loads);
        let multiplies = u32::from(self.multiplies);
        let arithmetic = u32::from(self.other_arithmetic);
        let two_loads = loads.saturating_mul(2);
        let alu_issue = width.saturating_mul(
            arithmetic
                .saturating_mul(2)
                .saturating_add(multiplies.saturating_mul(4)),
        );
        if self.reduction {
            // Independent vector accumulators break the loop-carried add chain
            // without a per-vector store; each copy reuses the expression temporaries.
            // `instructions` is always at least `width * (2 * loads)`.
            let per_vec = two_loads
                .saturating_add(arithmetic)
                .saturating_add(multiplies);
            let instructions = 6u32.saturating_add(width.saturating_mul(per_vec));
            let issue = instructions.max(alu_issue);
            let vectors = self
                .broadcasts
                .saturating_add(width as u16)
                .saturating_add(self.peak_vectors);
            let cycles = Self::BUDGET.bottleneck_quarter_cycles(
                8,
                issue,
                self.loads.saturating_add(4),
                vectors,
            );
            return (cycles, instructions);
        }
        // Two loads, one store, two simple ALU ops or one multiply per
        // cycle. The scaled index and backedge are shared by the group.
        let per_vec = loads
            .saturating_add(1)
            .saturating_mul(2)
            .saturating_add(arithmetic)
            .saturating_add(multiplies);
        let instructions = 6u32.saturating_add(width.saturating_mul(per_vec));
        let issue = instructions
            .max(width.saturating_mul(two_loads.max(4)))
            .max(alu_issue);
        let vectors = self
            .broadcasts
            .saturating_add(self.peak_vectors.saturating_mul(width as u16));
        let cycles =
            Self::BUDGET.bottleneck_quarter_cycles(4, issue, self.loads.saturating_add(4), vectors);
        (cycles, instructions)
    }
}

#[cfg(test)]
mod wasm_tests {
    use super::WasmSimd128;

    #[test]
    fn equal_work_respects_capacity_and_spill_pressure() {
        let mut demand = WasmSimd128 {
            loads: 2,
            broadcasts: 1,
            multiplies: 1,
            other_arithmetic: 1,
            peak_vectors: 2,
            reduction: false,
        };
        assert_eq!(demand.group_width(1), 1);
        assert_eq!(demand.group_width(3), 2);
        assert_eq!(demand.group_width(4), 4);
        demand.peak_vectors = 4;
        assert_eq!(demand.group_width(4), 2);
        demand.peak_vectors = 7;
        assert_eq!(demand.group_width(4), 1);
    }

    #[test]
    fn reduction_prices_independent_accumulators_and_spills() {
        let mut demand = WasmSimd128 {
            loads: 2,
            broadcasts: 0,
            multiplies: 1,
            other_arithmetic: 1,
            peak_vectors: 2,
            reduction: true,
        };
        assert_eq!(demand.group_width(1), 1);
        assert_eq!(demand.group_width(3), 2);
        assert_eq!(demand.group_width(4), 4);
        demand.peak_vectors = 11;
        assert_eq!(demand.group_width(4), 1);
    }
}
