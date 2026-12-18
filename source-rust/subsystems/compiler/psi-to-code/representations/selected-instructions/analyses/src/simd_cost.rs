//! Shared arithmetic and spill costs for counted-loop selection and the
//! selected-expression extractor. The latter's cost calibrator measures
//! latency in dependent chains and reciprocal throughput in independent ones.
//! Keep fractional throughput until comparing alternatives. Rounding every
//! operation to a cycle hides the difference between one and four issue slots.

mod profiles;
pub use profiles::SimdProfile;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpCost {
    /// Cycles from a ready input to a usable result.
    pub latency: u32,
    /// Quarter cycles of issue bandwidth per independent operation.
    pub recip_throughput_q4: u16,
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

    pub const fn new(latency: u32, recip_throughput_q4: u16) -> Self {
        Self {
            latency,
            recip_throughput_q4,
        }
    }
}

/// Effective register budgets and estimated L1 spill/reload round trips.
/// The two banks cannot borrow spare capacity from one another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RegisterBudget {
    pub gpr: u16,
    pub vector: u16,
    pub gpr_spill_cycles: u32,
    pub vector_spill_cycles: u32,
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
    pub fn bottleneck_q4(
        self,
        critical_path_q4: u32,
        port_pressure_q4: u32,
        gpr: u16,
        vector: u16,
    ) -> u32 {
        critical_path_q4
            .max(port_pressure_q4)
            .saturating_add(self.spill_cycles(gpr, vector).saturating_mul(4))
    }
}

/// Per-vector work in an independent Wasm SIMD128 loop. These are portable
/// scheduling estimates, not measurements of a particular engine. Wasm has
/// no integer multiply-accumulate instruction. Charge both operations and
/// model a JIT overlapping independent load-to-store chains across copies.
#[derive(Clone, Copy, Debug, Default)]
pub struct WasmSimd128 {
    pub loads: u16,
    pub multiplies: u16,
    pub other_arithmetic: u16,
    pub broadcasts: u16,
    pub peak_vectors: u16,
    pub reduction: bool,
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
            let cycles =
                Self::BUDGET.bottleneck_q4(8, issue, self.loads.saturating_add(4), vectors);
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
        let cycles = Self::BUDGET.bottleneck_q4(4, issue, self.loads.saturating_add(4), vectors);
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
