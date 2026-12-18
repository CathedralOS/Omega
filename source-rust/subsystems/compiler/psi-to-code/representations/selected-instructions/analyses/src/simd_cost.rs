//! Shared arithmetic and spill costs for counted-loop selection and the
//! selected-expression extractor. The latter's cost calibrator measures
//! latency in dependent chains and reciprocal throughput in independent ones.
//! Keep fractional throughput until comparing alternatives. Rounding every
//! operation to a cycle hides the difference between one and four issue slots.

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
    pub const M4_VECTOR_ALU: Self = Self::new(2, 1);
    pub const M4_VECTOR_MUL: Self = Self::new(3, 1);
    pub const M4_VECTOR_MLA: Self = Self::new(3, 1);
    pub const X86_VECTOR_ALU: Self = Self::new(2, 2);
    pub const X86_VECTOR_MUL: Self = Self::new(3, 4);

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
    pub const ZEN4_SKYLAKE: Self = Self {
        gpr: 12,
        vector: 14,
        gpr_spill_cycles: 6,
        vector_spill_cycles: 7,
    };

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
