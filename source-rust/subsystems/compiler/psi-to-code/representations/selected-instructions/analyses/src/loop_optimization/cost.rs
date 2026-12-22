// Quarter-cycle loop cost model and bounded shape selector shared by
// `auto_vectorize` and target-adaptive loop optimization passes.
//
// `LoopDemand` summarizes one logical vector iteration's memory transfers,
// arithmetic quarter-cycles, reduction recurrence, and live GPR/vector
// pressure. `LoopDemand::evaluate` prices any `LoopShape` against the target
// `SimdProfile`, accounting for port ceilings, recurrence bounds
// (`ceil(iterations / accumulators) * latency`), and disjoint GPR/vector
// register-file spill penalties.

use crate::simd_cost::{OpCost, SimdProfile};

/// Candidate vector-width and interleaving shape for a counted loop body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopShape {
    /// Logical 128-bit iterations packed per physical vector (`1` for 128-bit
    /// XMM/Q, `2` for AVX2 YMM, `4` for AVX-512 ZMM).
    pub iterations_per_vector: u32,
    /// Independent physical vector streams interleaved per backedge (`1`, `2`, `4`, or `8`).
    pub interleave: u32,
    /// Independent reduction accumulators (`1` for strict-order reductions, or
    /// up to `interleave` for certified associative reductions).
    pub accumulators: u32,
    /// True when AArch64 `LDP`/`STP` pairs adjacent 128-bit memory transfers.
    pub paired_transfers: bool,
}

/// Execution width is a tuning fact, independent of ISA availability.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ZmmExecution {
    #[default]
    Split256,
    Native512,
}

impl LoopShape {
    pub(crate) fn execution_parts(self, execution: ZmmExecution) -> u32 {
        if self.iterations_per_vector == 4 && execution == ZmmExecution::Split256 {
            2
        } else {
            1
        }
    }

    /// Construct a single-width unroll shape matching `auto_vectorize`'s
    /// group-unrolling model, where each interleaved stream owns its own
    /// reduction accumulator.
    pub const fn unroll(vectors: u32, paired_transfers: bool) -> Self {
        Self {
            iterations_per_vector: 1,
            interleave: vectors,
            accumulators: vectors,
            paired_transfers,
        }
    }

    /// Construct a general width/interleave candidate shape.
    pub const fn vector_group(
        iterations_per_vector: u32,
        interleave: u32,
        accumulators: u32,
        paired_transfers: bool,
    ) -> Self {
        Self {
            iterations_per_vector,
            interleave,
            accumulators,
            paired_transfers,
        }
    }

    /// Physical vector count per group iteration.
    pub const fn vectors(self) -> u32 {
        self.interleave
    }

    /// Logical 128-bit iterations retired per backedge.
    pub const fn iterations_per_group(self) -> u32 {
        self.iterations_per_vector.saturating_mul(self.interleave)
    }

    /// Physical vector width in bits (`128`, `256` or `512`).
    pub const fn vector_bits(self) -> u32 {
        128u32.saturating_mul(self.iterations_per_vector)
    }
}

/// Primary throughput and instruction-count score for one group iteration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LoopScore {
    /// Quarter-cycles per group iteration; primary sort key in `Ord`.
    pub quarter_cycles: u32,
    /// Static instruction count per group iteration; breaks throughput ties.
    pub instructions: u32,
}

impl LoopScore {
    /// Scale a narrower group's score to twice the work for equal-work comparison.
    pub const fn twice(self) -> Self {
        Self {
            quarter_cycles: self.quarter_cycles.saturating_mul(2),
            instructions: self.instructions.saturating_mul(2),
        }
    }
}

/// Full cost and register-pressure evaluation of one candidate `LoopShape`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopCandidateEvaluation {
    pub shape: LoopShape,
    pub gpr_pressure: u16,
    pub vector_pressure: u16,
    pub spill_count: u32,
    pub score: LoopScore,
}

impl LoopCandidateEvaluation {
    /// Estimated cycles per logical iteration scaled by 100 (e.g., `875` = `8.75`).
    pub const fn cycles_per_iteration_hundredths(self) -> u32 {
        let iterations = self.shape.iterations_per_group();
        let divisor = if iterations == 0 { 1 } else { iterations };
        let scaled = (self.score.quarter_cycles as u64).saturating_mul(25);
        let rounded = (scaled.saturating_add((divisor as u64) / 2)) / (divisor as u64);
        if rounded > u32::MAX as u64 {
            u32::MAX
        } else {
            rounded as u32
        }
    }
}

/// Per-vector execution and register-pressure demand for a counted loop body.
#[derive(Debug, Clone, Copy)]
pub struct LoopDemand {
    pub x86: bool,
    /// True for 256-bit AVX2 YMM registers; false for 128-bit XMM/Q.
    pub wide: bool,
    pub profile: &'static SimdProfile,
    pub loads: u32,
    /// Narrow streams covering two result vectors per 128-bit load.
    pub half_loads: u32,
    /// Narrow streams covering four result vectors per 128-bit load.
    pub quarter_loads: u32,
    /// Low/high widen pairs sharing one 128-bit input across two slots.
    pub shared_extensions: u32,
    /// Widening transfers reusing a base+offset already computed in this group.
    pub reused_addresses: u32,
    pub arithmetic: u32,
    /// Quarter-cycles (`4 * cycles_per_issue`) summed across one vector's DAG ops.
    pub arithmetic_quarter_cycles: u32,
    pub reduction: Option<OpCost>,
    /// Broadcasts hoisted to the preheader occupying vector registers across the loop.
    pub invariant_vectors: u16,
    /// Peak simultaneous live vector temporaries within one copy of the DAG.
    pub peak_vectors: u16,
    /// Distinct bases, induction variable, step, bounds, and GPR broadcasts live across the loop.
    pub live_gprs: u16,
    /// True when the single-vector cutoff lives in a GPR rather than an immediate.
    pub register_cutoff: bool,
}

impl LoopDemand {
    /// Evaluate register pressure, spill count, and quarter-cycle cost for `shape`.
    pub fn evaluate(self, shape: LoopShape) -> LoopCandidateEvaluation {
        self.evaluate_with_execution(
            shape,
            ZmmExecution::Split256,
            0,
            self.profile
                .loop_registers(self.wide || shape.iterations_per_vector > 1),
        )
    }

    pub(crate) fn evaluate_with_execution(
        self,
        shape: LoopShape,
        execution: ZmmExecution,
        address_ops: u32,
        budget: crate::simd_cost::RegisterBudget,
    ) -> LoopCandidateEvaluation {
        let width = shape.interleave.max(1);
        let parts = shape.execution_parts(execution);
        let full_loads = self
            .loads
            .saturating_sub(self.half_loads)
            .saturating_sub(self.quarter_loads);
        let loads = full_loads
            .saturating_mul(width)
            .saturating_add(self.half_loads.saturating_mul(width.div_ceil(2)))
            .saturating_add(self.quarter_loads);
        let saved_extensions = self.shared_extensions.saturating_mul(width / 2);
        let stores = u32::from(self.reduction.is_none());
        let total_stores = stores.saturating_mul(width);
        let transfers = loads.saturating_add(total_stores);
        let addresses = if self.x86 || width == 1 {
            0
        } else {
            self.loads
                .saturating_add(stores)
                .saturating_sub(self.reused_addresses)
        };
        // Pair within a stream only. A single Q from each of two
        // independent bases still requires two loads.
        let memory_instructions = if shape.paired_transfers {
            (full_loads.saturating_add(stores))
                .saturating_mul(width.div_ceil(2))
                .saturating_add(self.half_loads)
                .saturating_add(self.quarter_loads)
        } else {
            transfers
        };
        let instructions = memory_instructions
            .saturating_add(address_ops)
            .saturating_add(self.arithmetic.saturating_mul(width))
            .saturating_sub(saved_extensions)
            .saturating_add(addresses)
            .saturating_add(3);
        let arithmetic_pressure_quarter_cycles = self
            .arithmetic_quarter_cycles
            .saturating_mul(width)
            .saturating_sub(saved_extensions.saturating_mul(u32::from(
                self.profile.widen.cycles_per_issue_quarter_cycles,
            )));
        let pressure_quarter_cycles = self
            .profile
            // Zen 4 issues two 256-bit halves but decodes one vector instruction.
            .loop_issue_quarter_cycles(
                loads.saturating_mul(parts),
                total_stores.saturating_mul(parts),
                instructions,
            )
            .max(arithmetic_pressure_quarter_cycles.saturating_mul(parts));
        // Only the Arm cover needs an address scratch. x86-64 encodes
        // the scaled index directly. Both may need a group-sized cutoff.
        let gpr_pressure = self
            .live_gprs
            .saturating_add(u16::from(address_ops > 0))
            .saturating_add(if width > 1 {
                u16::from(!self.x86) + u16::from(self.register_cutoff)
            } else {
                0
            });
        let reduction_accumulators = if self.reduction.is_some() {
            u16::try_from(shape.accumulators.max(1)).unwrap_or(u16::MAX)
        } else {
            0
        };
        let vector_pressure = self
            .peak_vectors
            .saturating_mul(u16::try_from(width).unwrap_or(u16::MAX))
            .saturating_add(reduction_accumulators)
            .saturating_add(self.invariant_vectors);
        let recurrence_quarter_cycles = self.reduction.map_or(4, |operation| {
            let group_iterations = shape.iterations_per_group().max(1);
            let accumulator_count = shape.accumulators.max(1);
            let serial_steps = group_iterations.div_ceil(accumulator_count);
            serial_steps
                .saturating_mul(operation.latency)
                .saturating_mul(4)
        });

        let spill_count = u32::from(gpr_pressure.saturating_sub(budget.gpr))
            .saturating_add(u32::from(vector_pressure.saturating_sub(budget.vector)));
        let quarter_cycles = budget.bottleneck_quarter_cycles(
            recurrence_quarter_cycles,
            pressure_quarter_cycles,
            gpr_pressure,
            vector_pressure,
        );
        LoopCandidateEvaluation {
            shape,
            gpr_pressure,
            vector_pressure,
            spill_count,
            score: LoopScore {
                quarter_cycles,
                instructions,
            },
        }
    }

    /// Return only the `(quarter_cycles, instructions)` score for `shape`.
    pub fn cost(self, shape: LoopShape) -> LoopScore {
        self.evaluate(shape).score
    }

    /// Select the best 1x/2x/4x unroll shape using equal-work doubling,
    /// preserving exact parity with `auto_vectorize`'s group unroller.
    pub fn select_unroll_shape(self, max_vectors: u64, allow_paired: bool) -> LoopShape {
        let mut best = LoopShape::unroll(1, false);
        if max_vectors < 2 {
            return best;
        }
        let mut best_score = self.cost(best);
        for vectors in [2, 4] {
            if max_vectors < u64::from(vectors) {
                break;
            }
            best_score = best_score.twice();
            for paired_transfers in [false, true] {
                if paired_transfers && !allow_paired {
                    continue;
                }
                let candidate = LoopShape::unroll(vectors, paired_transfers);
                let score = self.cost(candidate);
                if score < best_score {
                    best_score = score;
                    best = candidate;
                }
            }
        }
        best
    }

    /// Evaluate all bounded candidates up to `max_iterations` and choose the
    /// winner deterministically by:
    /// 1. lower cycles per logical iteration (requiring >= 5% predicted cycle
    ///    reduction to widen to a strictly larger expansion),
    /// 2. lower spill count,
    /// 3. lower instructions per logical iteration,
    /// 4. smaller expansion (`iterations_per_group`),
    /// 5. earlier candidate ordinal.
    pub fn select_best_candidate(
        self,
        candidates: &[LoopShape],
        max_iterations: u64,
    ) -> (
        Vec<LoopCandidateEvaluation>,
        Option<LoopCandidateEvaluation>,
    ) {
        let mut evaluations = Vec::with_capacity(candidates.len());
        let mut best: Option<LoopCandidateEvaluation> = None;
        for &shape in candidates {
            let iterations = u64::from(shape.iterations_per_group());
            // Only joint selection has the feature and register proof for ZMM.
            if !matches!(shape.iterations_per_vector, 1 | 2)
                || iterations == 0
                || iterations > max_iterations
            {
                continue;
            }
            let evaluation = self.evaluate(shape);
            if best.is_none_or(|current| is_better_candidate(evaluation, current)) {
                best = Some(evaluation);
            }
            evaluations.push(evaluation);
        }
        (evaluations, best)
    }
}

fn is_better_candidate(
    candidate: LoopCandidateEvaluation,
    incumbent: LoopCandidateEvaluation,
) -> bool {
    let candidate_iterations = u64::from(candidate.shape.iterations_per_group().max(1));
    let incumbent_iterations = u64::from(incumbent.shape.iterations_per_group().max(1));

    let candidate_cycles =
        u64::from(candidate.score.quarter_cycles).saturating_mul(incumbent_iterations);
    let incumbent_cycles =
        u64::from(incumbent.score.quarter_cycles).saturating_mul(candidate_iterations);
    if candidate_iterations > incumbent_iterations {
        // Widening to a larger expansion requires at least a 5% predicted cycle gain
        // (and must not regress total cycles).
        return candidate_cycles.saturating_mul(100) <= incumbent_cycles.saturating_mul(95)
            && candidate_cycles < incumbent_cycles;
    }
    if candidate_cycles != incumbent_cycles {
        return candidate_cycles < incumbent_cycles;
    }

    if candidate.spill_count != incumbent.spill_count {
        return candidate.spill_count < incumbent.spill_count;
    }

    let candidate_instructions =
        u64::from(candidate.score.instructions).saturating_mul(incumbent_iterations);
    let incumbent_instructions =
        u64::from(incumbent.score.instructions).saturating_mul(candidate_iterations);
    if candidate_instructions != incumbent_instructions {
        return candidate_instructions < incumbent_instructions;
    }

    candidate_iterations < incumbent_iterations
}
