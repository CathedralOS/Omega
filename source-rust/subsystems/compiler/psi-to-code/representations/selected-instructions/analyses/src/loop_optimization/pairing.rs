// 2D strided-row lane pairing (`PairAccess`, `PairComputation`) and joint
// width/interleave `LoopShape` pricing & selection over `SimdProfile` and
// Tier-2 constraint-aware register legality.
//
// Mechanism:
// We separate memory topology (`PairAccess`) from computation topology
// (`PairComputation`). For any 128-bit operation `F`, a 256-bit AVX2
// replacement `G` is legal whenever:
//   `G(concat(a0, a1), concat(b0, b1)) = concat(F(a0, b0), F(a1, b1))`
// Packing row `r` in the low 128-bit lane and row `r + 1` in the high 128-bit
// lane (`vinserti128` / `vextracti128`) lets every in-lane AVX2 instruction
// execute on two strided rows simultaneously with zero cross-lane fixups.
//
// `evaluate_paired_shape` combines:
//   - Tier-1 throughput & recurrence (`LoopDemand::evaluate`),
//   - Pairing pack/unpack costs (`SimdProfile::lane_insert_mem`, `lane_extract_mem`),
//   - Shuffle/permute port pressure (`SimdProfile::shuffle_issue_quarter_cycles`),
//   - Front-end hot-loop op-cache/byte penalties (`SimdProfile::frontend_penalty_quarter_cycles`),
//   - Tier-2 constraint-aware spills, Win64 callee-save cost, and 2-address SSE
//     overhead (`validate_loop_shape_tier2`).
//
// `select_best_paired_shape` breaks ties deterministically by
// `(quarter_cycles_per_iteration, spill_count, encoded_bytes, expansion, ordinal)`
// and requires at least 5% predicted gain to prefer a wider expansion over the
// narrow 128-bit baseline.

use crate::access_footprint::{AccessFootprint, AffineByteOffset};
use crate::loop_optimization::cost::{LoopCandidateEvaluation, LoopDemand, LoopShape};
use crate::loop_optimization::legality::{
    LoopLegalityTarget, LoopRegisterConstraints, Tier2LegalityStatus, Tier2LegalityVerdict,
    validate_loop_shape_tier2,
};
use crate::simd_cost::SimdProfile;

/// Minimum predicted gain (5%) required to prefer a wider `LoopShape` over
/// the narrow 128-bit baseline (`128 × 1`).
const MIN_WIDENING_GAIN_NUMERATOR: u64 = 95;
const MIN_WIDENING_GAIN_DENOMINATOR: u64 = 100;

/// Memory topology for pairing two adjacent logical 128-bit iterations into
/// one 256-bit physical vector.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PairAccess {
    /// 1D contiguous 32-byte transfer (`vmovdqu ymm`).
    Contiguous32,
    /// 2D strided rows: low 128b at `r`, high 128b at `r + 1` (`vmovdqu xmm` + `vinserti128` / `vextracti128`).
    Independent16 { second_offset: AffineByteOffset },
    /// Loop-invariant / broadcast value shared across both paired iterations.
    Shared16,
}

/// Computation topology certifying lane-equivalence for 128-bit -> 256-bit pairing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PairComputation {
    /// Pure elementwise arithmetic/bitwise operation.
    Elementwise,
    /// In-lane 128-bit operation (`vpunpck*`, `vpackuswb`, `vpmaddwd`, `vpmulhrsw`, `vpshufb`, `vphaddw`).
    Independent128Lanes,
    /// In-lane widening (`u8x16 -> 2x i16x16` via `WidenLowInLanes` / `WidenHighInLanes`).
    WidenWithin128Lanes,
}

/// Classify a 16-byte `AccessFootprint` into its `PairAccess` topology for
/// pairing iterations `k` and `k + 1`. Refuses fail-closed (`None`) when the
/// access width is not 16 bytes or when a constant stride overlaps (`|stride| < 16`).
pub fn classify_pair_access(footprint: &AccessFootprint) -> Option<PairAccess> {
    if footprint.width != 16 {
        return None;
    }
    match (
        footprint.displacement.stride,
        footprint.displacement.symbolic_stride,
    ) {
        (Some(0), None) => Some(PairAccess::Shared16),
        (Some(16), None) => Some(PairAccess::Contiguous32),
        (Some(stride), None) => {
            if i128::from(stride).abs() < 16 {
                // Overlapping consecutive iterations: refuse fail-closed.
                return None;
            }
            let second_base = footprint.displacement.base_offset.checked_add(stride)?;
            Some(PairAccess::Independent16 {
                second_offset: AffineByteOffset::strided(second_base, stride),
            })
        }
        (None, Some(symbolic_stride)) => Some(PairAccess::Independent16 {
            second_offset: AffineByteOffset::symbolic(
                footprint.displacement.base_offset,
                symbolic_stride,
            ),
        }),
        (None, None) | (Some(_), Some(_)) => None,
    }
}

/// Per-logical-128-bit-iteration workload description for joint width/interleave
/// selection across `Contiguous32`, `Independent16`, and `Shared16` topologies.
#[derive(Debug, Clone, Copy)]
pub struct PairedLoopWorkload {
    /// Base Tier-1 demand for one logical 128-bit vector iteration.
    pub demand: LoopDemand,
    /// Disjoint YMM halves requiring one register insert/extract per ZMM.
    pub independent32_loads: u32,
    pub independent32_stores: u32,
    /// Indexed memory operands requiring an explicit address for base-only ZMM forms.
    pub indexed_addresses: u32,
    /// Number of `Independent16` strided 16-byte loads per logical iteration
    /// (each requires one `vinserti128 ymm, ymm, m128, 1` when paired to 256-bit).
    pub independent16_loads: u32,
    /// Number of `Independent16` strided 16-byte stores per logical iteration
    /// (each requires one `vextracti128 m128, ymm, 1` when paired to 256-bit).
    pub independent16_stores: u32,
    /// Number of `Shared16` broadcasts per logical iteration.
    pub shared16_broadcasts: u32,
    /// Number of in-lane shuffle/permute operations per logical iteration.
    pub in_lane_shuffles: u32,
    /// Number of cross-lane permute operations required per paired 256-bit vector
    /// (zero for `Elementwise`, `Independent128Lanes`, and `WidenWithin128Lanes`).
    pub cross_lane_permutes: u32,
    /// Estimated encoded machine-code bytes for one narrow 128-bit iteration body.
    pub encoded_bytes_per_iteration: u32,
}

/// Joint Tier-1 + pairing + shuffle + frontend + Tier-2 evaluation for one `LoopShape`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct JointShapeEvaluation {
    pub shape: LoopShape,
    pub tier1: LoopCandidateEvaluation,
    pub tier2: Tier2LegalityVerdict,
    /// Extra quarter-cycles for 2D strided lane insert/extract and cross-lane permutes.
    pub pairing_overhead_quarter_cycles: u32,
    /// Quarter-cycles of shuffle/permute port pressure across the group.
    pub shuffle_pressure_quarter_cycles: u32,
    /// Quarter-cycle penalty for exceeding the target's front-end op-cache or byte budget.
    pub frontend_penalty_quarter_cycles: u32,
    /// Estimated encoded loop-body bytes for this candidate.
    pub encoded_bytes: u32,
    pub decoded_ops: u32,
    /// Total group quarter-cycles combining bottleneck, pairing, frontend, and Tier-2 penalties.
    pub total_quarter_cycles: u32,
}

impl JointShapeEvaluation {
    /// Normalized quarter-cycles per logical 128-bit iteration (scaled by 100 for exact comparison).
    pub const fn normalized_cycles_x100(self) -> u64 {
        let iterations = self.shape.iterations_per_group();
        let divisor = if iterations == 0 {
            1u64
        } else {
            iterations as u64
        };
        (self.total_quarter_cycles as u64)
            .saturating_mul(100)
            .div_ceil(divisor)
    }

    pub const fn is_admissible(self) -> bool {
        matches!(
            self.tier2.status,
            Tier2LegalityStatus::Feasible | Tier2LegalityStatus::SpillsRequired
        )
    }
}

/// Price one candidate `LoopShape` using Tier-1 port/recurrence demand,
/// `SimdProfile` lane insert/extract/shuffle/frontend budgets, and Tier-2
/// constraint-aware register legality.
pub fn evaluate_paired_shape(
    workload: &PairedLoopWorkload,
    target: &LoopLegalityTarget,
    profile: &SimdProfile,
    constraints: &LoopRegisterConstraints,
    shape: LoopShape,
) -> JointShapeEvaluation {
    let streams = shape.interleave.max(1);
    let zmm = shape.iterations_per_vector == 4;
    let paired = shape.iterations_per_vector > 1;
    let parts = shape.execution_parts(target.zmm_execution);
    let zmm_streams = if zmm { streams } else { 0 };
    let addresses = workload.indexed_addresses.saturating_mul(zmm_streams);
    let mut constraints = *constraints;
    constraints.body_peak_gprs = constraints
        .body_peak_gprs
        .saturating_add(u16::from(addresses > 0));
    let tier2 = validate_loop_shape_tier2(target, profile, &constraints, shape);
    let tier1_budget = crate::simd_cost::RegisterBudget {
        gpr: tier2.available_gprs,
        vector: tier2.available_vectors,
        ..profile.loop_registers(workload.demand.wide || paired)
    };
    let tier1 = workload.demand.evaluate_with_execution(
        shape,
        target.zmm_execution,
        addresses,
        tier1_budget,
    );

    // Four independent rows form two YMM pairs, then one vinserti64x4
    // (or vextracti64x4). Contiguous 64-byte transfers need neither step.
    let pairs = if paired {
        streams.saturating_add(zmm_streams)
    } else {
        0
    };
    let pack_ops = workload.independent16_loads.saturating_mul(pairs);
    let unpack_ops = workload.independent16_stores.saturating_mul(pairs);
    let inserts = workload
        .independent16_loads
        .saturating_add(workload.independent32_loads)
        .saturating_mul(zmm_streams);
    let extracts = workload
        .independent16_stores
        .saturating_add(workload.independent32_stores)
        .saturating_mul(zmm_streams);
    let cross_permutes = workload.cross_lane_permutes.saturating_mul(pairs);

    let pairing_overhead_quarter_cycles = pack_ops
        .saturating_mul(u32::from(
            profile.lane_insert_mem.cycles_per_issue_quarter_cycles,
        ))
        .saturating_add(unpack_ops.saturating_mul(u32::from(
            profile.lane_extract_mem.cycles_per_issue_quarter_cycles,
        )))
        .saturating_add(inserts.saturating_mul(u32::from(
            profile.lane_insert_reg.cycles_per_issue_quarter_cycles,
        )))
        .saturating_add(extracts.saturating_mul(u32::from(
            profile.lane_extract_reg.cycles_per_issue_quarter_cycles,
        )))
        .saturating_add(cross_permutes.saturating_mul(u32::from(
            profile.permute_cross_lane.cycles_per_issue_quarter_cycles,
        )));

    let in_lane_shuffles = workload
        .in_lane_shuffles
        .saturating_mul(streams)
        .saturating_mul(parts);
    let mut shuffle_ports = crate::simd_cost::PortPressure::new();
    shuffle_ports.add_entry_repeated(
        profile.entry(selected_instructions::InstructionSchedulingClass::VecShuffleInLane),
        in_lane_shuffles,
    );
    shuffle_ports.add_entry_repeated(
        profile.entry(selected_instructions::InstructionSchedulingClass::VecLaneInsertReg),
        inserts,
    );
    shuffle_ports.add_entry_repeated(
        profile.entry(selected_instructions::InstructionSchedulingClass::VecLaneExtractReg),
        extracts,
    );
    shuffle_ports.add_entry_repeated(
        profile.entry(selected_instructions::InstructionSchedulingClass::VecLaneInsertMem),
        pack_ops,
    );
    shuffle_ports.add_entry_repeated(
        profile.entry(selected_instructions::InstructionSchedulingClass::VecLaneExtractMem),
        unpack_ops,
    );
    shuffle_ports.add_entry_repeated(
        profile.entry(selected_instructions::InstructionSchedulingClass::VecPermuteCrossLane),
        cross_permutes,
    );
    let shuffle_pressure_quarter_cycles = profile.port_issue_quarter_cycles(&shuffle_ports);

    // Each separated upper half also needs its own load/store.
    let extra_pairing_instructions = pack_ops
        .saturating_add(inserts.saturating_add(extracts).saturating_mul(2))
        .saturating_add(unpack_ops)
        .saturating_add(cross_permutes);
    let decoded_ops = tier1
        .score
        .instructions
        .saturating_add(extra_pairing_instructions);

    // Estimate encoded bytes: each physical stream replicates the base body bytes
    // (VEX 256-bit instructions average ~1 extra byte over 128-bit), plus ~6 bytes
    // per `vinserti128`/`vextracti128`/permute instruction.
    let base_stream_bytes = if paired {
        workload
            .encoded_bytes_per_iteration
            .saturating_add(workload.encoded_bytes_per_iteration / if zmm { 4 } else { 8 })
    } else {
        workload.encoded_bytes_per_iteration
    };
    let encoded_bytes = base_stream_bytes
        .saturating_mul(streams)
        .saturating_add(extra_pairing_instructions.saturating_mul(6))
        .saturating_add(addresses.saturating_mul(4));
    let frontend_penalty_quarter_cycles =
        profile.frontend_penalty_quarter_cycles(decoded_ops, encoded_bytes);

    // Avoid double-counting Tier-1 raw spill cycles when Tier-2 provides exact
    // constraint-aware spill + callee-save + 2-address penalties: subtract Tier-1's
    // flat spill estimate and apply Tier-2's exact penalty.

    let tier1_flat_spills_quarter_cycles = tier1_budget
        .spill_cycles(tier1.gpr_pressure, tier1.vector_pressure)
        .saturating_mul(4);
    let base_execution_quarter_cycles = tier1
        .score
        .quarter_cycles
        .saturating_sub(tier1_flat_spills_quarter_cycles)
        .max(shuffle_pressure_quarter_cycles);

    let total_quarter_cycles = base_execution_quarter_cycles
        .saturating_add(pairing_overhead_quarter_cycles)
        .saturating_add(frontend_penalty_quarter_cycles)
        .saturating_add(tier2.total_penalty_quarter_cycles);

    JointShapeEvaluation {
        shape,
        tier1,
        tier2,
        pairing_overhead_quarter_cycles,
        shuffle_pressure_quarter_cycles,
        frontend_penalty_quarter_cycles,
        encoded_bytes,
        decoded_ops,
        total_quarter_cycles,
    }
}

/// Select the best admissible `LoopShape` from `candidates` using deterministic
/// tie-breaking (`normalized_cycles -> spills -> dynamic ops with ZMM -> encoded_bytes -> expansion -> ordinal`)
/// and enforcing a minimum 5% predicted speedup before choosing a wider expansion
/// over the narrowest admissible candidate.
pub fn select_best_paired_shape(
    workload: &PairedLoopWorkload,
    target: &LoopLegalityTarget,
    profile: &SimdProfile,
    constraints: &LoopRegisterConstraints,
    candidates: &[LoopShape],
) -> Option<JointShapeEvaluation> {
    let evaluated: Vec<_> = candidates
        .iter()
        .map(|&shape| evaluate_paired_shape(workload, target, profile, constraints, shape))
        .collect();
    select_paired_evaluation(&evaluated)
}

/// Rank the same evaluations used for the candidate diagnostics.
pub fn select_paired_evaluation(
    evaluated: &[JointShapeEvaluation],
) -> Option<JointShapeEvaluation> {
    let admissible = evaluated
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, evaluation)| evaluation.is_admissible());
    let compare_ops = admissible
        .clone()
        .any(|(_, evaluation)| evaluation.shape.iterations_per_vector == 4);

    // Baseline is the smallest-expansion admissible candidate (preferring 128 × 1).
    let (baseline_ordinal, baseline) = admissible.clone().min_by_key(|&(ordinal, eval)| {
        (
            eval.shape.iterations_per_group(),
            eval.shape.iterations_per_vector,
            ordinal,
        )
    })?;

    let baseline_norm = baseline.normalized_cycles_x100();
    let mut best_ordinal = baseline_ordinal;
    let mut best = baseline;

    for (ordinal, candidate) in admissible {
        if ordinal == baseline_ordinal {
            continue;
        }
        let is_wider =
            candidate.shape.iterations_per_group() > baseline.shape.iterations_per_group();
        if is_wider {
            // Require >= 5% predicted speedup over narrow baseline to justify widening.
            let candidate_norm = candidate.normalized_cycles_x100();
            if candidate_norm.saturating_mul(MIN_WIDENING_GAIN_DENOMINATOR)
                > baseline_norm.saturating_mul(MIN_WIDENING_GAIN_NUMERATOR)
            {
                continue;
            }
        }
        if candidate_is_better(candidate, ordinal, best, best_ordinal, compare_ops) {
            best = candidate;
            best_ordinal = ordinal;
        }
    }

    Some(best)
}

fn candidate_is_better(
    candidate: JointShapeEvaluation,
    candidate_ordinal: usize,
    incumbent: JointShapeEvaluation,
    incumbent_ordinal: usize,
    compare_ops: bool,
) -> bool {
    // For equal throughput and spills, compare dynamic instructions over
    // equal work before static size when considering the new width.
    let equal_work_ops = |evaluation: JointShapeEvaluation, other: LoopShape| {
        if compare_ops {
            u64::from(evaluation.decoded_ops) * u64::from(other.iterations_per_group())
        } else {
            0
        }
    };
    let candidate_key = (
        candidate.normalized_cycles_x100(),
        candidate.tier2.total_spills(),
        equal_work_ops(candidate, incumbent.shape),
        candidate.encoded_bytes,
        candidate.shape.iterations_per_group(),
        candidate_ordinal,
    );
    let incumbent_key = (
        incumbent.normalized_cycles_x100(),
        incumbent.tier2.total_spills(),
        equal_work_ops(incumbent, candidate.shape),
        incumbent.encoded_bytes,
        incumbent.shape.iterations_per_group(),
        incumbent_ordinal,
    );
    candidate_key < incumbent_key
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::access_footprint::{AccessKind, StorageRootId, StorageVersionId};
    use selected_instructions::{SelectedInstructionId, VirtualRegisterId};
    use semantic_vocabulary::PlaceId;
    use target::NativeTarget;

    #[test]
    fn classify_pair_access_distinguishes_contiguous_strided_shared_and_refuses_overlap() {
        let root = StorageRootId::StructuralParameter(PlaceId::new(1).unwrap());
        let make = |displacement, width| AccessFootprint {
            instruction: SelectedInstructionId(1),
            root,
            storage_version: StorageVersionId(0),
            displacement,
            width,
            access: AccessKind::Read,
        };

        assert_eq!(
            classify_pair_access(&make(AffineByteOffset::invariant(0), 16)),
            Some(PairAccess::Shared16)
        );
        assert_eq!(
            classify_pair_access(&make(AffineByteOffset::strided(0, 16), 16)),
            Some(PairAccess::Contiguous32)
        );
        assert_eq!(
            classify_pair_access(&make(AffineByteOffset::strided(0, 1920), 16)),
            Some(PairAccess::Independent16 {
                second_offset: AffineByteOffset::strided(1920, 1920),
            })
        );
        assert_eq!(
            classify_pair_access(&make(
                AffineByteOffset::symbolic(32, VirtualRegisterId(7)),
                16
            )),
            Some(PairAccess::Independent16 {
                second_offset: AffineByteOffset::symbolic(32, VirtualRegisterId(7)),
            })
        );
        // Overlapping constant stride (8 < 16) and wrong width (8 != 16) refuse fail-closed.
        assert_eq!(
            classify_pair_access(&make(AffineByteOffset::strided(0, 8), 16)),
            None
        );
        assert_eq!(
            classify_pair_access(&make(AffineByteOffset::strided(0, 16), 8)),
            None
        );
    }

    #[test]
    fn compute_heavy_strided_fir_wins_with_independent16_avx2_while_simple_copy_stays_narrow() {
        let zen4_profile = &SimdProfile::X86_64_ZEN4;
        let zen4_target =
            LoopLegalityTarget::from_target_profile(NativeTarget::linux_x64(), zen4_profile, true);
        let candidates = [
            LoopShape::vector_group(1, 1, 1, false), // 128 x 1
            LoopShape::vector_group(2, 1, 1, false), // 256 x 1
        ];

        // 1. Compute-heavy 2D strided 6-tap FIR filter (e.g. H.264/HEVC MC):
        //    6 strided row loads, 1 strided store, 20 in-lane arithmetic ops (56 q4 cycles).
        //    Pairing two rows in YMM halves the 56 q4 compute bottleneck easily outweighing
        //    the 6 vinserti128 + 1 vextracti128 pack/unpack cost!
        let fir_workload = PairedLoopWorkload {
            demand: LoopDemand {
                x86: true,
                wide: false,
                profile: zen4_profile,
                loads: 6,
                half_loads: 0,
                quarter_loads: 0,
                shared_extensions: 0,
                reused_addresses: 0,
                arithmetic: 20,
                arithmetic_quarter_cycles: 56,
                reduction: None,
                invariant_vectors: 3,
                peak_vectors: 6,
                live_gprs: 5,
                register_cutoff: false,
            },
            independent32_loads: 0,
            independent32_stores: 0,
            indexed_addresses: 0,
            independent16_loads: 6,
            independent16_stores: 1,
            shared16_broadcasts: 3,
            in_lane_shuffles: 4,
            cross_lane_permutes: 0,
            encoded_bytes_per_iteration: 120,
        };
        let fir_constraints = LoopRegisterConstraints {
            live_through_gprs: 5,
            live_through_vectors: 3,
            body_peak_gprs: 1,
            body_peak_vectors: 6,
            ..LoopRegisterConstraints::default()
        };

        let fir_winner = select_best_paired_shape(
            &fir_workload,
            &zen4_target,
            zen4_profile,
            &fir_constraints,
            &candidates,
        )
        .expect("FIR selects a valid shape");
        assert_eq!(fir_winner.shape, LoopShape::vector_group(2, 1, 1, false));
        assert!(fir_winner.tier2.is_feasible());

        // 2. Simple 2D strided copy (1 strided load, 1 strided store, 0 arithmetic):
        //    vinserti128 + vextracti128 overhead makes 256 x 1 worse/no-gain vs 128 x 1,
        //    so the selector keeps the narrow 128 x 1 loop!
        let copy_workload = PairedLoopWorkload {
            demand: LoopDemand {
                x86: true,
                wide: false,
                profile: zen4_profile,
                loads: 1,
                half_loads: 0,
                quarter_loads: 0,
                shared_extensions: 0,
                reused_addresses: 0,
                arithmetic: 0,
                arithmetic_quarter_cycles: 0,
                reduction: None,
                invariant_vectors: 0,
                peak_vectors: 1,
                live_gprs: 4,
                register_cutoff: false,
            },
            independent32_loads: 0,
            independent32_stores: 0,
            indexed_addresses: 0,
            independent16_loads: 1,
            independent16_stores: 1,
            shared16_broadcasts: 0,
            in_lane_shuffles: 0,
            cross_lane_permutes: 0,
            encoded_bytes_per_iteration: 16,
        };
        let copy_constraints = LoopRegisterConstraints {
            live_through_gprs: 4,
            live_through_vectors: 0,
            body_peak_gprs: 1,
            body_peak_vectors: 1,
            ..LoopRegisterConstraints::default()
        };

        let copy_winner = select_best_paired_shape(
            &copy_workload,
            &zen4_target,
            zen4_profile,
            &copy_constraints,
            &candidates,
        )
        .expect("copy selects a valid shape");
        assert_eq!(copy_winner.shape, LoopShape::vector_group(1, 1, 1, false));
    }

    #[test]
    fn contiguous32_1d_loop_wins_with_zero_pairing_overhead() {
        let zen4_profile = &SimdProfile::X86_64_ZEN4;
        let zen4_target =
            LoopLegalityTarget::from_target_profile(NativeTarget::linux_x64(), zen4_profile, true);
        let workload = contiguous_workload();
        let constraints = LoopRegisterConstraints {
            live_through_gprs: 4,
            live_through_vectors: 1,
            body_peak_gprs: 1,
            body_peak_vectors: 3,
            ..LoopRegisterConstraints::default()
        };
        let candidates = [
            LoopShape::vector_group(1, 1, 1, false),
            LoopShape::vector_group(2, 1, 1, false),
        ];

        let winner = select_best_paired_shape(
            &workload,
            &zen4_target,
            zen4_profile,
            &constraints,
            &candidates,
        )
        .expect("contiguous 1D selects a shape");
        assert_eq!(winner.shape, LoopShape::vector_group(2, 1, 1, false));
        assert_eq!(winner.pairing_overhead_quarter_cycles, 0);
    }

    fn contiguous_workload() -> PairedLoopWorkload {
        let zen4_profile = &SimdProfile::X86_64_ZEN4;
        PairedLoopWorkload {
            demand: LoopDemand {
                x86: true,
                wide: false,
                profile: zen4_profile,
                loads: 2,
                half_loads: 0,
                quarter_loads: 0,
                shared_extensions: 0,
                reused_addresses: 0,
                arithmetic: 4,
                arithmetic_quarter_cycles: 12,
                reduction: None,
                invariant_vectors: 1,
                peak_vectors: 3,
                live_gprs: 4,
                register_cutoff: false,
            },
            independent32_loads: 0,
            independent32_stores: 0,
            indexed_addresses: 0,
            independent16_loads: 0,
            independent16_stores: 0,
            shared16_broadcasts: 1,
            in_lane_shuffles: 0,
            cross_lane_permutes: 0,
            encoded_bytes_per_iteration: 32,
        }
    }

    #[test]
    fn zmm_compares_equal_work_with_split_ports_and_distinct_register_budgets() {
        use crate::loop_optimization::cost::ZmmExecution;
        use target::{X86FeatureSet, X86TargetFeature};
        let profile = &SimdProfile::X86_64_ZEN4;
        let foundation = X86FeatureSet::from_feature(X86TargetFeature::Avx512f);
        let features = foundation.with(X86TargetFeature::Avx512bw);
        let baseline =
            LoopLegalityTarget::from_target_profile(NativeTarget::linux_x64(), profile, true);
        let proved = |features| {
            LoopLegalityTarget::test_x86(
                NativeTarget::linux_x64(),
                calling_conventions::CallingPolicy::SystemVAMD64,
                features,
                crate::loop_optimization::legality::LoopVectorBank::Baseline,
            )
        };
        let target = proved(features);
        let xmm = LoopShape::vector_group(1, 1, 1, false);
        let ymm = LoopShape::vector_group(2, 1, 1, false);
        let zmm = LoopShape::vector_group(4, 1, 1, false);
        let mut workload = contiguous_workload();
        assert!(workload.demand.select_best_candidate(&[zmm], 4).1.is_none());
        let mut constraints = LoopRegisterConstraints::default();
        let arm = LoopLegalityTarget::from_target_profile(
            NativeTarget::macos_arm64(),
            &SimdProfile::ARM64_NEOVERSE_V2,
            false,
        );
        for unavailable in [baseline, proved(foundation), arm] {
            assert!(
                select_best_paired_shape(&workload, &unavailable, profile, &constraints, &[zmm])
                    .is_none()
            );
        }
        let evaluate =
            |shape| evaluate_paired_shape(&workload, &target, profile, &constraints, shape);
        let wide = evaluate(zmm);
        assert_eq!(wide.tier2.available_vectors, 32);
        assert_eq!(wide.pairing_overhead_quarter_cycles, 0);
        assert_eq!(
            wide.total_quarter_cycles,
            2 * evaluate(ymm).total_quarter_cycles
        );
        assert_eq!(wide.decoded_ops, evaluate(ymm).decoded_ops);
        let mut native = target;
        native.zmm_execution = ZmmExecution::Native512;
        assert_eq!(
            evaluate_paired_shape(&workload, &native, profile, &constraints, zmm)
                .total_quarter_cycles,
            evaluate(ymm).total_quarter_cycles
        );
        let select = |workload: &PairedLoopWorkload, constraints: &LoopRegisterConstraints| {
            select_best_paired_shape(workload, &target, profile, constraints, &[xmm, ymm, zmm])
                .unwrap()
        };
        assert_eq!(select(&workload, &constraints).shape, zmm);
        constraints.body_peak_vectors = 20;
        workload.demand.peak_vectors = 20;
        assert!(
            validate_loop_shape_tier2(&target, profile, &constraints, ymm).estimated_vector_spills
                > 0
        );
        let winner = select(&workload, &constraints);
        assert_eq!(winner.shape, zmm);
        assert_eq!(winner.tier1.spill_count, 0);
        assert!(winner.tier2.is_feasible());
    }

    #[test]
    fn separated_halves_and_strided_rows_pay_for_every_join_and_split() {
        use target::{X86FeatureSet, X86TargetFeature};
        let profile = &SimdProfile::X86_64_ZEN4;
        let target = LoopLegalityTarget::test_x86(
            NativeTarget::linux_x64(),
            calling_conventions::CallingPolicy::SystemVAMD64,
            X86FeatureSet::from_feature(X86TargetFeature::Avx512bw),
            crate::loop_optimization::legality::LoopVectorBank::Baseline,
        );
        let constraints = LoopRegisterConstraints::default();
        let zmm = LoopShape::vector_group(4, 1, 1, false);
        let halves = PairedLoopWorkload {
            independent32_loads: 1,
            independent32_stores: 1,
            ..contiguous_workload()
        };
        let rows = PairedLoopWorkload {
            independent16_loads: 1,
            independent16_stores: 1,
            ..contiguous_workload()
        };
        let cost = |workload| {
            evaluate_paired_shape(workload, &target, profile, &constraints, zmm)
                .pairing_overhead_quarter_cycles
        };
        assert_eq!(
            cost(&halves),
            u32::from(
                profile.lane_insert_reg.cycles_per_issue_quarter_cycles
                    + profile.lane_extract_reg.cycles_per_issue_quarter_cycles
            )
        );
        assert_eq!(
            cost(&rows),
            cost(&halves)
                + 2 * u32::from(
                    profile.lane_insert_mem.cycles_per_issue_quarter_cycles
                        + profile.lane_extract_mem.cycles_per_issue_quarter_cycles
                )
        );
        for workload in [halves, rows] {
            let winner = select_best_paired_shape(
                &workload,
                &target,
                profile,
                &constraints,
                &[
                    LoopShape::unroll(1, false),
                    LoopShape::vector_group(2, 1, 1, false),
                    zmm,
                ],
            )
            .unwrap();
            assert!(winner.shape.iterations_per_vector <= 2);
        }
    }
}
