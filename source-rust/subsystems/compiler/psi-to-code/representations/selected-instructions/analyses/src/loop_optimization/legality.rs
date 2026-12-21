// Tier-2 constraint-aware register-allocation feasibility validator for
// target-adaptive loop optimization (`LoopShape` candidates).
//
// Mechanism:
// Tier-1 cost evaluation (`cost::LoopDemand`) counts raw GPR and vector
// pressure against flat bank budgets. Before committing a widened or
// interleaved `LoopShape`, Tier-2 refines feasibility using the exact
// pre-allocation constraint model from `admission::allocation_legality`
// (`FunctionAllocationLegality`, `VirtualLegalitySpan`,
// `ValidatedPhysicalRegisterModel`, `ValidatedRegisterReservationProfile`):
//   1. Shared XMM/YMM bank aliasing: physical vector capacity is counted in
//      distinct unreserved `RegisterUnitId`s, so 128-bit XMM and 256-bit YMM
//      views share one physical bank on x86-64 rather than double-counting.
//   2. Destructive 2-address legacy SSE vs 3-operand VEX/NEON: non-destructive
//      binary vector ops require an extra live copy/scratch register on legacy
//      x86-64 SSE, but zero extra registers when VEX/AVX2 or NEON is active.
//   3. Win64 nonvolatile XMM6-XMM15 incremental callee-save cost: using more
//      than 6 vector registers under Microsoft x64 charges explicit prologue and
//      epilogue save/restore cycles per additional nonvolatile vector register.
//   4. Constrained candidate-view competition, early clobbers, live-through
//      pointers/broadcasts, and backedge transport copies: any candidate pool
//      smaller than simultaneous constrained demand fails closed with
//      `Tier2LegalityStatus::InfeasibleConstrainedPool`.
//
// Scope boundary:
// This module computes deterministic feasibility and spill/callee-save
// verdicts for candidate `LoopShape`s. It does not mutate `SelectedFunction`
// CFGs or run full graph-coloring register allocation.

use crate::loop_optimization::cost::{LoopShape, ZmmExecution};
use crate::simd_cost::SimdProfile;
use calling_conventions::CallingPolicy;
use register_homes::FunctionAllocationLegality;
use register_model::{
    RegisterClassId, RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};
use selected_instructions::{SelectedBlockId, SelectedInstruction, SelectedInstructionKind};
use target::{Architecture, NativeTarget, X86FeatureSet, X86TargetFeature};

/// High short views require EVEX encodings at every occurrence. ZMM-only
/// pressure can use the high bank with AVX-512F alone.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum LoopVectorBank {
    #[default]
    Baseline,
    ShortEvex,
    Zmm,
}

impl LoopVectorBank {
    /// Count unreserved units once across aliasing register views.
    pub fn capacities(
        self,
        physical: &ValidatedPhysicalRegisterModel,
        reservations: &ValidatedRegisterReservationProfile,
    ) -> (u16, u16) {
        let reserved = reservations.reserved_units();
        let mut gpr_units: Vec<RegisterUnitId> = Vec::new();
        let mut vector_units: Vec<RegisterUnitId> = Vec::new();

        for view in &physical.model().views {
            if !view.allocatable || view.units.is_empty() {
                continue;
            }
            if view
                .units
                .iter()
                .any(|unit| reserved.binary_search(unit).is_ok())
            {
                continue;
            }
            if self != LoopVectorBank::ShortEvex
                && target_x86_64::X86VectorBank::requires_vl(physical, view.id)
            {
                continue;
            }
            let primary_unit = view.units[0];
            if view_is_vector(physical, view.class, view.bits)
                || (self == LoopVectorBank::Zmm
                    && target_x86_64::X86VectorBank::Zmm
                        .encoding(physical, view.id)
                        .is_some())
            {
                if !vector_units.contains(&primary_unit) {
                    vector_units.push(primary_unit);
                }
            } else if view_is_gpr(physical, view.class, view.bits)
                && !gpr_units.contains(&primary_unit)
            {
                gpr_units.push(primary_unit);
            }
        }

        let allocatable_gpr_units = u16::try_from(gpr_units.len()).unwrap_or(u16::MAX);
        let allocatable_vector_units = u16::try_from(vector_units.len()).unwrap_or(u16::MAX);
        (allocatable_gpr_units, allocatable_vector_units)
    }

    pub fn for_short_forms(
        features: X86FeatureSet,
        forms: impl Iterator<Item = SelectedInstructionKind>,
    ) -> Self {
        let mut forms = forms.peekable();
        if forms.peek().is_some()
            && forms
                .all(|kind| crate::allocation_legality::compute::supports_evex_vl(features, kind))
        {
            Self::ShortEvex
        } else {
            Self::Baseline
        }
    }

    /// Use the expanded bank only when every vector operand can use it.
    /// The preheader must also support each form that motion could place there.
    pub fn for_loop<'instruction>(
        features: X86FeatureSet,
        instructions: impl Iterator<Item = &'instruction SelectedInstruction>,
        short_classes: &[Option<RegisterClassId>],
        zmm_class: Option<RegisterClassId>,
        eligible_short: &[bool],
    ) -> Self {
        if !features.contains(X86TargetFeature::Avx512f) {
            return Self::Baseline;
        }
        let mut bank = Self::Baseline;
        for instruction in instructions {
            for operand in &instruction.operands {
                if short_classes.contains(&Some(operand.class)) {
                    if eligible_short.get(operand.virtual_register.0 as usize) != Some(&true)
                        || !crate::allocation_legality::compute::supports_evex_vl(
                            features,
                            instruction.kind,
                        )
                    {
                        return Self::Baseline;
                    }
                    bank = Self::ShortEvex;
                } else if Some(operand.class) == zmm_class {
                    if operand.fixed_view.is_some() {
                        return Self::Baseline;
                    }
                    if bank == Self::Baseline {
                        bank = Self::for_zmm(features);
                    }
                }
            }
        }
        bank
    }

    pub fn for_zmm(features: X86FeatureSet) -> Self {
        if features.contains(X86TargetFeature::Avx512f) {
            Self::Zmm
        } else {
            Self::Baseline
        }
    }
}

/// Default Win64 incremental save+restore cost per nonvolatile XMM6-XMM15
/// register (16-byte aligned store in prologue + reload in epilogue = 4 cycles
/// = 16 quarter-cycles).
const WIN64_NONVOLATILE_VECTOR_SAVE_COST_Q4: u32 = 16;

/// Default AArch64 incremental save+restore cost per callee-saved D8-D15
/// register (8-byte store/reload pair = 3 cycles = 12 quarter-cycles).
const AARCH64_NONVOLATILE_VECTOR_SAVE_COST_Q4: u32 = 12;

/// Target and ABI register-bank capabilities for Tier-2 loop legality checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LoopLegalityTarget {
    // Short EVEX views and AVX-512F alone do not certify byte/word widening.
    zmm_units: Option<u16>,
    pub zmm_execution: ZmmExecution,
    pub target: NativeTarget,
    /// True under Microsoft x64 preservation, where only `XMM0-XMM5` are volatile and
    /// `XMM6-XMM15` require 16-byte callee-save/restore.
    pub is_win64_abi: bool,
    /// True on x86-64 when VEX 3-operand encoding (AVX/AVX2) is unavailable,
    /// so binary vector ops use destructive 2-address legacy SSE encoding.
    pub uses_destructive_two_address_sse: bool,
    /// Distinct unreserved allocatable GPR architectural units.
    pub allocatable_gpr_units: u16,
    /// Distinct unreserved allocatable vector architectural units (deduplicated
    /// across aliasing 128-bit XMM and 256-bit YMM views).
    pub allocatable_vector_units: u16,
    /// Number of volatile (caller-saved) vector units that need no prologue save.
    pub volatile_vector_units: u16,
    /// Incremental prologue+epilogue save/restore cost in quarter-cycles per
    /// nonvolatile vector register used beyond `volatile_vector_units`.
    pub callee_save_vector_cost_q4: u32,
}

impl LoopLegalityTarget {
    /// Preserve the short-form bank for narrower alternatives in the same search.
    pub fn with_zmm_widening(
        mut self,
        features: X86FeatureSet,
        physical: &ValidatedPhysicalRegisterModel,
        reservations: &ValidatedRegisterReservationProfile,
    ) -> Self {
        let bank = LoopVectorBank::for_zmm(features);
        self.zmm_units = (self.target.architecture == Architecture::X86_64
            && bank == LoopVectorBank::Zmm
            && features.contains(X86TargetFeature::Avx512bw))
        .then(|| bank.capacities(physical, reservations).1)
        .filter(|&units| units > 0);
        self
    }

    pub fn supports_zmm_widening(&self) -> bool {
        self.zmm_units.is_some() && self.target.architecture == Architecture::X86_64
    }

    /// Derive exact target bank capacities from a validated physical register
    /// model and active reservation profile, deduplicating overlapping XMM/YMM
    /// views by their underlying `RegisterUnitId`.
    pub fn from_register_environment(
        target: NativeTarget,
        physical: &ValidatedPhysicalRegisterModel,
        reservations: &ValidatedRegisterReservationProfile,
        has_vex_three_operand: bool,
        policy: CallingPolicy,
        bank: LoopVectorBank,
    ) -> Self {
        let (allocatable_gpr_units, allocatable_vector_units) =
            bank.capacities(physical, reservations);
        let is_win64_abi =
            target.architecture == Architecture::X86_64 && policy == CallingPolicy::MicrosoftX64;
        let uses_destructive_two_address_sse =
            target.architecture == Architecture::X86_64 && !has_vex_three_operand;
        let (volatile_vector_units, callee_save_vector_cost_q4) =
            abi_vector_volatility(target, is_win64_abi, allocatable_vector_units);

        Self {
            zmm_units: None,
            zmm_execution: ZmmExecution::Split256,
            target,
            is_win64_abi,
            uses_destructive_two_address_sse,
            allocatable_gpr_units,
            allocatable_vector_units,
            volatile_vector_units,
            callee_save_vector_cost_q4,
        }
    }

    /// Construct a target legality profile directly from `NativeTarget` and
    /// `SimdProfile` when a full `ValidatedPhysicalRegisterModel` is not needed.
    pub const fn from_target_profile(
        target: NativeTarget,
        profile: &SimdProfile,
        has_vex_three_operand: bool,
    ) -> Self {
        let is_win64_abi = matches!(
            CallingPolicy::native_for_target(target),
            CallingPolicy::MicrosoftX64
        );
        let uses_destructive_two_address_sse =
            matches!(target.architecture, Architecture::X86_64) && !has_vex_three_operand;
        let allocatable_gpr_units = profile.registers.gpr;
        let allocatable_vector_units = profile.registers.vector;
        let (volatile_vector_units, callee_save_vector_cost_q4) =
            abi_vector_volatility(target, is_win64_abi, allocatable_vector_units);

        Self {
            zmm_units: None,
            zmm_execution: ZmmExecution::Split256,
            target,
            is_win64_abi,
            uses_destructive_two_address_sse,
            allocatable_gpr_units,
            allocatable_vector_units,
            volatile_vector_units,
            callee_save_vector_cost_q4,
        }
    }
}

const fn abi_vector_volatility(
    target: NativeTarget,
    is_win64_abi: bool,
    allocatable_vectors: u16,
) -> (u16, u32) {
    match (target.architecture, is_win64_abi) {
        // Win64 ABI: XMM0-XMM5 volatile (6), XMM6-XMM15 nonvolatile (10).
        (Architecture::X86_64, true) => {
            let volatile = if allocatable_vectors < 6 {
                allocatable_vectors
            } else {
                6
            };
            (volatile, WIN64_NONVOLATILE_VECTOR_SAVE_COST_Q4)
        }
        // System V AMD64 ABI: all vector registers are caller-saved (volatile).
        (Architecture::X86_64, _) => (allocatable_vectors, 0),
        // AAPCS64 / Darwin ARM64: V0-V7 and V16-V31 are volatile (24); V8-V15 low 64b nonvolatile.
        (Architecture::Aarch64, _) => {
            let volatile = if allocatable_vectors < 24 {
                allocatable_vectors
            } else {
                24
            };
            (volatile, AARCH64_NONVOLATILE_VECTOR_SAVE_COST_Q4)
        }
        // Other targets: assume all allocatable vector registers are volatile.
        (
            Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha,
            _,
        ) => (allocatable_vectors, 0),
    }
}

/// Per-loop register pressure and allocation-constraint summary consumed by
/// Tier-2 legality validation.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LoopRegisterConstraints {
    /// Pointers, strides, and trip limits live across the entire loop.
    pub live_through_gprs: u16,
    /// Hoisted broadcasts and invariant vector constants live across the loop.
    pub live_through_vectors: u16,
    /// Peak simultaneous GPR temporaries within one logical iteration.
    pub body_peak_gprs: u16,
    /// Peak simultaneous vector temporaries within one logical iteration.
    pub body_peak_vectors: u16,
    /// Extra simultaneous GPR demand caused by early-clobber definitions.
    pub early_clobber_gprs: u16,
    /// Extra simultaneous vector demand caused by early-clobber definitions.
    pub early_clobber_vectors: u16,
    /// Number of GPR virtual registers restricted to a strict subset of the bank.
    pub constrained_gpr_vregs: u16,
    /// Smallest distinct candidate-unit pool among constrained GPR spans (0 if unconstrained).
    pub min_gpr_candidate_pool: u16,
    /// Number of vector virtual registers per stream restricted to a strict subset of the bank.
    pub constrained_vector_vregs: u16,
    /// Smallest distinct candidate-unit pool among constrained vector spans (0 if unconstrained).
    pub min_vector_candidate_pool: u16,
    /// Parallel-copy cycles on the latch -> header backedge needing a swap scratch.
    pub backedge_transport_copies: u16,
    /// Non-destructive binary vector ops that need a copy under 2-address legacy SSE.
    pub two_address_tied_vector_ops: u16,
    /// True when the loop carries a vector reduction accumulator.
    pub has_reduction: bool,
    /// True if `FunctionAllocationLegality` already reported an empty candidate span.
    pub has_empty_candidate_span: bool,
}

/// Feasibility classification returned by Tier-2 constraint-aware validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tier2LegalityStatus {
    /// The target lacks a proof for this physical vector width.
    UnsupportedWidth,
    /// Fits within unreserved physical banks and all constrained candidate pools with zero spills.
    Feasible,
    /// Exceeds physical GPR or vector bank capacity and would require steady-state loop spills.
    SpillsRequired,
    /// Violates a constrained candidate-view pool (or has an empty candidate span); fail closed.
    InfeasibleConstrainedPool,
}

/// Complete Tier-2 constraint-aware legality verdict for one candidate `LoopShape`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Tier2LegalityVerdict {
    pub shape: LoopShape,
    pub status: Tier2LegalityStatus,
    pub required_gprs: u16,
    pub available_gprs: u16,
    pub required_vectors: u16,
    pub available_vectors: u16,
    pub estimated_gpr_spills: u16,
    pub estimated_vector_spills: u16,
    pub extra_callee_save_vectors: u16,
    pub callee_save_cost_q4: u32,
    pub two_address_copy_overhead: u16,
    pub total_penalty_q4: u32,
}

impl Tier2LegalityVerdict {
    pub const fn is_feasible(self) -> bool {
        matches!(self.status, Tier2LegalityStatus::Feasible)
    }

    pub const fn total_spills(self) -> u16 {
        self.estimated_gpr_spills
            .saturating_add(self.estimated_vector_spills)
    }
}

/// Extract `LoopRegisterConstraints` directly from a function's validated
/// `FunctionAllocationLegality` over `loop_blocks`.
pub fn extract_loop_register_constraints(
    legality: &FunctionAllocationLegality,
    loop_blocks: &[SelectedBlockId],
    physical: &ValidatedPhysicalRegisterModel,
    reservations: &ValidatedRegisterReservationProfile,
    backedge_transport_copies: u16,
    two_address_tied_vector_ops: u16,
    has_reduction: bool,
) -> LoopRegisterConstraints {
    let target_caps = LoopLegalityTarget::from_register_environment(
        reservations.target(),
        physical,
        reservations,
        true,
        CallingPolicy::native_for_target(reservations.target()),
        LoopVectorBank::Baseline,
    );
    let mut constraints = LoopRegisterConstraints {
        backedge_transport_copies,
        two_address_tied_vector_ops,
        has_reduction,
        ..LoopRegisterConstraints::default()
    };

    for vreg_legality in &legality.virtual_registers {
        let mut touched_blocks: Vec<SelectedBlockId> = Vec::new();
        let mut min_span_units = u16::MAX;
        let mut any_loop_span = false;

        for span in &vreg_legality.spans {
            if !loop_blocks.contains(&span.block) {
                continue;
            }
            any_loop_span = true;
            if !touched_blocks.contains(&span.block) {
                touched_blocks.push(span.block);
            }
            let distinct_units = count_distinct_candidate_units(physical, &span.candidates);
            if distinct_units == 0 {
                constraints.has_empty_candidate_span = true;
            }
            min_span_units = min_span_units.min(distinct_units);
        }

        if !any_loop_span {
            continue;
        }

        let class_is_vector = class_is_vector_bank(physical, vreg_legality.class);
        let is_live_through = !loop_blocks.is_empty() && touched_blocks.len() == loop_blocks.len();
        let has_early_clobber = vreg_legality
            .early_clobber_points
            .iter()
            .any(|point| loop_blocks.contains(&point.block));

        if class_is_vector {
            if is_live_through {
                constraints.live_through_vectors =
                    constraints.live_through_vectors.saturating_add(1);
            } else {
                constraints.body_peak_vectors = constraints.body_peak_vectors.saturating_add(1);
            }
            if has_early_clobber {
                constraints.early_clobber_vectors =
                    constraints.early_clobber_vectors.saturating_add(1);
            }
            if min_span_units < target_caps.allocatable_vector_units {
                constraints.constrained_vector_vregs =
                    constraints.constrained_vector_vregs.saturating_add(1);
                constraints.min_vector_candidate_pool =
                    if constraints.min_vector_candidate_pool == 0 {
                        min_span_units
                    } else {
                        constraints.min_vector_candidate_pool.min(min_span_units)
                    };
            }
        } else {
            if is_live_through {
                constraints.live_through_gprs = constraints.live_through_gprs.saturating_add(1);
            } else {
                constraints.body_peak_gprs = constraints.body_peak_gprs.saturating_add(1);
            }
            if has_early_clobber {
                constraints.early_clobber_gprs = constraints.early_clobber_gprs.saturating_add(1);
            }
            if min_span_units < target_caps.allocatable_gpr_units {
                constraints.constrained_gpr_vregs =
                    constraints.constrained_gpr_vregs.saturating_add(1);
                constraints.min_gpr_candidate_pool = if constraints.min_gpr_candidate_pool == 0 {
                    min_span_units
                } else {
                    constraints.min_gpr_candidate_pool.min(min_span_units)
                };
            }
        }
    }

    constraints
}

/// Evaluate Tier-2 constraint-aware register legality for one candidate `LoopShape`.
pub fn validate_loop_shape_tier2(
    target: &LoopLegalityTarget,
    profile: &SimdProfile,
    constraints: &LoopRegisterConstraints,
    shape: LoopShape,
) -> Tier2LegalityVerdict {
    let interleave = u16::try_from(shape.interleave.max(1)).unwrap_or(u16::MAX);
    let effective_wide = shape.iterations_per_vector > 1;
    let is_x86 = target.target.architecture == Architecture::X86_64;

    // GPR pressure: live-through pointers/bounds + per-loop body GPRs + early clobbers
    // + backedge swap scratch + AArch64 unrolled address scratch.
    let unroll_gpr_scratch = u16::from(interleave > 1 && !is_x86);
    let backedge_gpr_scratch = u16::from(constraints.backedge_transport_copies > 0);
    let required_gprs = constraints
        .live_through_gprs
        .saturating_add(constraints.body_peak_gprs)
        .saturating_add(constraints.early_clobber_gprs)
        .saturating_add(backedge_gpr_scratch)
        .saturating_add(unroll_gpr_scratch);

    // Vector pressure: live-through broadcasts + interleaved body temporaries
    // + reduction accumulators + early clobbers + legacy 2-address SSE copy temp.
    // XMM and YMM share the exact same `available_vectors` physical bank.
    let reduction_accumulators = if constraints.has_reduction {
        u16::try_from(shape.accumulators.max(1)).unwrap_or(u16::MAX)
    } else {
        0
    };
    let two_address_copy_overhead = if target.uses_destructive_two_address_sse {
        constraints
            .two_address_tied_vector_ops
            .saturating_mul(interleave)
    } else {
        0
    };
    let two_address_extra_vector = u16::from(two_address_copy_overhead > 0);
    let required_vectors = constraints
        .live_through_vectors
        .saturating_add(constraints.body_peak_vectors.saturating_mul(interleave))
        .saturating_add(reduction_accumulators)
        .saturating_add(constraints.early_clobber_vectors)
        .saturating_add(two_address_extra_vector);

    let available_gprs = target.allocatable_gpr_units;
    let zmm = shape.iterations_per_vector == 4;
    let available_vectors = if zmm {
        target.zmm_units.unwrap_or(0)
    } else {
        target.allocatable_vector_units
    };
    let supported = match shape.iterations_per_vector {
        1 | 2 => true,
        4 => target.supports_zmm_widening() && !shape.paired_transfers,
        _ => false,
    };

    let bank_gpr_spills = required_gprs.saturating_sub(available_gprs);
    let bank_vector_spills = required_vectors.saturating_sub(available_vectors);

    // Constrained-view competition: if simultaneous constrained vregs exceed the
    // narrowest candidate pool, register allocation cannot place them without spilling/splitting.
    let gpr_pool_deficit = if constraints.min_gpr_candidate_pool > 0 {
        constraints
            .constrained_gpr_vregs
            .saturating_sub(constraints.min_gpr_candidate_pool)
    } else {
        0
    };
    let vector_pool_demand = constraints
        .constrained_vector_vregs
        .saturating_mul(interleave);
    let vector_pool_deficit = if constraints.min_vector_candidate_pool > 0 {
        vector_pool_demand.saturating_sub(constraints.min_vector_candidate_pool)
    } else {
        0
    };
    let pool_infeasible =
        constraints.has_empty_candidate_span || gpr_pool_deficit > 0 || vector_pool_deficit > 0;

    let estimated_gpr_spills = bank_gpr_spills.max(gpr_pool_deficit);
    let estimated_vector_spills = bank_vector_spills.max(vector_pool_deficit);

    // Charge incremental callee-save cost for nonvolatile vectors (e.g. Win64 XMM6-XMM15).
    let active_vectors_in_bank = required_vectors.min(available_vectors);
    // High ZMM16..31 are volatile even under the Microsoft ABI.
    let volatile = if zmm {
        available_vectors.saturating_sub(if target.is_win64_abi { 10 } else { 0 })
    } else {
        target.volatile_vector_units
    };
    let extra_callee_save_vectors = active_vectors_in_bank.saturating_sub(volatile);
    let callee_save_cost_q4 =
        u32::from(extra_callee_save_vectors).saturating_mul(target.callee_save_vector_cost_q4);

    let loop_budget = profile.loop_registers(effective_wide);
    let spill_cycles_q4 = u32::from(estimated_gpr_spills)
        .saturating_mul(loop_budget.gpr_spill_cycles)
        .saturating_add(
            u32::from(estimated_vector_spills).saturating_mul(loop_budget.vector_spill_cycles),
        )
        .saturating_mul(4);
    let two_address_copy_q4 = u32::from(two_address_copy_overhead)
        .saturating_mul(u32::from(profile.copy.recip_throughput_q4));
    let total_penalty_q4 = spill_cycles_q4
        .saturating_add(callee_save_cost_q4)
        .saturating_add(two_address_copy_q4);

    let status = if !supported {
        Tier2LegalityStatus::UnsupportedWidth
    } else if pool_infeasible {
        Tier2LegalityStatus::InfeasibleConstrainedPool
    } else if estimated_gpr_spills > 0 || estimated_vector_spills > 0 {
        Tier2LegalityStatus::SpillsRequired
    } else {
        Tier2LegalityStatus::Feasible
    };

    Tier2LegalityVerdict {
        shape,
        status,
        required_gprs,
        available_gprs,
        required_vectors,
        available_vectors,
        estimated_gpr_spills,
        estimated_vector_spills,
        extra_callee_save_vectors,
        callee_save_cost_q4,
        two_address_copy_overhead,
        total_penalty_q4,
    }
}

fn count_distinct_candidate_units(
    physical: &ValidatedPhysicalRegisterModel,
    candidates: &[RegisterViewId],
) -> u16 {
    let mut distinct_units: Vec<RegisterUnitId> = Vec::with_capacity(candidates.len());
    for &view_id in candidates {
        if let Some(view) = physical
            .model()
            .views
            .iter()
            .find(|candidate| candidate.id == view_id)
            && let Some(&primary_unit) = view.units.first()
            && !distinct_units.contains(&primary_unit)
        {
            distinct_units.push(primary_unit);
        }
    }
    u16::try_from(distinct_units.len()).unwrap_or(u16::MAX)
}

fn view_is_vector(
    physical: &ValidatedPhysicalRegisterModel,
    class_id: RegisterClassId,
    bits: u16,
) -> bool {
    // 128-bit and 256-bit SIMD views (XMM/YMM on x86-64, Q/V on AArch64) share
    // the baseline bank. ZMM views require a separate AVX-512F proof.
    if bits > 256 {
        return false;
    }
    if bits >= 128 {
        return class_is_vector_bank(physical, class_id);
    }
    false
}

fn view_is_gpr(
    physical: &ValidatedPhysicalRegisterModel,
    class_id: RegisterClassId,
    bits: u16,
) -> bool {
    if bits == 0 || bits > 64 || class_is_vector_bank(physical, class_id) {
        return false;
    }
    let Some(class) = physical
        .model()
        .classes
        .iter()
        .find(|candidate| candidate.id == class_id)
    else {
        return false;
    };
    let lower = class.name.to_ascii_lowercase();
    !lower.contains("flag")
        && !lower.contains("status")
        && !lower.contains("predicate")
        && !lower.contains("control")
        && !lower.contains("instruction_pointer")
}

fn class_is_vector_bank(
    physical: &ValidatedPhysicalRegisterModel,
    class_id: RegisterClassId,
) -> bool {
    let Some(class) = physical
        .model()
        .classes
        .iter()
        .find(|candidate| candidate.id == class_id)
    else {
        return false;
    };
    let lower = class.name.to_ascii_lowercase();
    if lower.contains("control") || lower.contains("status") || lower.contains("flag") {
        return false;
    }
    lower.contains("vector")
        || lower.contains("vec")
        || lower.contains("simd")
        || lower.contains("xmm")
        || lower.contains("ymm")
        || lower.contains("float")
        || lower.contains("fp")
        || lower.contains("neon")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simd_cost::SimdProfile;
    use register_homes::{
        VirtualEarlyClobberPointLegality, VirtualLegalitySpan, VirtualRegisterAllocationLegality,
    };
    use selected_instructions::{
        LiveRangePoint, LivenessPosition, SelectedInstructionId, VirtualRegisterId,
    };
    use semantic_vocabulary::MachineId;
    use std::sync::Arc;

    #[test]
    fn zen4_rejects_high_interleave_spills_while_apple_m4_accepts_same_loop() {
        let constraints = LoopRegisterConstraints {
            live_through_gprs: 5,
            live_through_vectors: 3,
            body_peak_gprs: 2,
            body_peak_vectors: 4,
            early_clobber_gprs: 0,
            early_clobber_vectors: 0,
            constrained_gpr_vregs: 0,
            min_gpr_candidate_pool: 0,
            constrained_vector_vregs: 0,
            min_vector_candidate_pool: 0,
            backedge_transport_copies: 0,
            two_address_tied_vector_ops: 2,
            has_reduction: false,
            has_empty_candidate_span: false,
        };
        let shape_4x = LoopShape::vector_group(1, 4, 1, true);
        let shape_256_2x = LoopShape::vector_group(2, 2, 1, false);

        let zen4_target = LoopLegalityTarget::from_target_profile(
            NativeTarget::linux_x64(),
            &SimdProfile::X86_64_ZEN4,
            true,
        );
        let m4_target = LoopLegalityTarget::from_target_profile(
            NativeTarget::macos_arm64(),
            &SimdProfile::APPLE_M4,
            true,
        );

        // 3 invariant + 4*4 = 19 vector regs: Zen 4 (14 budget) spills 5, Apple M4 (24 budget) fits!
        let zen4_4x = validate_loop_shape_tier2(
            &zen4_target,
            &SimdProfile::X86_64_ZEN4,
            &constraints,
            shape_4x,
        );
        assert_eq!(zen4_4x.status, Tier2LegalityStatus::SpillsRequired);
        assert_eq!(zen4_4x.estimated_vector_spills, 5);
        assert!(zen4_4x.total_penalty_q4 > 0);

        let m4_4x =
            validate_loop_shape_tier2(&m4_target, &SimdProfile::APPLE_M4, &constraints, shape_4x);
        assert_eq!(m4_4x.status, Tier2LegalityStatus::Feasible);
        assert_eq!(m4_4x.total_spills(), 0);

        // 256-bit AVX2 2x interleave: 3 + 4*2 = 11 YMM regs -> fits on Zen 4 with zero spills!
        let zen4_256_2x = validate_loop_shape_tier2(
            &zen4_target,
            &SimdProfile::X86_64_ZEN4,
            &constraints,
            shape_256_2x,
        );
        assert_eq!(zen4_256_2x.status, Tier2LegalityStatus::Feasible);
        assert_eq!(zen4_256_2x.total_spills(), 0);
        assert_eq!(zen4_256_2x.two_address_copy_overhead, 0);
    }

    #[test]
    fn win64_charges_nonvolatile_xmm6_to_xmm15_save_cost_and_legacy_sse_charges_two_address_copies()
    {
        let constraints = LoopRegisterConstraints {
            live_through_gprs: 4,
            live_through_vectors: 2,
            body_peak_gprs: 1,
            body_peak_vectors: 4,
            two_address_tied_vector_ops: 3,
            ..LoopRegisterConstraints::default()
        };
        let shape_2x = LoopShape::vector_group(1, 2, 1, false);

        // Win64 with VEX (AVX2): 2 + 4*2 = 10 vector regs -> 4 nonvolatile XMM6..XMM9 saves.
        let win64_vex = LoopLegalityTarget::from_target_profile(
            NativeTarget::windows_x64(),
            &SimdProfile::X86_64_ZEN4,
            true,
        );
        let linux_vex = LoopLegalityTarget::from_target_profile(
            NativeTarget::linux_x64(),
            &SimdProfile::X86_64_ZEN4,
            true,
        );
        let win64_verdict = validate_loop_shape_tier2(
            &win64_vex,
            &SimdProfile::X86_64_ZEN4,
            &constraints,
            shape_2x,
        );
        let linux_verdict = validate_loop_shape_tier2(
            &linux_vex,
            &SimdProfile::X86_64_ZEN4,
            &constraints,
            shape_2x,
        );
        assert!(win64_verdict.is_feasible());
        assert_eq!(win64_verdict.extra_callee_save_vectors, 4);
        assert_eq!(
            win64_verdict.callee_save_cost_q4,
            4 * WIN64_NONVOLATILE_VECTOR_SAVE_COST_Q4
        );
        assert_eq!(linux_verdict.extra_callee_save_vectors, 0);
        assert_eq!(linux_verdict.callee_save_cost_q4, 0);
        assert!(win64_verdict.total_penalty_q4 > linux_verdict.total_penalty_q4);

        // Legacy 2-address SSE (no VEX) adds copy overhead and an extra live vector temp.
        let linux_sse = LoopLegalityTarget::from_target_profile(
            NativeTarget::linux_x64(),
            &SimdProfile::X86_64_ZEN4,
            false,
        );
        let sse_verdict = validate_loop_shape_tier2(
            &linux_sse,
            &SimdProfile::X86_64_ZEN4,
            &constraints,
            shape_2x,
        );
        assert_eq!(sse_verdict.two_address_copy_overhead, 6);
        assert_eq!(
            sse_verdict.required_vectors,
            linux_verdict.required_vectors + 1
        );
        assert!(sse_verdict.total_penalty_q4 > linux_verdict.total_penalty_q4);
    }

    #[test]
    fn private_windows_preservation_and_proven_high_vector_views_control_loop_cost() {
        let constraints = LoopRegisterConstraints {
            live_through_vectors: 2,
            body_peak_vectors: 4,
            ..LoopRegisterConstraints::default()
        };
        let shape_2x = LoopShape::vector_group(1, 2, 1, false);
        let environment =
            register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
                .unwrap();
        let capabilities = |policy, bank| {
            LoopLegalityTarget::from_register_environment(
                environment.target(),
                environment.physical(),
                environment.reservations(),
                true,
                policy,
                bank,
            )
        };
        let private = capabilities(CallingPolicy::SystemVAMD64, LoopVectorBank::Baseline);
        assert_eq!(
            private.volatile_vector_units,
            private.allocatable_vector_units
        );
        assert!(!private.is_win64_abi);
        assert_eq!(
            validate_loop_shape_tier2(&private, &SimdProfile::X86_64_ZEN4, &constraints, shape_2x)
                .callee_save_cost_q4,
            0
        );
        let external = capabilities(CallingPolicy::MicrosoftX64, LoopVectorBank::Baseline);
        assert_eq!(external.volatile_vector_units, 6);
        assert_eq!(
            validate_loop_shape_tier2(&external, &SimdProfile::X86_64_ZEN4, &constraints, shape_2x)
                .extra_callee_save_vectors,
            4
        );
        let foundation = X86FeatureSet::from_feature(X86TargetFeature::Avx512f).with_implied();
        let short = |features| {
            LoopVectorBank::for_short_forms(
                features,
                [
                    selected_instructions::SelectedInstructionKind::PackedLoad256 {
                        byte_offset: 0,
                    },
                ]
                .into_iter(),
            )
        };
        assert_eq!(short(foundation), LoopVectorBank::Baseline);
        assert_eq!(
            LoopVectorBank::for_zmm(X86FeatureSet::EMPTY),
            LoopVectorBank::Baseline
        );
        for bank in [
            LoopVectorBank::for_zmm(foundation),
            short(foundation.with(X86TargetFeature::Avx512vl)),
        ] {
            let wide = capabilities(CallingPolicy::SystemVAMD64, bank);
            assert_eq!(
                wide.allocatable_vector_units,
                private.allocatable_vector_units + 16
            );
            assert_eq!(wide.volatile_vector_units, wide.allocatable_vector_units);
            assert_eq!(
                capabilities(CallingPolicy::MicrosoftX64, bank).volatile_vector_units,
                6
            );
        }
    }

    #[test]
    fn constrained_candidate_view_competition_fails_closed_even_when_bank_has_headroom() {
        // Suppose only 1 vector register (e.g., XMM0 for pblendvb) is legal for a constrained vreg.
        // At 1x interleave it fits; at 2x interleave 2 simultaneous constrained vregs compete for 1 view!
        let constraints = LoopRegisterConstraints {
            live_through_gprs: 3,
            live_through_vectors: 1,
            body_peak_gprs: 1,
            body_peak_vectors: 2,
            constrained_vector_vregs: 1,
            min_vector_candidate_pool: 1,
            ..LoopRegisterConstraints::default()
        };
        let target = LoopLegalityTarget::from_target_profile(
            NativeTarget::linux_x64(),
            &SimdProfile::X86_64_ZEN4,
            true,
        );

        let verdict_1x = validate_loop_shape_tier2(
            &target,
            &SimdProfile::X86_64_ZEN4,
            &constraints,
            LoopShape::vector_group(1, 1, 1, false),
        );
        assert_eq!(verdict_1x.status, Tier2LegalityStatus::Feasible);

        let verdict_2x = validate_loop_shape_tier2(
            &target,
            &SimdProfile::X86_64_ZEN4,
            &constraints,
            LoopShape::vector_group(1, 2, 1, false),
        );
        assert_eq!(
            verdict_2x.status,
            Tier2LegalityStatus::InfeasibleConstrainedPool
        );
        assert_eq!(verdict_2x.estimated_vector_spills, 1);
    }

    #[test]
    fn real_x86_register_environment_deduplicates_xmm_ymm_shared_bank_and_extracts_constraints() {
        let env =
            register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
                .unwrap();
        let target = LoopLegalityTarget::from_register_environment(
            NativeTarget::windows_x64(),
            env.physical(),
            env.reservations(),
            true,
            CallingPolicy::MicrosoftX64,
            LoopVectorBank::Baseline,
        );

        // XMM and YMM share the same 16 architectural vector units on x86-64 (must NOT be 32!).
        assert!(target.allocatable_vector_units <= 16);
        assert!(target.allocatable_vector_units >= 14);
        assert!(target.is_win64_abi);
        assert_eq!(target.volatile_vector_units, 6);

        let vector_class = env
            .physical()
            .model()
            .classes
            .iter()
            .find(|class| class_is_vector_bank(env.physical(), class.id))
            .expect("x86-64 environment has a vector class");
        let first_view = vector_class.views[0];
        let loop_block = SelectedBlockId(1);
        let legality = FunctionAllocationLegality {
            machine: MachineId::new(1).unwrap(),
            virtual_registers: vec![VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(0),
                class: vector_class.id,
                spans: vec![VirtualLegalitySpan {
                    block: loop_block,
                    start: LiveRangePoint(0),
                    end: LiveRangePoint(4),
                    candidates: Arc::from([first_view]),
                }],
                early_clobber_points: vec![VirtualEarlyClobberPointLegality {
                    block: loop_block,
                    position: LivenessPosition(0),
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                    point: LiveRangePoint(1),
                    candidates: Arc::from([first_view]),
                }],
                entry_transitions: Vec::new(),
            }],
        };

        let extracted = extract_loop_register_constraints(
            &legality,
            &[loop_block],
            env.physical(),
            env.reservations(),
            1,
            0,
            false,
        );
        assert_eq!(extracted.live_through_vectors, 1);
        assert_eq!(extracted.early_clobber_vectors, 1);
        assert_eq!(extracted.constrained_vector_vregs, 1);
        assert_eq!(extracted.min_vector_candidate_pool, 1);
        assert_eq!(extracted.backedge_transport_copies, 1);
        assert!(!extracted.has_empty_candidate_span);
    }
}
