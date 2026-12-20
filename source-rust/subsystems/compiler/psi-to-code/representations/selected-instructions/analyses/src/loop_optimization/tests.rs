use selected_instructions::SelectedBlockId;
use semantic_vocabulary::{
    IntegerSign, IntegerType, PlaceId, StructuralPlaceKind, StructuralTypeId,
};
use target_vocabulary::{
    LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
};
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPlaceDeclaration,
};

use crate::simd_cost::{OpCost, SimdProfile};

use super::{
    CandidateDiagnosticRow, DependenceRefusalReason, FeatureRequirementStatus, LoopDemand,
    LoopDependenceVerdict, LoopIndependenceSummary, LoopIterationKind, LoopMemoryTopology,
    LoopOptimizationDecision, LoopScore, LoopShape, SelectedCandidateSummary,
    classify_stage03_disjointness, has_exclusive_structural_parameter, proves_stage03_disjointness,
};

fn place_id(raw: u64) -> PlaceId {
    PlaceId::new(raw).expect("non-zero place id")
}

fn structural_type_id(raw: u64) -> StructuralTypeId {
    StructuralTypeId::new(raw).expect("non-zero structural type id")
}

fn structural_parameter(
    place: u64,
    position: u32,
    structural_type: u64,
    access: StructuralAccess,
) -> LegalizedCallUnitParameter {
    let place = place_id(place);
    let structural_type = structural_type_id(structural_type);
    let shape = calling_conventions::ValueShape::for_integer(
        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"),
    )
    .expect("u64 value shape");
    LegalizedCallUnitParameter {
        semantic: StructuralParameterDeclaration {
            place,
            position,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        },
        target: TargetStructuralParameter {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            projected_qualifications: Vec::new(),
            shape,
            placement: calling_conventions::ValuePlacement {
                shape,
                locations: Vec::new(),
            },
        },
    }
}

fn structural_local(place: u64, structural_type: u64) -> StructuralPlaceDeclaration {
    StructuralPlaceDeclaration {
        id: place_id(place),
        kind: StructuralPlaceKind::ByteSequenceLiteral {
            declaration_ordinal: 0,
            structural_type: structural_type_id(structural_type),
        },
    }
}

#[test]
fn stage03_disjointness_accepts_exclusive_destination_and_distinct_sources() {
    let contract = LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        structural_places: vec![structural_local(30, 1)],
        parameters: vec![
            structural_parameter(10, 0, 1, StructuralAccess::MutableBorrow),
            structural_parameter(20, 1, 1, StructuralAccess::SharedBorrow),
            structural_parameter(40, 2, 1, StructuralAccess::Owned),
        ],
        entry_claims: Vec::new(),
        block_entry_claims: Vec::new(),
        published_service_ceiling: Vec::new(),
    };

    assert!(has_exclusive_structural_parameter(Some(&contract)));
    assert!(proves_stage03_disjointness(
        Some(&contract),
        place_id(10),
        &[place_id(20), place_id(30)],
    ));
    assert_eq!(
        classify_stage03_disjointness(Some(&contract), place_id(10), &[place_id(20), place_id(30)]),
        LoopDependenceVerdict::ExclusiveDestinationDisjointSources {
            destination_place: place_id(10),
            source_count: 2,
        }
    );
    // Owned destination also qualifies as exclusive.
    assert!(proves_stage03_disjointness(
        Some(&contract),
        place_id(40),
        &[place_id(20)],
    ));
}

#[test]
fn stage03_disjointness_fails_closed_on_missing_contract_aliasing_and_shared_dst() {
    let contract = LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        structural_places: Vec::new(),
        parameters: vec![
            structural_parameter(10, 0, 2, StructuralAccess::MutableBorrow),
            structural_parameter(20, 1, 2, StructuralAccess::SharedBorrow),
        ],
        entry_claims: Vec::new(),
        block_entry_claims: Vec::new(),
        published_service_ceiling: Vec::new(),
    };

    // Empty sources fail closed.
    assert_eq!(
        classify_stage03_disjointness(Some(&contract), place_id(10), &[]),
        LoopDependenceVerdict::Refused(DependenceRefusalReason::EmptySources)
    );
    // Self-aliasing destination fails closed.
    assert_eq!(
        classify_stage03_disjointness(Some(&contract), place_id(10), &[place_id(10)]),
        LoopDependenceVerdict::Refused(DependenceRefusalReason::DestinationAliasesSource {
            place: place_id(10),
        })
    );
    // Missing structural contract fails closed.
    assert_eq!(
        classify_stage03_disjointness(None, place_id(10), &[place_id(20)]),
        LoopDependenceVerdict::Refused(DependenceRefusalReason::MissingStructuralContract)
    );
    // Shared-borrow destination fails closed.
    assert_eq!(
        classify_stage03_disjointness(Some(&contract), place_id(20), &[place_id(10)]),
        LoopDependenceVerdict::Refused(DependenceRefusalReason::DestinationNotExclusiveParameter {
            place: place_id(20),
        })
    );
    // Unproved source place fails closed.
    assert_eq!(
        classify_stage03_disjointness(Some(&contract), place_id(10), &[place_id(99)]),
        LoopDependenceVerdict::Refused(DependenceRefusalReason::UnprovedSourcePlace {
            place: place_id(99),
        })
    );
    assert!(!proves_stage03_disjointness(
        Some(&contract),
        place_id(20),
        &[place_id(10)],
    ));
}

#[test]
fn recurrence_bound_distinguishes_split_accumulators_from_serial_reduction() {
    let reduction_demand = LoopDemand {
        x86: true,
        wide: false,
        profile: &SimdProfile::X86_64_ZEN4,
        loads: 1,
        half_loads: 0,
        quarter_loads: 0,
        shared_extensions: 0,
        reused_addresses: 0,
        arithmetic: 1,
        arithmetic_q4: 2,
        reduction: Some(OpCost::new(4, 2)),
        invariant_vectors: 0,
        peak_vectors: 1,
        live_gprs: 4,
        register_cutoff: false,
    };

    // Strict serial reduction (`accumulators = 1`): 4x interleave pays 4 * 4 = 16 cycles
    // of recurrence latency (64 quarter-cycles), so it cannot beat 1x on cycles/iteration.
    let single = reduction_demand.evaluate(LoopShape::vector_group(1, 1, 1, false));
    let serial_4x = reduction_demand.evaluate(LoopShape::vector_group(1, 4, 1, false));
    assert_eq!(single.score.cycles_q4, 16);
    assert_eq!(serial_4x.score.cycles_q4, 64);
    assert_eq!(
        serial_4x.cycles_per_iteration_hundredths(),
        single.cycles_per_iteration_hundredths()
    );

    // Certified associative reduction (`accumulators = 4`): hides the 4-cycle recurrence
    // latency across 4 independent accumulators.
    let split_4x = reduction_demand.evaluate(LoopShape::vector_group(1, 4, 4, false));
    assert!(
        split_4x.cycles_per_iteration_hundredths() < single.cycles_per_iteration_hundredths(),
        "split accumulators should beat 1x serial recurrence: split={} vs single={}",
        split_4x.cycles_per_iteration_hundredths(),
        single.cycles_per_iteration_hundredths()
    );

    // Joint selector keeps 1x when accumulators cannot be split, and picks 4x when split.
    let (_, serial_winner) = reduction_demand.select_best_candidate(
        &[
            LoopShape::vector_group(1, 1, 1, false),
            LoopShape::vector_group(1, 4, 1, false),
        ],
        64,
    );
    assert_eq!(serial_winner.unwrap().shape.interleave, 1);

    let (_, split_winner) = reduction_demand.select_best_candidate(
        &[
            LoopShape::vector_group(1, 1, 1, false),
            LoopShape::vector_group(1, 4, 4, false),
        ],
        64,
    );
    assert_eq!(split_winner.unwrap().shape.interleave, 4);
}

#[test]
fn zen4_and_apple_m4_register_budgets_choose_different_interleave_factors() {
    // Kernel with high per-copy vector pressure (9 peak vectors + 1 invariant = 10 at 1x,
    // 19 at 2x). Apple M4 (24 vector regs) runs 2x with zero spills; AMD Zen 4 (14 vector regs)
    // spills 5 vectors at 2x and therefore stays at 1x.
    let m4_demand = LoopDemand {
        x86: false,
        wide: false,
        profile: &SimdProfile::APPLE_M4,
        loads: 2,
        half_loads: 0,
        quarter_loads: 0,
        shared_extensions: 0,
        reused_addresses: 0,
        arithmetic: 6,
        arithmetic_q4: 6,
        reduction: None,
        invariant_vectors: 1,
        peak_vectors: 9,
        live_gprs: 6,
        register_cutoff: false,
    };
    let zen4_demand = LoopDemand {
        x86: true,
        profile: &SimdProfile::X86_64_ZEN4,
        ..m4_demand
    };

    let m4_2x = m4_demand.evaluate(LoopShape::unroll(2, true));
    let zen4_2x = zen4_demand.evaluate(LoopShape::unroll(2, false));
    assert_eq!(m4_2x.spill_count, 0);
    assert_eq!(zen4_2x.spill_count, 5);

    let m4_selected = m4_demand.select_unroll_shape(64, true);
    let zen4_selected = zen4_demand.select_unroll_shape(64, false);
    assert_eq!(m4_selected.interleave, 2);
    assert_eq!(zen4_selected.interleave, 1);

    // On Zen 4, packing 2 iterations into one 256-bit YMM (`256 x 1`) keeps vector
    // pressure at 10 (0 spills) and beats both `128 x 1` and spilling `128 x 2`.
    let candidates = [
        LoopShape::vector_group(1, 1, 1, false),
        LoopShape::vector_group(1, 2, 2, false),
        LoopShape::vector_group(2, 1, 1, false),
        LoopShape::vector_group(2, 2, 2, false),
    ];
    let (evaluations, winner) = zen4_demand.select_best_candidate(&candidates, 64);
    assert_eq!(evaluations.len(), 4);
    let winner = winner.expect("should pick a candidate");
    assert_eq!(winner.shape.vector_bits(), 256);
    assert_eq!(winner.shape.interleave, 1);
    assert_eq!(winner.spill_count, 0);
}

#[test]
fn dry_run_decision_diagnostic_formats_deterministically() {
    let decision = LoopOptimizationDecision {
        loop_header: SelectedBlockId(17),
        iterations: LoopIterationKind::Runtime,
        feature: FeatureRequirementStatus::EstablishedByBlock {
            feature: "AVX2",
            block: SelectedBlockId(4),
        },
        independence: LoopIndependenceSummary::ExclusiveDestinationDistinctSources,
        topology: LoopMemoryTopology::Independent128Rows,
        candidates: vec![
            CandidateDiagnosticRow {
                vector_bits: 128,
                interleave: 1,
                gpr_pressure: 7,
                vector_pressure: 9,
                spill_count: 0,
                cycles_per_iteration_hundredths: 1350,
            },
            CandidateDiagnosticRow {
                vector_bits: 128,
                interleave: 2,
                gpr_pressure: 8,
                vector_pressure: 15,
                spill_count: 1,
                cycles_per_iteration_hundredths: 1225,
            },
            CandidateDiagnosticRow {
                vector_bits: 256,
                interleave: 1,
                gpr_pressure: 8,
                vector_pressure: 10,
                spill_count: 0,
                cycles_per_iteration_hundredths: 875,
            },
            CandidateDiagnosticRow {
                vector_bits: 256,
                interleave: 2,
                gpr_pressure: 10,
                vector_pressure: 17,
                spill_count: 3,
                cycles_per_iteration_hundredths: 1500,
            },
        ],
        selected: SelectedCandidateSummary::Selected {
            vector_bits: 256,
            interleave: 1,
        },
    };

    let expected = "\
loop #17
  iterations       runtime
  feature          AVX2, established by block #4
  independence     exclusive dst, distinct src
  topology         independent 128-bit rows

  candidate       GPR  VEC  spills  cycles/row
  128 x 1           7    9       0       13.50
  128 x 2           8   15       1       12.25
  256 x 1           8   10       0        8.75
  256 x 2          10   17       3       15.00

  selected         256 x 1";
    assert_eq!(decision.format_diagnostic(), expected);

    // Negative refusal diagnostic formats cleanly without a candidate table.
    let refused = LoopOptimizationDecision::from_evaluations(
        SelectedBlockId(21),
        LoopIterationKind::Fixed(16),
        FeatureRequirementStatus::Unavailable { feature: "AVX2" },
        LoopIndependenceSummary::Refused(
            DependenceRefusalReason::DestinationNotExclusiveParameter { place: place_id(5) },
        ),
        LoopMemoryTopology::Contiguous128,
        &[],
        None,
        "independence check failed",
    );
    let expected_refused = "\
loop #21
  iterations       fixed (16)
  feature          AVX2, unavailable
  independence     refused (dst place #5 is not exclusive)
  topology         contiguous 128-bit stream

  selected         none (independence check failed)";
    assert_eq!(refused.format_diagnostic(), expected_refused);
}

#[test]
fn loop_score_twice_saturates_without_overflow() {
    assert_eq!(
        LoopScore {
            cycles_q4: u32::MAX - 1,
            instructions: (u32::MAX / 2) + 10,
        }
        .twice(),
        LoopScore {
            cycles_q4: u32::MAX,
            instructions: u32::MAX,
        }
    );
}
