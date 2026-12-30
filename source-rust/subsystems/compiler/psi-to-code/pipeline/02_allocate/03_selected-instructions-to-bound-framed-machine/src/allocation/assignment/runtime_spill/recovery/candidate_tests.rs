// Unit tests for recovery candidate ranking, loop-aware spill priority, natural/SCC loop depth, cold headroom, and `BatchFunctionIndex` lookups.
use super::{FailedDomain, candidate_position};
use crate::allocation::RegisterHomeError;
use register_model::RegisterClassId;
use selected_instructions::{
    DistinctUseDefTie, EdgeRegisterTransfer, FunctionLiveRanges, LiveRangePoint, LivenessPosition,
    SelectedBlockId, SelectedInstructionId, VirtualInterference, VirtualRegisterId,
};
use semantic_vocabulary::{EdgeId, MachineId};

fn pressure(function: usize, register: u32) -> RegisterHomeError {
    RegisterHomeError::NoCompatibleHome { function, register }
}

#[test]
fn pressure_ranking_filters_other_functions_and_preserves_equal_score_order() {
    let roster = [
        (1, VirtualRegisterId(9)),
        (2, VirtualRegisterId(3)),
        (2, VirtualRegisterId(9)),
    ];
    assert_eq!(
        candidate_position(
            &pressure(2, 9),
            &roster,
            |(function, _)| *function == 2,
            |_| 0
        ),
        Some(1)
    );
    assert_eq!(
        candidate_position(
            &pressure(2, 9),
            &roster[..2],
            |(function, _)| *function == 2,
            |_| 0
        ),
        Some(1)
    );
    assert_eq!(
        candidate_position(
            &pressure(2, 9),
            &roster,
            |(function, _)| *function == 2,
            |(_, register)| (1, if register.0 == 3 { 100 } else { 1 })
        ),
        Some(1)
    );
}

#[test]
fn incompatible_interval_homes_choose_an_admitted_recovery_candidate() {
    let roster = [(2, VirtualRegisterId(9))];
    assert_eq!(
        candidate_position(
            &RegisterHomeError::NoCommonCandidate {
                function: 2,
                register: 9
            },
            &roster,
            |_| true,
            |_| 0
        ),
        Some(0)
    );
    assert_eq!(
        candidate_position(
            &RegisterHomeError::UnknownOrIncompatibleView {
                function: 2,
                register: 9,
                view: 0
            },
            &roster,
            |_| true,
            |_| 0
        ),
        None
    );
}

#[test]
fn empty_common_domain_can_only_rewrite_the_failed_value() {
    let failure = RegisterHomeError::NoCommonCandidate {
        function: 2,
        register: 9,
    };
    let roster = [
        (2, VirtualRegisterId(7)),
        (1, VirtualRegisterId(9)),
        (2, VirtualRegisterId(9)),
    ];
    assert_eq!(
        candidate_position(&failure, &roster, |_| true, |_| 100),
        Some(2)
    );
    assert_eq!(
        candidate_position(&failure, &roster[..2], |_| true, |_| 100),
        None
    );
    let ranges = split_ranges(&[(9, 10)], &[], &[(9, 7)]);
    let mut domain = FailedDomain::in_function(2, &ranges, None, VirtualRegisterId(9));
    domain.members = vec![VirtualRegisterId(9)];
    domain.intrinsic = true;
    assert_eq!(domain.relief(2, VirtualRegisterId(9)), 1);
    assert_eq!(domain.relief(2, VirtualRegisterId(7)), 0);
    assert_eq!(domain.relief(2, VirtualRegisterId(10)), 0);
}

fn tie(use_register: u32, def_register: u32) -> DistinctUseDefTie {
    DistinctUseDefTie {
        block: SelectedBlockId(0),
        position: LivenessPosition(use_register),
        instruction: SelectedInstructionId(use_register),
        use_operand: 0,
        use_virtual_register: VirtualRegisterId(use_register),
        use_point: LiveRangePoint(use_register),
        def_operand: 1,
        def_virtual_register: VirtualRegisterId(def_register),
        def_point: LiveRangePoint(def_register),
        class: RegisterClassId(0),
    }
}

fn transfer(argument: u32, parameter: u32) -> EdgeRegisterTransfer {
    EdgeRegisterTransfer {
        source: SelectedBlockId(0),
        target: SelectedBlockId(1),
        psi_edge: EdgeId::new(u64::from(argument) + 1).unwrap(),
        argument: VirtualRegisterId(argument),
        parameter: VirtualRegisterId(parameter),
        class: RegisterClassId(0),
    }
}

fn append_slice<T: Clone>(
    slot: &mut Box<[T]>,
    items: Vec<T>,
) -> selected_instructions::LiveRangeSlice {
    if items.is_empty() {
        return selected_instructions::LiveRangeSlice::EMPTY;
    }
    let start = slot.len();
    let item_count = items.len();
    let mut combined = slot.to_vec();
    combined.extend(items);
    *slot = combined.into_boxed_slice();
    selected_instructions::LiveRangeSlice::from_parts(start, item_count)
}

fn push_virtual_range(
    ranges: &mut FunctionLiveRanges,
    virtual_register: VirtualRegisterId,
    class: RegisterClassId,
    occurrences: Vec<selected_instructions::VirtualOccurrence>,
    fragments: Vec<selected_instructions::LiveRangeFragment>,
    edge_connectors: Vec<selected_instructions::LiveRangeEdgeConnector>,
) {
    // Unused register IDs retain their empty rows, as in the live-range producer.
    let rows = &mut ranges.virtual_registers;
    for index in rows.len()..virtual_register.0 as usize {
        rows.push(selected_instructions::VirtualLiveRange {
            virtual_register: VirtualRegisterId(index as u32),
            class,
            occurrences: selected_instructions::LiveRangeSlice::EMPTY,
            fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
            fragments: selected_instructions::LiveRangeSlice::EMPTY,
            edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
        });
    }
    assert_eq!(rows.len(), virtual_register.0 as usize);
    let occurrences = append_slice(&mut ranges.virtual_occurrences, occurrences);
    let fragments = append_slice(&mut ranges.virtual_fragments, fragments);
    let edge_connectors = append_slice(&mut ranges.virtual_edge_connectors, edge_connectors);
    rows.push(selected_instructions::VirtualLiveRange {
        virtual_register,
        class,
        occurrences,
        fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
        fragments,
        edge_connectors,
    });
}

fn split_ranges(
    ties: &[(u32, u32)],
    transfers: &[(u32, u32)],
    interference: &[(u32, u32)],
) -> FunctionLiveRanges {
    FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Default::default(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        tied_pairs: ties
            .iter()
            .map(|(used, defined)| tie(*used, *defined))
            .collect(),
        edge_transfers: transfers
            .iter()
            .map(|(argument, parameter)| transfer(*argument, *parameter))
            .collect(),
        copy_affinities: Vec::new(),
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
        architectural_units: Vec::new(),
        interference: interference
            .iter()
            .map(|(lower, higher)| VirtualInterference {
                lower: VirtualRegisterId(*lower),
                higher: VirtualRegisterId(*higher),
            })
            .collect(),
    }
}

#[test]
fn pressure_coalesces_across_tied_split_points() {
    let ranges = split_ranges(&[(0, 1)], &[], &[(1, 7)]);
    let domain = FailedDomain::in_function(0, &ranges, None, VirtualRegisterId(0));
    assert!(domain.relief(0, VirtualRegisterId(7)) > 0);
    assert_eq!(domain.relief(0, VirtualRegisterId(5)), 0);
    assert_eq!(domain.relief(1, VirtualRegisterId(7)), 0);

    let ranges = split_ranges(&[(0, 1), (7, 8)], &[(8, 9)], &[(1, 7), (1, 8)]);
    let domain = FailedDomain::in_function(0, &ranges, None, VirtualRegisterId(0));
    assert_eq!(domain.relief(0, VirtualRegisterId(9)), 1);
    assert_eq!(domain.relief(0, VirtualRegisterId(7)), 1);
    assert_eq!(domain.relief(0, VirtualRegisterId(5)), 0);
}

#[test]
fn direct_pressure_precedes_longer_peers_without_excluding_them() {
    use selected_instructions::LiveRangeFragment;
    let mut ranges = split_ranges(&[], &[(8, 9)], &[(0, 7), (0, 8)]);
    for (register, length) in [(7, 2), (9, 200), (10, 2)] {
        push_virtual_range(
            &mut ranges,
            VirtualRegisterId(register),
            RegisterClassId(0),
            Vec::new(),
            vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(0),
                end: LiveRangePoint(length),
            }],
            Vec::new(),
        );
    }
    ranges.interference.push(VirtualInterference {
        lower: VirtualRegisterId(0),
        higher: VirtualRegisterId(10),
    });
    let domain = FailedDomain::in_function(0, &ranges, None, VirtualRegisterId(0));
    let roster = [
        (0, VirtualRegisterId(9)),
        (0, VirtualRegisterId(7)),
        (0, VirtualRegisterId(10)),
    ];
    let select = |roster: &[(usize, VirtualRegisterId)]| {
        candidate_position(
            &pressure(0, 0),
            roster,
            |(function, register)| domain.relief(*function, *register) > 0,
            |(function, register)| domain.spill_priority(*function, *register),
        )
    };
    assert_eq!(select(&roster), Some(1));
    assert_eq!(select(&roster[..1]), Some(0));

    let ranges = split_ranges(&[(9, 1), (1, 7)], &[(4, 2)], &[]);
    let components =
        crate::allocation::assignment::same_home::SameHomeComponents::from_ranges(&ranges);
    let roster = [
        VirtualRegisterId(7),
        VirtualRegisterId(4),
        VirtualRegisterId(9),
        VirtualRegisterId(1),
        VirtualRegisterId(2),
    ];
    let positions: Vec<_> = roster
        .iter()
        .map(|member| {
            roster
                .iter()
                .position(|candidate| *candidate == components.leader(*member))
        })
        .collect();
    assert_eq!(positions, [Some(2), Some(1), Some(2), Some(2), Some(1)]);
}

#[test]
fn relief_counts_membership_alongside_covered_siblings() {
    let ranges = split_ranges(&[(0, 1)], &[(1, 2)], &[(0, 9), (1, 9), (2, 9)]);
    let domain = FailedDomain::in_function(0, &ranges, None, VirtualRegisterId(0));
    assert_eq!(domain.relief(0, VirtualRegisterId(9)), 3);
    assert_eq!(domain.relief(0, VirtualRegisterId(1)), 1);
    assert_eq!(domain.relief(0, VirtualRegisterId(2)), 1);
}

#[test]
fn pressure_batch_defers_shared_and_interfering_regions_but_keeps_disjoint_ones() {
    let ranges = split_ranges(&[(0, 1), (7, 8)], &[(8, 9)], &[(1, 7), (9, 12)]);
    let domain = FailedDomain::in_function(2, &ranges, None, VirtualRegisterId(0));
    let mut pending = vec![
        pressure(2, 1),
        pressure(2, 8),
        pressure(2, 12),
        pressure(2, 20),
    ];
    domain.retain_unrelieved(VirtualRegisterId(9), &mut pending);
    assert_eq!(pending, vec![pressure(2, 20)]);
    domain.retain_unrelieved(VirtualRegisterId(7), &mut pending);
    assert_eq!(pending, vec![pressure(2, 20)]);
}

#[test]
fn pending_pressure_matches_full_scan_for_victims_and_tied_peers() {
    use super::BatchFunctionIndex;
    // The victim 7 shares a home with 8. Only 8 interferes with the pending
    // component 3/4. Register 5 also interferes with the original failure.
    let ranges = split_ranges(
        &[(3, 4)],
        &[(7, 8)],
        &[(0, 7), (0, 5), (4, 8), (5, 7), (6, 9)],
    );
    let focus = [0, 3, 5, 6].map(VirtualRegisterId);
    let index =
        BatchFunctionIndex::with_function_depths_and_pressure(&ranges, None, None, focus.len());
    let indexed = FailedDomain::in_function(0, &ranges, Some(&index), focus[0]);
    let reference = FailedDomain::in_function(0, &ranges, None, focus[0]);
    for victim in [7, 8, 9] {
        let mut actual = vec![pressure(0, 6), pressure(0, 3), pressure(0, 5)];
        let mut expected = actual.clone();
        reference.retain_unrelieved(VirtualRegisterId(victim), &mut expected);
        indexed.retain_unrelieved(VirtualRegisterId(victim), &mut actual);
        assert_eq!(actual, expected);
    }
}

#[test]
fn rewriting_unplaced_component_retains_interfering_pressure_in_order() {
    use super::BatchFunctionIndex;
    let ranges = split_ranges(&[(0, 1), (7, 8)], &[], &[(1, 7)]);
    let index = BatchFunctionIndex::new(&ranges);
    let domains = [
        FailedDomain::in_function(2, &ranges, None, VirtualRegisterId(0)),
        FailedDomain::in_function(2, &ranges, Some(&index), VirtualRegisterId(0)),
    ];
    for domain in domains {
        let mut pending = vec![
            pressure(2, 7),
            pressure(2, 1),
            pressure(3, 20),
            pressure(2, 8),
            pressure(2, 20),
        ];
        domain.retain_unrelieved(VirtualRegisterId(1), &mut pending);
        assert_eq!(
            pending,
            vec![pressure(2, 7), pressure(2, 8), pressure(2, 20)]
        );
    }
}

#[test]
fn focused_rewrites_include_every_failed_domain_member_and_leave_neighbors_for_retry() {
    let ranges = split_ranges(&[(9, 10)], &[], &[(7, 9)]);
    let domain = FailedDomain::in_function(2, &ranges, None, VirtualRegisterId(9));
    let candidates = |scope| {
        let mut registers = Vec::new();
        domain.visit_rewrite_candidates(scope, |register, _| registers.push(register.0));
        registers.sort_unstable();
        registers
    };
    assert_eq!(candidates(super::RewriteScope::FailedDomain), [9, 10]);
    assert_eq!(
        candidates(super::RewriteScope::InterferingDomains),
        [7, 9, 10]
    );
}

#[test]
fn unplaced_component_precedes_neighbors_and_falls_back_after_retirement() {
    use super::{FunctionRoster, select_roster_candidate};
    let ranges = split_ranges(&[(9, 10)], &[], &[(7, 9)]);
    let domain = FailedDomain::in_function(2, &ranges, None, VirtualRegisterId(9));
    let mut roster = FunctionRoster::new(
        2,
        vec![
            (2, VirtualRegisterId(7)),
            (2, VirtualRegisterId(9)),
            (2, VirtualRegisterId(10)),
        ],
    );
    for register in [9, 10, 7] {
        assert_eq!(
            select_roster_candidate(&pressure(2, 9), &roster, Some(&domain)),
            Some((2, VirtualRegisterId(register)))
        );
        roster.remove_register(VirtualRegisterId(register));
    }
    assert_eq!(
        select_roster_candidate(&pressure(2, 9), &roster, Some(&domain)),
        None
    );
}

#[test]
fn a_repeated_input_survives_an_equally_cold_single_use_peer() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{LiveRangeFragment, VirtualOccurrence};

    // An entry value is reused at several straight-line calls. The peer
    // survives across the same calls but is read only by the final reduction.
    let mut ranges = split_ranges(&[], &[], &[(1, 2)]);
    for (register, uses) in [(1, &[6, 10, 14, 18][..]), (2, &[20][..])] {
        let occurrence = |point, access| VirtualOccurrence {
            position: LivenessPosition(point),
            point: LiveRangePoint(point),
            instruction: SelectedInstructionId(point),
            operand: 0,
            access,
        };
        let mut occurrences = vec![occurrence(register, RegisterOperandAccess::Def)];
        occurrences.extend(
            uses.iter()
                .map(|&point| occurrence(point, RegisterOperandAccess::Use)),
        );
        push_virtual_range(
            &mut ranges,
            VirtualRegisterId(register),
            RegisterClassId(0),
            occurrences,
            vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(register),
                end: LiveRangePoint(uses.last().unwrap() + 1),
            }],
            Vec::new(),
        );
    }
    let index = BatchFunctionIndex::new(&ranges);
    let input = VirtualRegisterId(1);
    let result = VirtualRegisterId(2);
    for domain in [
        FailedDomain::in_function(0, &ranges, None, input),
        FailedDomain::in_function(0, &ranges, Some(&index), input),
    ] {
        let mut roster = FunctionRoster::new(0, vec![(0, input), (0, result)]);
        assert_eq!(
            select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
            Some((0, result))
        );
        roster.remove_register(result);
        assert_eq!(
            select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
            Some((0, input))
        );
    }
}

#[test]
fn x86_spill_ranking_counts_pressure_relief_between_uses() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{LiveRangeFragment, VirtualOccurrence};

    let mut ranges = split_ranges(&[], &[], &[(1, 2)]);
    let temporary = VirtualRegisterId(1);
    let input = VirtualRegisterId(2);
    for (register, start, uses) in [(temporary, 12, &[16][..]), (input, 1, &[10, 40][..])] {
        let occurrence = |point, access| VirtualOccurrence {
            position: LivenessPosition(point),
            point: LiveRangePoint(point),
            instruction: SelectedInstructionId(point),
            operand: 0,
            access,
        };
        let mut occurrences = vec![occurrence(start, RegisterOperandAccess::Def)];
        occurrences.extend(
            uses.iter()
                .map(|&point| occurrence(point, RegisterOperandAccess::Use)),
        );
        push_virtual_range(
            &mut ranges,
            register,
            RegisterClassId(0),
            occurrences,
            vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(start),
                end: LiveRangePoint(uses.last().unwrap() + 1),
            }],
            Vec::new(),
        );
    }
    let index = BatchFunctionIndex::new(&ranges);
    let domain = FailedDomain::in_function(0, &ranges, Some(&index), temporary);
    let roster = FunctionRoster::new(0, vec![(0, temporary), (0, input)])
        .for_target(target::Architecture::X86_64);
    assert_eq!(
        select_roster_candidate(&pressure(0, temporary.0), &roster, Some(&domain)),
        Some((0, input))
    );
}

fn loop_victim(architecture: target::Architecture, pointer_uses: &[u32]) -> VirtualRegisterId {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        BlockPointDomain, LiveRangeEdgeConnector, LiveRangeFragment, VirtualOccurrence,
    };
    use semantic_vocabulary::BlockId;

    // The temporary is defined inside the loop and read before the pointer.
    // The incoming pointer survives the back edge, so each use may reload it.
    let mut ranges = split_ranges(&[], &[], &[(1, 2)]);
    let header = SelectedBlockId(0);
    ranges.block_domains = vec![BlockPointDomain {
        block: header,
        source_block: BlockId::new(1).unwrap(),
        start: LiveRangePoint(0),
        end: LiveRangePoint(64),
    }]
    .into();
    let occurrence = |point, access| VirtualOccurrence {
        position: LivenessPosition(point),
        point: LiveRangePoint(point),
        instruction: SelectedInstructionId(point),
        operand: 0,
        access,
    };
    let temporary = VirtualRegisterId(1);
    let pointer = VirtualRegisterId(2);
    push_virtual_range(
        &mut ranges,
        temporary,
        RegisterClassId(0),
        vec![
            occurrence(3, RegisterOperandAccess::Def),
            occurrence(44, RegisterOperandAccess::Use),
        ],
        vec![LiveRangeFragment {
            block: header,
            start: LiveRangePoint(3),
            end: LiveRangePoint(45),
        }],
        Vec::new(),
    );
    push_virtual_range(
        &mut ranges,
        pointer,
        RegisterClassId(0),
        pointer_uses
            .iter()
            .map(|&point| occurrence(point, RegisterOperandAccess::Use))
            .collect(),
        vec![LiveRangeFragment {
            block: header,
            start: LiveRangePoint(0),
            end: LiveRangePoint(64),
        }],
        vec![LiveRangeEdgeConnector {
            source: header,
            terminator: SelectedInstructionId(63),
            polarity_ordinal: 0,
            psi_edge: None,
            target: header,
        }],
    );
    let index = BatchFunctionIndex::new(&ranges);
    let domain = FailedDomain::in_function(0, &ranges, Some(&index), temporary);
    let roster =
        FunctionRoster::new(0, vec![(0, temporary), (0, pointer)]).for_target(architecture);
    select_roster_candidate(&pressure(0, temporary.0), &roster, Some(&domain))
        .unwrap()
        .1
}

#[test]
fn x86_keeps_a_repeated_loop_input_despite_its_later_next_use() {
    let uses = &[48, 52, 56, 60];
    assert_eq!(
        loop_victim(target::Architecture::X86_64, uses),
        VirtualRegisterId(1)
    );
    assert_eq!(
        loop_victim(target::Architecture::Aarch64, uses),
        VirtualRegisterId(2)
    );
}

#[test]
fn x86_still_spills_a_sparse_loop_input() {
    assert_eq!(
        loop_victim(target::Architecture::X86_64, &[48]),
        VirtualRegisterId(2)
    );
}

#[test]
fn loop_aware_ranking_spills_cold_outer_value_before_hot_loop_accumulator() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        BlockPointDomain, LiveRangeEdgeConnector, LiveRangeFragment, VirtualOccurrence,
    };
    use semantic_vocabulary::BlockId;

    // CFG: block 0 (preheader) -> block 1 (loop header) -> block 2 (loop latch) -> block 1 (back-edge)
    //                                                    -> block 3 (exit)
    let mut ranges = split_ranges(&[], &[], &[(1, 2), (1, 3)]);
    ranges.block_domains = vec![
        BlockPointDomain {
            block: SelectedBlockId(0),
            source_block: BlockId::new(1).unwrap(),
            start: LiveRangePoint(0),
            end: LiveRangePoint(10),
        },
        BlockPointDomain {
            block: SelectedBlockId(1),
            source_block: BlockId::new(2).unwrap(),
            start: LiveRangePoint(10),
            end: LiveRangePoint(60),
        },
        BlockPointDomain {
            block: SelectedBlockId(2),
            source_block: BlockId::new(3).unwrap(),
            start: LiveRangePoint(60),
            end: LiveRangePoint(100),
        },
        BlockPointDomain {
            block: SelectedBlockId(3),
            source_block: BlockId::new(4).unwrap(),
            start: LiveRangePoint(100),
            end: LiveRangePoint(110),
        },
    ]
    .into();
    let back_edge = LiveRangeEdgeConnector {
        source: SelectedBlockId(2),
        terminator: SelectedInstructionId(99),
        polarity_ordinal: 0,
        psi_edge: None,
        target: SelectedBlockId(1),
    };
    let occ = |point: u32, access: RegisterOperandAccess| VirtualOccurrence {
        position: LivenessPosition(point),
        point: LiveRangePoint(point),
        instruction: SelectedInstructionId(point),
        operand: 0,
        access,
    };
    // Reg 1: failed hot loop accumulator (used/defined inside loop, long live range).
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(1),
        RegisterClassId(0),
        vec![
            occ(12, RegisterOperandAccess::Use),
            occ(20, RegisterOperandAccess::UseDef),
            occ(70, RegisterOperandAccess::Use),
        ],
        vec![
            LiveRangeFragment {
                block: SelectedBlockId(1),
                start: LiveRangePoint(10),
                end: LiveRangePoint(60),
            },
            LiveRangeFragment {
                block: SelectedBlockId(2),
                start: LiveRangePoint(60),
                end: LiveRangePoint(100),
            },
        ],
        vec![back_edge],
    );
    // Reg 2: loop-invariant value used once inside the loop.
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(2),
        RegisterClassId(0),
        vec![
            occ(2, RegisterOperandAccess::Def),
            occ(15, RegisterOperandAccess::Use),
        ],
        vec![
            LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(0),
                end: LiveRangePoint(10),
            },
            LiveRangeFragment {
                block: SelectedBlockId(1),
                start: LiveRangePoint(10),
                end: LiveRangePoint(60),
            },
        ],
        Vec::new(),
    );
    // Reg 3: cold outer value live-through the loop with ZERO uses inside the loop,
    // and fewer total live points than Reg 1.
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(3),
        RegisterClassId(0),
        vec![
            occ(4, RegisterOperandAccess::Def),
            occ(105, RegisterOperandAccess::Use),
        ],
        vec![
            LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(4),
                end: LiveRangePoint(10),
            },
            LiveRangeFragment {
                block: SelectedBlockId(3),
                start: LiveRangePoint(100),
                end: LiveRangePoint(106),
            },
        ],
        Vec::new(),
    );

    let index = BatchFunctionIndex::new(&ranges);
    let domains = [
        FailedDomain::in_function(0, &ranges, None, VirtualRegisterId(1)),
        FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(1)),
    ];
    for domain in domains {
        let mut roster = FunctionRoster::new(
            0,
            vec![
                (0, VirtualRegisterId(1)),
                (0, VirtualRegisterId(2)),
                (0, VirtualRegisterId(3)),
            ],
        );
        // 1st victim: cold outer Reg 3 (0 loop uses), NOT hot accumulator Reg 1.
        assert_eq!(
            select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
            Some((0, VirtualRegisterId(3)))
        );
        roster.remove_register(VirtualRegisterId(3));
        // 2nd victim: loop-invariant Reg 2 (1 loop use) before accumulator Reg 1 (4 loop uses).
        assert_eq!(
            select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
            Some((0, VirtualRegisterId(2)))
        );
        roster.remove_register(VirtualRegisterId(2));
        // 3rd victim: finally the hot accumulator Reg 1.
        assert_eq!(
            select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
            Some((0, VirtualRegisterId(1)))
        );
    }
}

#[test]
fn nested_loop_depth_and_deterministic_vreg_tie_breaking() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        BlockPointDomain, LiveRangeEdgeConnector, LiveRangeFragment, VirtualOccurrence,
    };
    use semantic_vocabulary::BlockId;

    // Outer loop: blocks 1..=4 (with continue 2->1 and latch 4->1 — same header, depth 1).
    // Inner loop: blocks 2..=3 (latch 3->2 — nested header, depth 2).
    let mut ranges = split_ranges(&[], &[], &[(1, 2), (1, 3), (1, 4)]);
    ranges.block_domains = (0..5)
        .map(|b| BlockPointDomain {
            block: SelectedBlockId(b),
            source_block: BlockId::new(u64::from(b) + 1).unwrap(),
            start: LiveRangePoint(b * 10),
            end: LiveRangePoint((b + 1) * 10),
        })
        .collect();
    let edge = |source: u32, target: u32| LiveRangeEdgeConnector {
        source: SelectedBlockId(source),
        terminator: SelectedInstructionId(source * 10 + 9),
        polarity_ordinal: 0,
        psi_edge: None,
        target: SelectedBlockId(target),
    };
    let occ = |point: u32| VirtualOccurrence {
        position: LivenessPosition(point),
        point: LiveRangePoint(point),
        instruction: SelectedInstructionId(point),
        operand: 0,
        access: RegisterOperandAccess::Use,
    };
    // Reg 1: inner-loop value (1 use in block 3 at depth 2 => weight 8).
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(1),
        RegisterClassId(0),
        vec![occ(35)],
        vec![LiveRangeFragment {
            block: SelectedBlockId(3),
            start: LiveRangePoint(30),
            end: LiveRangePoint(40),
        }],
        vec![edge(2, 1), edge(4, 1), edge(3, 2)],
    );
    // Reg 2: outer-loop value (3 uses in block 4 at depth 1 => weight 3 < 8).
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(2),
        RegisterClassId(0),
        vec![occ(41), occ(42), occ(43)],
        vec![LiveRangeFragment {
            block: SelectedBlockId(4),
            start: LiveRangePoint(40),
            end: LiveRangePoint(50),
        }],
        Vec::new(),
    );
    // Reg 3 & Reg 4: tied outer-loop values (both 1 use in block 4, same live points).
    for register in [3u32, 4u32] {
        push_virtual_range(
            &mut ranges,
            VirtualRegisterId(register),
            RegisterClassId(0),
            vec![occ(45)],
            vec![LiveRangeFragment {
                block: SelectedBlockId(4),
                start: LiveRangePoint(40),
                end: LiveRangePoint(50),
            }],
            Vec::new(),
        );
    }

    let index = BatchFunctionIndex::new(&ranges);
    let domain = FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(1));
    // Roster intentionally lists Reg 4 before Reg 3 to verify deterministic VirtualRegisterId tie-break.
    let mut roster = FunctionRoster::new(
        0,
        vec![
            (0, VirtualRegisterId(4)),
            (0, VirtualRegisterId(3)),
            (0, VirtualRegisterId(2)),
            (0, VirtualRegisterId(1)),
        ],
    );
    // Tied 1-use outer-loop candidates: VirtualRegisterId(3) beats VirtualRegisterId(4).
    assert_eq!(
        select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
        Some((0, VirtualRegisterId(3)))
    );
    roster.remove_register(VirtualRegisterId(3));
    assert_eq!(
        select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
        Some((0, VirtualRegisterId(4)))
    );
    roster.remove_register(VirtualRegisterId(4));
    // 3-use outer-loop Reg 2 (weight 3) beats 1-use inner-loop Reg 1 (weight 8).
    assert_eq!(
        select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
        Some((0, VirtualRegisterId(2)))
    );
    roster.remove_register(VirtualRegisterId(2));
    assert_eq!(
        select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
        Some((0, VirtualRegisterId(1)))
    );
}

#[test]
fn zero_relief_single_step_temp_loses_to_multi_step_loop_value() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        BlockPointDomain, LiveRangeEdgeConnector, LiveRangeFragment, VirtualOccurrence,
    };
    use semantic_vocabulary::BlockId;

    let mut ranges = split_ranges(&[], &[], &[(1, 2), (1, 3)]);
    ranges.block_domains = vec![BlockPointDomain {
        block: SelectedBlockId(0),
        source_block: BlockId::new(1).unwrap(),
        start: LiveRangePoint(0),
        end: LiveRangePoint(100),
    }]
    .into();
    let occ = |point: u32, access: RegisterOperandAccess| VirtualOccurrence {
        position: LivenessPosition(point),
        point: LiveRangePoint(point),
        instruction: SelectedInstructionId(point),
        operand: 0,
        access,
    };
    // Reg 1: failed domain with self back-edge so block 0 is depth 1.
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(1),
        RegisterClassId(0),
        vec![
            occ(2, RegisterOperandAccess::Def),
            occ(90, RegisterOperandAccess::Use),
        ],
        vec![LiveRangeFragment {
            block: SelectedBlockId(0),
            start: LiveRangePoint(2),
            end: LiveRangePoint(90),
        }],
        vec![LiveRangeEdgeConnector {
            source: SelectedBlockId(0),
            terminator: SelectedInstructionId(99),
            polarity_ordinal: 0,
            psi_edge: None,
            target: SelectedBlockId(0),
        }],
    );
    // Reg 2: zero-relief single-step temporary (adjacent def -> use, points == 2).
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(2),
        RegisterClassId(0),
        vec![
            occ(10, RegisterOperandAccess::Def),
            occ(11, RegisterOperandAccess::Use),
        ],
        vec![LiveRangeFragment {
            block: SelectedBlockId(0),
            start: LiveRangePoint(10),
            end: LiveRangePoint(12),
        }],
        Vec::new(),
    );
    // Reg 3: multi-step value with more loop uses than Reg 2.
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(3),
        RegisterClassId(0),
        vec![
            occ(5, RegisterOperandAccess::Def),
            occ(30, RegisterOperandAccess::Use),
            occ(60, RegisterOperandAccess::Use),
            occ(80, RegisterOperandAccess::Use),
        ],
        vec![LiveRangeFragment {
            block: SelectedBlockId(0),
            start: LiveRangePoint(5),
            end: LiveRangePoint(81),
        }],
        Vec::new(),
    );

    let index = BatchFunctionIndex::new(&ranges);
    let domain = FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(1));
    let roster = FunctionRoster::new(
        0,
        vec![(0, VirtualRegisterId(2)), (0, VirtualRegisterId(3))],
    );
    // Multi-step Reg 3 must be spilled before zero-relief single-step Reg 2.
    assert_eq!(
        select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
        Some((0, VirtualRegisterId(3)))
    );
}

#[test]
fn capped_span_protects_function_wide_hot_pointer_over_low_use_regional_value() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        BlockPointDomain, LiveRangeEdgeConnector, LiveRangeFragment, VirtualOccurrence,
    };
    use semantic_vocabulary::BlockId;

    let mut ranges = split_ranges(&[], &[], &[(1, 2), (1, 3)]);
    ranges.block_domains = vec![BlockPointDomain {
        block: SelectedBlockId(0),
        source_block: BlockId::new(1).unwrap(),
        start: LiveRangePoint(0),
        end: LiveRangePoint(6000),
    }]
    .into();
    let occ = |point: u32| VirtualOccurrence {
        position: LivenessPosition(point),
        point: LiveRangePoint(point),
        instruction: SelectedInstructionId(point),
        operand: 0,
        access: RegisterOperandAccess::Use,
    };
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(1),
        RegisterClassId(0),
        vec![occ(10), occ(20), occ(30), occ(40), occ(50), occ(60)],
        vec![LiveRangeFragment {
            block: SelectedBlockId(0),
            start: LiveRangePoint(0),
            end: LiveRangePoint(100),
        }],
        vec![LiveRangeEdgeConnector {
            source: SelectedBlockId(0),
            terminator: SelectedInstructionId(5999),
            polarity_ordinal: 0,
            psi_edge: None,
            target: SelectedBlockId(0),
        }],
    );
    // Reg 2: hot function-wide pointer (15 uses across 5000 live points).
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(2),
        RegisterClassId(0),
        (0..15).map(|i| occ(100 + i * 300)).collect(),
        vec![LiveRangeFragment {
            block: SelectedBlockId(0),
            start: LiveRangePoint(0),
            end: LiveRangePoint(5000),
        }],
        Vec::new(),
    );
    // Reg 3: regional low-use value (3 uses across 200 live points).
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(3),
        RegisterClassId(0),
        vec![occ(10), occ(100), occ(190)],
        vec![LiveRangeFragment {
            block: SelectedBlockId(0),
            start: LiveRangePoint(0),
            end: LiveRangePoint(200),
        }],
        Vec::new(),
    );

    let index = BatchFunctionIndex::new(&ranges);
    let domain = FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(1));
    let roster = FunctionRoster::new(
        0,
        vec![(0, VirtualRegisterId(2)), (0, VirtualRegisterId(3))],
    );
    // Regional 3-use Reg 3 must spill before 15-use function-wide hot pointer Reg 2.
    assert_eq!(
        select_roster_candidate(&pressure(0, 1), &roster, Some(&domain)),
        Some((0, VirtualRegisterId(3)))
    );
}

#[test]
fn natural_and_scc_loop_depth_avoids_state_machine_inflation() {
    use super::candidates::natural_and_scc_loop_depths;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedFunction, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionKind, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator,
    };
    use semantic_vocabulary::BlockId;
    use std::sync::Arc;
    use target::NativeTarget;

    // CFG:
    //   0 (entry) -> 1 (dispatch)
    //   1 (dispatch) -> 2 (state A), 3 (state B)
    //   2 (state A) -> 3 (state B), 1 (dispatch)
    //   3 (state B) -> 4 (inner loop), 2 (state A)
    //   4 (inner loop) -> 4 (self-loop), 1 (dispatch)
    //   5 (exit) unreachable from cycle? Let's make 1 -> 5 (exit) via 2->5? Keep 2-succ terminators:
    //   0 -> 1
    //   1 -> 2, 5 (exit)
    //   2 -> 3, 1
    //   3 -> 4, 2
    //   4 -> 4, 1
    //   5 -> return
    // Expected depths:
    //   0 (entry): 0
    //   1, 2, 3 (outer state machine): 1 (NOT inflated by 3->2 / 2->1 / 4->1!)
    //   4 (inner self-loop inside outer loop): 2
    //   5 (exit): 0
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let jump_row = env.constraint(keys.jump).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let make_succ = |target: u32| SelectedSuccessor {
        block: SelectedBlockId(target),
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(u64::from(target) + 1).unwrap()),
        source_target: BlockId::new(u64::from(target) + 1).unwrap(),
        work: Default::default(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
    };
    let jump_inst = |id: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::Jump,
        constraint: jump_row.key,
        operands: Default::default(),
        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
        clobbers: (jump_row.clobbers.as_slice()).into(),
        provenance: Default::default(),
    };
    let br_inst = |id: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::Jump,
        constraint: br_row.key,
        operands: Default::default(),
        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
        clobbers: (br_row.clobbers.as_slice()).into(),
        provenance: Default::default(),
    };
    let ret_inst = |id: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::ReturnUnit,
        constraint: ret_row.key,
        operands: Default::default(),
        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
        clobbers: (ret_row.clobbers.as_slice()).into(),
        provenance: Default::default(),
    };
    let blk = |id: u32, terminator: SelectedTerminator| SelectedBlock {
        id: SelectedBlockId(id),
        origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id) + 1).unwrap()),
        instructions: Vec::new(),
        terminator,
    };
    let blocks = vec![
        blk(
            0,
            SelectedTerminator::Jump {
                instruction: jump_inst(0),
                successor: make_succ(1),
            },
        ),
        blk(
            1,
            SelectedTerminator::ConditionalBranch {
                instruction: br_inst(1),
                when_nonzero: make_succ(2),
                when_zero: make_succ(5),
            },
        ),
        blk(
            2,
            SelectedTerminator::ConditionalBranch {
                instruction: br_inst(2),
                when_nonzero: make_succ(3),
                when_zero: make_succ(1),
            },
        ),
        blk(
            3,
            SelectedTerminator::ConditionalBranch {
                instruction: br_inst(3),
                when_nonzero: make_succ(4),
                when_zero: make_succ(2),
            },
        ),
        blk(
            4,
            SelectedTerminator::ConditionalBranch {
                instruction: br_inst(4),
                when_nonzero: make_succ(4),
                when_zero: make_succ(1),
            },
        ),
        blk(
            5,
            SelectedTerminator::Return {
                instruction: ret_inst(5),
                psi_return_edge: EdgeId::new(100).unwrap(),
            },
        ),
    ];
    let function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: blocks.into(),
    };
    let adj = vec![
        vec![1],
        vec![2, 5],
        vec![3, 1],
        vec![4, 2],
        vec![4, 1],
        vec![],
    ];
    let predecessors = vec![
        vec![],
        vec![0, 2, 4],
        vec![1, 3],
        vec![2],
        vec![3, 4],
        vec![1],
    ];
    let dom = crate::allocation::BlockDominance::of_function(0, &function).unwrap();
    let mut exits = Vec::new();
    let depths = natural_and_scc_loop_depths(6, &adj, &predecessors, Some(&dom), |src, tgt| {
        exits.push((src, tgt))
    });
    exits.sort_unstable();
    // 3 -> 4 leaves one inner loop and enters its sibling at the same depth.
    assert_eq!(exits, [(1, 5), (2, 1), (3, 4), (4, 1)]);
    // Block 0 (entry) and Block 5 (exit) are outside all loops.
    // Block 1 (dispatch) dominates 2, 3, 4 -> natural loop {1, 2, 3, 4} (depth 1).
    // Block 2 also dominates 3 -> back-edge 3->2 is a true nested natural loop {2, 3}.
    // Block 4 self-loops -> natural loop {4} (depth 2).
    assert_eq!(depths[0], 0);
    assert_eq!(depths[1], 1);
    assert_eq!(depths[2], 2);
    assert_eq!(depths[3], 2);
    assert_eq!(depths[4], 2);
    assert_eq!(depths[5], 0);

    // Irreducible multi-entry state machine: 0 -> {1, 2}, 1 <-> 2, neither dominates the other.
    // Tarjan SCC floor must assign depth 1 (not 0 and not inflated to 2).
    let irred_adj = vec![vec![1, 2], vec![2], vec![1]];
    let irred_preds = vec![vec![], vec![0, 2], vec![0, 1]];
    let irred_depths = natural_and_scc_loop_depths(3, &irred_adj, &irred_preds, None, |_, _| {});
    assert_eq!(irred_depths, vec![0, 1, 1]);
}

#[test]
fn cold_headroom_ranks_highest_degree_and_skips_loop_and_zero_relief_registers() {
    use super::selection::select_cold_headroom_candidates;
    use super::{BatchFunctionIndex, FunctionRoster};
    use selected_instructions::{BlockPointDomain, LiveRangeFragment, VirtualOccurrence};

    // Unsorted interference pairs exercise BatchFunctionIndex's per-row sort path.
    // v0 is the failed domain; v1 has degree 4 (cold), v2 has degree 2 (cold),
    // v3 is a zero-relief 1-step temp, v4 has loop uses in block 1 (depth 1).
    let mut ranges = split_ranges(
        &[],
        &[],
        &[(0, 4), (0, 1), (0, 3), (0, 2), (1, 6), (1, 5), (1, 2)],
    );
    ranges.block_domains = vec![
        BlockPointDomain {
            block: SelectedBlockId(0),
            source_block: semantic_vocabulary::BlockId::new(1).unwrap(),
            start: LiveRangePoint(0),
            end: LiveRangePoint(20),
        },
        BlockPointDomain {
            block: SelectedBlockId(1),
            source_block: semantic_vocabulary::BlockId::new(2).unwrap(),
            start: LiveRangePoint(20),
            end: LiveRangePoint(40),
        },
    ]
    .into();
    for (id, block, start, end) in [
        (0, 0, 0, 15),
        (1, 0, 0, 10),
        (2, 0, 0, 18),
        (3, 0, 4, 5),
        (4, 1, 20, 35),
        (5, 0, 0, 12),
        (6, 0, 0, 12),
    ] {
        push_virtual_range(
            &mut ranges,
            VirtualRegisterId(id),
            RegisterClassId(0),
            vec![VirtualOccurrence {
                position: LivenessPosition(start),
                point: LiveRangePoint(start),
                instruction: SelectedInstructionId(id),
                operand: 0,
                access: register_model::RegisterOperandAccess::Def,
            }],
            vec![LiveRangeFragment {
                block: SelectedBlockId(block),
                start: LiveRangePoint(start),
                end: LiveRangePoint(end),
            }],
            Vec::new(),
        );
    }
    let mut topology = super::candidates::LoopTopology::default();
    topology.depths = vec![0, 1];
    let depths = std::sync::Arc::new(topology);
    let index = BatchFunctionIndex::with_function_and_depths(&ranges, None, Some(&depths));
    let domain = FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(0));
    let mut roster = FunctionRoster::new(0, (0..=6).map(|id| (0, VirtualRegisterId(id))).collect());
    roster.remove_register(VirtualRegisterId(0));
    let picked = select_cold_headroom_candidates(&domain, &roster, 4);
    assert_eq!(
        picked,
        vec![(0, VirtualRegisterId(1)), (0, VirtualRegisterId(2))]
    );
}

#[test]
fn recovery_neighbors_match_both_directions_across_reused_rounds() {
    use super::candidates::{BatchFunctionIndex, BatchFunctionIndexScratch};

    let mut scratch = BatchFunctionIndexScratch::default();
    let pairs = [(3, 7), (3, 5), (1, 3), (2, 6), (2, 3), (1, 7), (0, 3)];
    for edges in [pairs.as_slice(), &pairs[1..3], &[], &pairs] {
        let ranges = split_ranges(&[], &[], edges);
        let graph =
            BatchFunctionIndex::build_reusing(&ranges, None, None, None, None, 1, &mut scratch);
        for register in 0..=8 {
            let mut expected = Vec::new();
            for &(lower, higher) in edges {
                if register == lower {
                    expected.push(VirtualRegisterId(higher));
                } else if register == higher {
                    expected.push(VirtualRegisterId(lower));
                }
            }
            expected.sort_unstable();
            let register = VirtualRegisterId(register);
            assert_eq!(graph.register_degree(register), expected.len());
            assert_eq!(graph.register_neighbors(register), expected);
        }
        scratch.recycle(graph);
    }
}

#[test]
fn x86_evex_vector_pressure_excludes_gprs_and_keeps_overlapping_vector_views() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_homes::FunctionAllocationLegality;
    use selected_instructions::LiveRangeFragment;

    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let physical = environment.physical();
    let model = physical.model();
    let views = ["xmm31", "rax", "ymm31", "xmm30"]
        .map(|name| model.views.iter().find(|view| &*view.name == name).unwrap());
    assert!(model.units.len() >= 162 && views[0].id.0 >= 128);
    assert!(views[0].units.iter().any(|unit| unit.0 >= 128));
    let machine = MachineId::new(1).unwrap();
    let mut ranges = split_ranges(&[], &[], &[(0, 1), (0, 2), (0, 3)]);
    for (index, view) in views.iter().enumerate() {
        push_virtual_range(
            &mut ranges,
            VirtualRegisterId(index as u32),
            view.class,
            Vec::new(),
            vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(0),
                end: LiveRangePoint(20),
            }],
            Vec::new(),
        );
    }
    let legality = FunctionAllocationLegality::from_register_spans(
        machine,
        views.iter().enumerate().map(|(index, view)| {
            let cands: std::sync::Arc<[register_model::RegisterViewId]> = vec![view.id].into();
            (
                VirtualRegisterId(index as u32),
                view.class,
                [0, 10]
                    .into_iter()
                    .map(|start| {
                        (
                            SelectedBlockId(0),
                            LiveRangePoint(start),
                            LiveRangePoint(start + 10),
                            std::sync::Arc::clone(&cands),
                        )
                    })
                    .collect(),
                Vec::new(),
                Vec::new(),
            )
        }),
    );
    let index = BatchFunctionIndex::with_function_legality_and_pressure(
        &ranges,
        None,
        Some(&legality),
        Some(physical),
        None,
        0,
    );
    let domain = FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(0));
    assert_eq!(
        domain.direct_pressure,
        [(VirtualRegisterId(0), 1), (VirtualRegisterId(2), 1)]
    );
    let roster = FunctionRoster::new(
        0,
        (1..4)
            .map(|register| (0, VirtualRegisterId(register)))
            .collect(),
    );
    assert_eq!(
        select_roster_candidate(&pressure(0, 0), &roster, Some(&domain)),
        Some((0, VirtualRegisterId(2)))
    );
}

#[test]
fn failed_domain_isolates_disjoint_physical_unit_classes_and_retains_cross_class_pending() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_environment::baseline_target_register_environment;
    use register_homes::FunctionAllocationLegality;
    use register_model::RegisterViewId;
    use selected_instructions::{LiveRangeFragment, LiveRangePoint, SelectedBlockId};
    use target::NativeTarget;

    let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    let physical = env.physical();
    let model = physical.model();

    let find_view = |name: &str| -> RegisterViewId {
        model
            .views
            .iter()
            .find(|view| &*view.name == name)
            .unwrap_or_else(|| panic!("missing AArch64 view `{name}`"))
            .id
    };
    let x0 = find_view("x0");
    let x19 = find_view("x19");
    let x20 = find_view("x20");
    let w19 = find_view("w19");
    let q0 = find_view("q0");
    let q1 = find_view("q1");
    let d0 = find_view("d0");

    let gpr_class = model.views[usize::from(x19.0)].class;
    let vec_class = model.views[usize::from(q0.0)].class;
    let f64_class = model.views[usize::from(d0.0)].class;

    // v0: failed callee-saved GPR (`x19`, `x20`)
    // v1: short-lived VECTOR128 (`q0`, `q1`) interfering with v0 (disjoint units)
    // v2: call-argument GPR pinned to `x0` interfering with v0 (disjoint units)
    // v3: interfering callee-saved GPR (`x19`, `x20`)
    // v4: interfering 32-bit GPR (`w19`, shares physical unit with `x19`)
    // v5: interfering FLOAT64 (`d0`, shares physical unit with `q0`, disjoint from GPR)
    let mut ranges = split_ranges(
        &[],
        &[],
        &[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5)],
    );
    for (id, class, end) in [
        (0, gpr_class, 20),
        (1, vec_class, 6),
        (2, gpr_class, 6),
        (3, gpr_class, 20),
        (4, gpr_class, 16),
        (5, f64_class, 12),
    ] {
        push_virtual_range(
            &mut ranges,
            VirtualRegisterId(id),
            class,
            Vec::new(),
            vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(0),
                end: LiveRangePoint(end),
            }],
            Vec::new(),
        );
    }

    let make_legality = |id: u32, class: RegisterClassId, mut views: Vec<RegisterViewId>| {
        views.sort_unstable();
        (
            VirtualRegisterId(id),
            class,
            vec![(
                SelectedBlockId(0),
                LiveRangePoint(0),
                LiveRangePoint(20),
                views.into(),
            )],
            Vec::new(),
            Vec::new(),
        )
    };
    let legality = FunctionAllocationLegality::from_register_spans(
        MachineId::new(1).unwrap(),
        [
            make_legality(0, gpr_class, vec![x19, x20]),
            make_legality(1, vec_class, vec![q0, q1]),
            make_legality(2, gpr_class, vec![x0]),
            make_legality(3, gpr_class, vec![x19, x20]),
            make_legality(4, gpr_class, vec![w19]),
            make_legality(5, f64_class, vec![d0]),
        ],
    );

    let index = BatchFunctionIndex::with_function_legality_and_pressure(
        &ranges,
        None,
        Some(&legality),
        Some(physical),
        None,
        0,
    );

    // Positive: callee-saved GPR failure excludes VECTOR128 (v1), pinned x0 (v2),
    // and FLOAT64 (v5), while retaining overlapping GPR64 (v3) and GPR32 (v4).
    let gpr_domain = FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(0));
    let gpr_direct: Vec<VirtualRegisterId> =
        gpr_domain.direct_pressure.iter().map(|&(r, _)| r).collect();
    assert_eq!(
        gpr_direct,
        vec![
            VirtualRegisterId(0),
            VirtualRegisterId(3),
            VirtualRegisterId(4),
        ]
    );

    // Even when VECTOR128 (v1) and pinned x0 (v2) are in the roster, GPR spill
    // selection must never pick them.
    let roster = FunctionRoster::new(
        0,
        vec![
            (0, VirtualRegisterId(1)),
            (0, VirtualRegisterId(2)),
            (0, VirtualRegisterId(3)),
            (0, VirtualRegisterId(5)),
        ],
    );
    let gpr_failure = crate::allocation::RegisterHomeError::NoCompatibleHome {
        function: 0,
        register: 0,
    };
    assert_eq!(
        select_roster_candidate(&gpr_failure, &roster, Some(&gpr_domain)),
        Some((0, VirtualRegisterId(3)))
    );

    // Spilling a GPR (v3) that live-range-overlaps a pending VECTOR128 failure (v1)
    // must NOT drop the pending VECTOR128 failure as relieved.
    let mut pending = vec![crate::allocation::RegisterHomeError::NoCompatibleHome {
        function: 0,
        register: 1,
    }];
    gpr_domain.retain_unrelieved(VirtualRegisterId(3), &mut pending);
    assert_eq!(pending.len(), 1);

    // Counterpart: a VECTOR128 failure (v1) excludes GPRs (v0, v3) and includes
    // overlapping FLOAT64 (v5, shares V0 unit with q0).
    let vec_domain = FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(1));
    let vec_direct: Vec<VirtualRegisterId> =
        vec_domain.direct_pressure.iter().map(|&(r, _)| r).collect();
    assert_eq!(vec_direct, vec![VirtualRegisterId(1), VirtualRegisterId(5)]);
}

#[test]
fn callee_saved_shortage_prefers_constrained_competitor_over_caller_saved_temp() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_homes::FunctionAllocationLegality;
    use register_model::{RegisterOperandAccess, RegisterViewId};
    use selected_instructions::{
        LiveRangeFragment, LiveRangePoint, LivenessPosition, SelectedBlockId,
        SelectedInstructionId, VirtualOccurrence,
    };

    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .expect("baseline macos_arm64 register environment");
    let physical = environment.physical();
    let model = physical.model();
    let find_view = |name: &str| -> RegisterViewId {
        model
            .views
            .iter()
            .find(|view| &*view.name == name)
            .unwrap_or_else(|| panic!("missing AArch64 view `{name}`"))
            .id
    };
    let x0 = find_view("x0");
    let x19 = find_view("x19");
    let x20 = find_view("x20");
    let gpr64 = model.views[usize::from(x0.0)].class;

    let make_occurrence = |point: u32, access: RegisterOperandAccess| VirtualOccurrence {
        position: LivenessPosition(point),
        point: LiveRangePoint(point),
        instruction: SelectedInstructionId(point),
        operand: 0,
        access,
    };
    // v0 (failed) and v1 (constrained competitor) cross a call and are restricted
    // to callee-saved views {x19, x20}. v1 has an extra occurrence (3 total).
    // v2 is a short caller-saved temp with {x0, x19, x20} and only 2 occurrences
    // (extra_occurrences = 0). Spilling v2 cannot free x19/x20 for v0, so v1
    // must be chosen ahead of v2.
    let mut ranges = split_ranges(&[], &[], &[(0, 1), (0, 2), (1, 2)]);
    for (id, start, end, extra_occ) in [(0, 0, 10, false), (1, 0, 10, true), (2, 2, 6, false)] {
        let mut occurrences = vec![
            make_occurrence(start, RegisterOperandAccess::Def),
            make_occurrence(end, RegisterOperandAccess::Use),
        ];
        if extra_occ {
            occurrences.push(make_occurrence(start + 1, RegisterOperandAccess::Use));
        }
        push_virtual_range(
            &mut ranges,
            VirtualRegisterId(id),
            gpr64,
            occurrences,
            vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(start),
                end: LiveRangePoint(end),
            }],
            Vec::new(),
        );
    }

    let make_legality = |id: u32, mut candidates: Vec<RegisterViewId>| {
        candidates.sort_unstable();
        (
            VirtualRegisterId(id),
            gpr64,
            vec![(
                SelectedBlockId(0),
                LiveRangePoint(0),
                LiveRangePoint(10),
                candidates.into(),
            )],
            Vec::new(),
            Vec::new(),
        )
    };
    let legality = FunctionAllocationLegality::from_register_spans(
        MachineId::new(1).unwrap(),
        [
            make_legality(0, vec![x19, x20]),
            make_legality(1, vec![x19, x20]),
            make_legality(2, vec![x0, x19, x20]),
        ],
    );

    let index = BatchFunctionIndex::with_function_legality_and_pressure(
        &ranges,
        None,
        Some(&legality),
        Some(physical),
        None,
        0,
    );
    let domain = FailedDomain::in_function(0, &ranges, Some(&index), VirtualRegisterId(0));
    let roster = FunctionRoster::new(
        0,
        vec![(0, VirtualRegisterId(1)), (0, VirtualRegisterId(2))],
    );
    let failure = crate::allocation::RegisterHomeError::NoCompatibleHome {
        function: 0,
        register: 0,
    };

    assert_eq!(
        select_roster_candidate(&failure, &roster, Some(&domain)),
        Some((0, VirtualRegisterId(1))),
        "constrained callee-saved competitor v1 must be spilled before wide-domain temp v2"
    );

    // Fallback: once constrained competitors are exhausted, wide-domain v2 remains selectable.
    let fallback_roster = FunctionRoster::new(0, vec![(0, VirtualRegisterId(2))]);
    assert_eq!(
        select_roster_candidate(&failure, &fallback_roster, Some(&domain)),
        Some((0, VirtualRegisterId(2)))
    );
}

#[test]
fn empirical_pgo_weights_hot_acyclic_registers_above_cold_registers() {
    use super::BatchFunctionIndex;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{BlockPointDomain, LiveRangeFragment, VirtualOccurrence};

    let make_occurrence = |point: u32, access: RegisterOperandAccess| VirtualOccurrence {
        position: LivenessPosition(point),
        point: LiveRangePoint(point),
        instruction: SelectedInstructionId(point),
        operand: 0,
        access,
    };
    let mut ranges = split_ranges(&[], &[], &[(0, 1)]);
    ranges.machine = MachineId::new(42).unwrap();
    ranges.block_domains = vec![
        BlockPointDomain {
            block: SelectedBlockId(0),
            source_block: semantic_vocabulary::BlockId::new(1).unwrap(),
            start: LiveRangePoint(0),
            end: LiveRangePoint(10),
        },
        BlockPointDomain {
            block: SelectedBlockId(1),
            source_block: semantic_vocabulary::BlockId::new(2).unwrap(),
            start: LiveRangePoint(10),
            end: LiveRangePoint(20),
        },
        BlockPointDomain {
            block: SelectedBlockId(2),
            source_block: semantic_vocabulary::BlockId::new(3).unwrap(),
            start: LiveRangePoint(20),
            end: LiveRangePoint(30),
        },
    ]
    .into();
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(0),
        RegisterClassId(0),
        vec![
            make_occurrence(12, RegisterOperandAccess::Def),
            make_occurrence(14, RegisterOperandAccess::Use),
        ],
        vec![LiveRangeFragment {
            block: SelectedBlockId(1),
            start: LiveRangePoint(10),
            end: LiveRangePoint(18),
        }],
        Vec::new(),
    );
    push_virtual_range(
        &mut ranges,
        VirtualRegisterId(1),
        RegisterClassId(0),
        vec![
            make_occurrence(22, RegisterOperandAccess::Def),
            make_occurrence(24, RegisterOperandAccess::Use),
        ],
        vec![LiveRangeFragment {
            block: SelectedBlockId(2),
            start: LiveRangePoint(20),
            end: LiveRangePoint(28),
        }],
        Vec::new(),
    );
    // Block 1 is empirically hot (10_000); Block 2 is empirically cold (1).
    let pgo = optimization_core::PgoProfile::parse("42 0 1 10000\n42 0 2 1\n").unwrap();
    let index = BatchFunctionIndex::with_function_legality_pressure_and_pgo(
        &ranges,
        None,
        None,
        None,
        None,
        0,
        Some(&pgo),
    );
    let hot_weight = index.loop_uses_of(&ranges, VirtualRegisterId(0));
    let cold_weight = index.loop_uses_of(&ranges, VirtualRegisterId(1));
    assert!(
        hot_weight > cold_weight && cold_weight == 0,
        "expected hot acyclic register ({hot_weight}) to outweigh cold register ({cold_weight})"
    );
}
