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
    let mut domain = FailedDomain::in_function(2, &ranges, VirtualRegisterId(9));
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

fn split_ranges(
    ties: &[(u32, u32)],
    transfers: &[(u32, u32)],
    interference: &[(u32, u32)],
) -> FunctionLiveRanges {
    FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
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
    let domain = FailedDomain::in_function(0, &ranges, VirtualRegisterId(0));
    assert!(domain.relief(0, VirtualRegisterId(7)) > 0);
    assert_eq!(domain.relief(0, VirtualRegisterId(5)), 0);
    assert_eq!(domain.relief(1, VirtualRegisterId(7)), 0);

    let ranges = split_ranges(&[(0, 1), (7, 8)], &[(8, 9)], &[(1, 7), (1, 8)]);
    let domain = FailedDomain::in_function(0, &ranges, VirtualRegisterId(0));
    assert_eq!(domain.relief(0, VirtualRegisterId(9)), 1);
    assert_eq!(domain.relief(0, VirtualRegisterId(7)), 1);
    assert_eq!(domain.relief(0, VirtualRegisterId(5)), 0);
}

#[test]
fn direct_pressure_precedes_longer_peers_without_excluding_them() {
    use selected_instructions::{LiveRangeFragment, VirtualLiveRange};
    let mut ranges = split_ranges(&[], &[(8, 9)], &[(0, 7), (0, 8)]);
    for (register, length) in [(7, 2), (9, 200), (10, 2)] {
        ranges.virtual_registers.push(VirtualLiveRange {
            virtual_register: VirtualRegisterId(register),
            class: RegisterClassId(0),
            occurrences: Vec::new(),
            fixed_constraints: Vec::new(),
            fragments: vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(0),
                end: LiveRangePoint(length),
            }],
            edge_connectors: Vec::new(),
        });
    }
    ranges.interference.push(VirtualInterference {
        lower: VirtualRegisterId(0),
        higher: VirtualRegisterId(10),
    });
    let domain = FailedDomain::in_function(0, &ranges, VirtualRegisterId(0));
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
    let domain = FailedDomain::in_function(0, &ranges, VirtualRegisterId(0));
    assert_eq!(domain.relief(0, VirtualRegisterId(9)), 3);
    assert_eq!(domain.relief(0, VirtualRegisterId(1)), 1);
    assert_eq!(domain.relief(0, VirtualRegisterId(2)), 1);
}

#[test]
fn pressure_batch_defers_shared_and_interfering_regions_but_keeps_disjoint_ones() {
    let ranges = split_ranges(&[(0, 1), (7, 8)], &[(8, 9)], &[(1, 7), (9, 12)]);
    let domain = FailedDomain::in_function(2, &ranges, VirtualRegisterId(0));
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
fn rewriting_unplaced_component_retains_interfering_pressure_in_order() {
    use super::BatchFunctionIndex;
    let ranges = split_ranges(&[(0, 1), (7, 8)], &[], &[(1, 7)]);
    let index = BatchFunctionIndex::new(&ranges);
    let domains = [
        FailedDomain::in_function(2, &ranges, VirtualRegisterId(0)),
        FailedDomain::in_function_indexed(2, &ranges, &index, VirtualRegisterId(0)),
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
fn unplaced_component_precedes_neighbors_and_falls_back_after_retirement() {
    use super::{FunctionRoster, select_roster_candidate};
    let ranges = split_ranges(&[(9, 10)], &[], &[(7, 9)]);
    let domain = FailedDomain::in_function(2, &ranges, VirtualRegisterId(9));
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
fn loop_aware_ranking_spills_cold_outer_value_before_hot_loop_accumulator() {
    use super::{BatchFunctionIndex, FunctionRoster, select_roster_candidate};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        BlockPointDomain, LiveRangeEdgeConnector, LiveRangeFragment, VirtualLiveRange,
        VirtualOccurrence,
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
    ];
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
    ranges.virtual_registers.push(VirtualLiveRange {
        virtual_register: VirtualRegisterId(1),
        class: RegisterClassId(0),
        occurrences: vec![
            occ(12, RegisterOperandAccess::Use),
            occ(20, RegisterOperandAccess::UseDef),
            occ(70, RegisterOperandAccess::Use),
        ],
        fixed_constraints: Vec::new(),
        fragments: vec![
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
        edge_connectors: vec![back_edge],
    });
    // Reg 2: loop-invariant value used once inside the loop.
    ranges.virtual_registers.push(VirtualLiveRange {
        virtual_register: VirtualRegisterId(2),
        class: RegisterClassId(0),
        occurrences: vec![
            occ(2, RegisterOperandAccess::Def),
            occ(15, RegisterOperandAccess::Use),
        ],
        fixed_constraints: Vec::new(),
        fragments: vec![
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
        edge_connectors: Vec::new(),
    });
    // Reg 3: cold outer value live-through the loop with ZERO uses inside the loop,
    // and fewer total live points than Reg 1.
    ranges.virtual_registers.push(VirtualLiveRange {
        virtual_register: VirtualRegisterId(3),
        class: RegisterClassId(0),
        occurrences: vec![
            occ(4, RegisterOperandAccess::Def),
            occ(105, RegisterOperandAccess::Use),
        ],
        fixed_constraints: Vec::new(),
        fragments: vec![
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
        edge_connectors: Vec::new(),
    });

    let index = BatchFunctionIndex::new(&ranges);
    let domains = [
        FailedDomain::in_function(0, &ranges, VirtualRegisterId(1)),
        FailedDomain::in_function_indexed(0, &ranges, &index, VirtualRegisterId(1)),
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
        BlockPointDomain, LiveRangeEdgeConnector, LiveRangeFragment, VirtualLiveRange,
        VirtualOccurrence,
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
    ranges.virtual_registers.push(VirtualLiveRange {
        virtual_register: VirtualRegisterId(1),
        class: RegisterClassId(0),
        occurrences: vec![occ(35)],
        fixed_constraints: Vec::new(),
        fragments: vec![LiveRangeFragment {
            block: SelectedBlockId(3),
            start: LiveRangePoint(30),
            end: LiveRangePoint(40),
        }],
        edge_connectors: vec![edge(2, 1), edge(4, 1), edge(3, 2)],
    });
    // Reg 2: outer-loop value (3 uses in block 4 at depth 1 => weight 3 < 8).
    ranges.virtual_registers.push(VirtualLiveRange {
        virtual_register: VirtualRegisterId(2),
        class: RegisterClassId(0),
        occurrences: vec![occ(41), occ(42), occ(43)],
        fixed_constraints: Vec::new(),
        fragments: vec![LiveRangeFragment {
            block: SelectedBlockId(4),
            start: LiveRangePoint(40),
            end: LiveRangePoint(50),
        }],
        edge_connectors: Vec::new(),
    });
    // Reg 3 & Reg 4: tied outer-loop values (both 1 use in block 4, same live points).
    for reg in [4u32, 3u32] {
        ranges.virtual_registers.push(VirtualLiveRange {
            virtual_register: VirtualRegisterId(reg),
            class: RegisterClassId(0),
            occurrences: vec![occ(45)],
            fixed_constraints: Vec::new(),
            fragments: vec![LiveRangeFragment {
                block: SelectedBlockId(4),
                start: LiveRangePoint(40),
                end: LiveRangePoint(50),
            }],
            edge_connectors: Vec::new(),
        });
    }

    let index = BatchFunctionIndex::new(&ranges);
    let domain = FailedDomain::in_function_indexed(0, &ranges, &index, VirtualRegisterId(1));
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
