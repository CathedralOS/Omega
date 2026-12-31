// Differential tests compare the bitset sweep with independent fragment-pair checks.

use super::*;
use selected_instructions::{LiveRangePoint, LiveRangeSlice, VirtualRegisterId};

fn pack(
    items: Vec<(u32, Vec<LiveRangeFragment>)>,
) -> (Vec<VirtualLiveRange>, Vec<LiveRangeFragment>) {
    let mut rows = Vec::with_capacity(items.len());
    let mut slab = Vec::new();
    for (id, fragments) in items {
        let start = slab.len();
        slab.extend(fragments);
        rows.push(VirtualLiveRange {
            virtual_register: VirtualRegisterId(id),
            class: register_model::RegisterClassId(0),
            occurrences: LiveRangeSlice::EMPTY,
            fixed_constraints: LiveRangeSlice::EMPTY,
            fragments: LiveRangeSlice::from_parts(start, slab.len() - start),
            edge_connectors: LiveRangeSlice::EMPTY,
        });
    }
    (rows, slab)
}

fn expected(rows: &[VirtualLiveRange], slab: &[LiveRangeFragment]) -> Vec<VirtualInterference> {
    let mut pairs = Vec::new();
    for (lower, left) in rows.iter().enumerate() {
        for right in rows.iter().skip(lower + 1) {
            if slab[left.fragments.as_range()].iter().any(|left| {
                left.start < left.end
                    && slab[right.fragments.as_range()].iter().any(|right| {
                        right.start < right.end
                            && left.block == right.block
                            && left.start < right.end
                            && right.start < left.end
                    })
            }) {
                pairs.push(VirtualInterference {
                    lower: left.virtual_register,
                    higher: right.virtual_register,
                });
            }
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

#[test]
fn sweep_matches_every_row_pair() {
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut next = |bound: u32| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % u64::from(bound)) as u32
    };
    for _ in 0..200 {
        let items = (0..next(24) + 1)
            .map(|row| {
                let fragments = (0..next(5))
                    .map(|_| {
                        let start = next(40);
                        LiveRangeFragment {
                            block: SelectedBlockId(next(3) * 100_003),
                            start: LiveRangePoint(start),
                            end: LiveRangePoint(start + next(12)),
                        }
                    })
                    .collect::<Vec<_>>();
                (row * 100_003, fragments)
            })
            .collect::<Vec<_>>();
        let (rows, slab) = pack(items);
        assert_eq!(
            interference(&rows, &slab).iter().collect::<Vec<_>>(),
            expected(&rows, &slab)
        );
        let mut dense_slab = slab.clone();
        for fragment in &mut dense_slab {
            fragment.block.0 %= 3;
        }
        assert_eq!(
            interference(&rows, &dense_slab).iter().collect::<Vec<_>>(),
            expected(&rows, &dense_slab)
        );
        let reversed = rows.into_iter().rev().collect::<Vec<_>>();
        assert_eq!(
            interference(&reversed, &slab).iter().collect::<Vec<_>>(),
            expected(&reversed, &slab)
        );
    }
    let fragments = vec![
        LiveRangeFragment {
            block: SelectedBlockId(u32::MAX),
            start: LiveRangePoint(0),
            end: LiveRangePoint(10),
        };
        128
    ];
    let (rows, slab) = pack(vec![
        (u32::MAX, fragments.clone()),
        (0, fragments.clone()),
        (u32::MAX, fragments),
        (9, Vec::new()),
    ]);
    assert_eq!(
        interference(&rows, &slab).iter().collect::<Vec<_>>(),
        expected(&rows, &slab)
    );
    assert!(interference(&[], &[]).is_empty());
}

#[test]
fn bitset_domains_match_every_row_pair() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |bound: u32| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % u64::from(bound)) as u32
    };
    let domains = (0..5u32)
        .map(|b| BlockPointDomain {
            block: SelectedBlockId(b),
            source_block: semantic_vocabulary::BlockId::new(u64::from(b) + 1).unwrap(),
            start: LiveRangePoint(b * 40),
            end: LiveRangePoint((b + 1) * 40),
        })
        .collect::<Vec<_>>();
    for _ in 0..40 {
        let num_rows = 70 + next(30);
        let items = (0..num_rows)
            .map(|row| {
                let mut fragments = Vec::new();
                for domain in &domains {
                    let kind = next(4);
                    if kind == 0 {
                        fragments.push(LiveRangeFragment {
                            block: domain.block,
                            start: domain.start,
                            end: domain.end,
                        });
                    } else if kind == 1 {
                        let off = next(30);
                        let len = next(15);
                        fragments.push(LiveRangeFragment {
                            block: domain.block,
                            start: LiveRangePoint(domain.start.0 + off),
                            end: LiveRangePoint((domain.start.0 + off + len).min(domain.end.0)),
                        });
                    }
                }
                (row * 3 + 1, fragments)
            })
            .collect::<Vec<_>>();
        let (rows, slab) = pack(items);
        assert_eq!(
            InterferenceScratch::default()
                .compute(&rows, &slab)
                .iter()
                .collect::<Vec<_>>(),
            expected(&rows, &slab)
        );
        let reversed = rows.into_iter().rev().collect::<Vec<_>>();
        assert_eq!(
            InterferenceScratch::default()
                .compute(&reversed, &slab)
                .iter()
                .collect::<Vec<_>>(),
            expected(&reversed, &slab)
        );
    }
}

#[test]
fn popcount_matches_materialized_and_independent_cfg_overlaps() {
    use super::super::scalar::{ScalarBlock, ScalarInstruction, compute_scalar_ranges};
    use semantic_vocabulary::{BlockId, MachineId, ValueId};
    let block = |id| BlockId::new(id).unwrap();
    let value = |id| ValueId::new(id).unwrap();
    let mut scratch = InterferenceScratch::default();
    // 1 -> 3 is critical. The loop adds the critical backedge 3 -> 2.
    // Live-through parameters overlap in multiple blocks. A dying input
    // at the call has exactly the same end point as the result's start.
    for (parameters, backedge) in [(130, true), (3, false), (64, true), (1, false)] {
        let live: Vec<_> = (1..=parameters).map(value).collect();
        let argument = value(parameters + 1);
        let result = value(parameters + 2);
        let blocks = [
            ScalarBlock {
                source: block(1),
                parameters: live.clone(),
                instructions: vec![
                    ScalarInstruction {
                        reads: vec![],
                        write: Some(argument),
                        call: false,
                    },
                    ScalarInstruction {
                        reads: vec![argument],
                        write: Some(result),
                        call: true,
                    },
                ],
                successors: vec![block(2), block(3)],
            },
            ScalarBlock {
                source: block(2),
                parameters: vec![],
                instructions: vec![ScalarInstruction {
                    reads: vec![result],
                    write: None,
                    call: false,
                }],
                successors: vec![block(3)],
            },
            ScalarBlock {
                source: block(3),
                parameters: vec![],
                instructions: vec![ScalarInstruction {
                    reads: live,
                    write: None,
                    call: false,
                }],
                successors: if backedge {
                    vec![block(2), block(4)]
                } else {
                    vec![block(4)]
                },
            },
            ScalarBlock {
                source: block(4),
                parameters: vec![],
                instructions: vec![],
                successors: vec![],
            },
        ];
        let ranges = compute_scalar_ranges(
            MachineId::new(1).unwrap(),
            &blocks,
            register_model::RegisterClassId(0),
        )
        .unwrap()
        .ranges;
        let rows = &ranges.virtual_registers;
        let fragments = &ranges.virtual_fragments;
        scratch.sweep(rows, fragments, false);
        let graph = scratch.view(rows);
        let reference = expected(rows, fragments);
        assert_eq!(graph.pair_count(), ranges.interference.len());
        assert_eq!(graph.pair_count(), reference.len());
        assert_eq!(graph.iter().collect::<Vec<_>>(), reference);
        assert!(reference.iter().all(|&edge| graph.contains(edge)));
        assert!(!graph.contains(VirtualInterference {
            lower: VirtualRegisterId(parameters as u32),
            higher: VirtualRegisterId(parameters as u32 + 1),
        }));
    }
}

#[test]
fn tiled_sweep_matches_reference_across_multi_tile_boundaries() {
    let mut rows = Vec::new();
    let mut fragments = Vec::new();
    let total_registers = 580u32;
    for reg in 0..total_registers {
        let start = fragments.len();
        let block = SelectedBlockId(reg % 4);
        let base_point = (reg % 4) * 2000;
        let frag_start = base_point + (reg / 4) * 2;
        let frag_end = frag_start + 120;
        fragments.push(LiveRangeFragment {
            block,
            start: LiveRangePoint(frag_start),
            end: LiveRangePoint(frag_end),
        });
        rows.push(VirtualLiveRange {
            virtual_register: VirtualRegisterId(reg),
            class: register_model::RegisterClassId(0),
            occurrences: LiveRangeSlice::EMPTY,
            fixed_constraints: LiveRangeSlice::EMPTY,
            fragments: LiveRangeSlice::from_parts(start, 1),
            edge_connectors: LiveRangeSlice::EMPTY,
        });
    }
    let mut scratch = InterferenceScratch::default();
    scratch.sweep(&rows, &fragments, false);
    let view = scratch.view(&rows);
    let reference = expected(&rows, &fragments);
    assert_eq!(view.pair_count(), reference.len());
    assert_eq!(view.iter().collect::<Vec<_>>(), reference);
    let materialized = view.materialize();
    assert_eq!(materialized.iter().collect::<Vec<_>>(), reference);
}

#[test]
fn direct_backward_interference_matches_fragment_sweep_across_word_boundaries() {
    use crate::dataflow::live_ranges::compute::FromFlowScratch;
    use crate::dataflow::liveness::compute::{
        FlowScratch, compute_function_flow_compact_into, recycle_function_flow,
    };
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand,
        SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ScalarType, ValueId};
    use std::sync::Arc;

    let class = RegisterClassId(0);
    let u64_type = ScalarType::boolean_storage_type(64).unwrap();
    let make_op = |operand: u16, reg: u32, access| SelectedOperand {
        operand,
        virtual_register: VirtualRegisterId(reg),
        access,
        class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let make_inst = |id: u32, kind, operands: Vec<SelectedOperand>| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: RegisterConstraintKey::instruction(0),
        operands: operands.into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mut flow_scratch = FlowScratch::default();
    let mut from_flow = FromFlowScratch::default();
    for vreg_count in [2u32, 63, 64, 65, 130] {
        let virtual_registers: Vec<_> = (0..vreg_count)
            .map(|id| VirtualRegister {
                id: VirtualRegisterId(id),
                scalar_type: u64_type,
                class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(id as u64 + 1).unwrap(),
                    parameter_index: id as usize,
                },
                definition_site: None,
                entry_fixed_view: None,
            })
            .collect();
        let mut instructions = Vec::new();
        let mut next_id = 1u32;
        for reg in 1..vreg_count {
            if reg % 5 == 0 {
                instructions.push(make_inst(
                    next_id,
                    SelectedInstructionKind::CopyI64,
                    vec![
                        make_op(0, reg - 1, RegisterOperandAccess::Use),
                        make_op(1, reg, RegisterOperandAccess::Def),
                    ],
                ));
            } else {
                instructions.push(make_inst(
                    next_id,
                    SelectedInstructionKind::WrappingAddI64,
                    vec![
                        make_op(0, reg - 1, RegisterOperandAccess::Use),
                        make_op(1, 0, RegisterOperandAccess::Use),
                        make_op(2, reg, RegisterOperandAccess::Def),
                    ],
                ));
            }
            next_id += 1;
        }
        let blocks = vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                psi_return_edge: EdgeId::new(1).unwrap(),
                instruction: make_inst(
                    next_id,
                    SelectedInstructionKind::ReturnScalar,
                    vec![make_op(0, vreg_count - 1, RegisterOperandAccess::Use)],
                ),
            },
        }];
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: vec![],
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        };
        let mut flow = flow_scratch.take_flow();
        compute_function_flow_compact_into(&mut flow, 0, &function, None, &mut flow_scratch)
            .unwrap();
        let ranges = from_flow
            .compute_function_with_unit_filter(0, &function, &flow, None, None, true)
            .unwrap();
        let direct_pairs: Vec<_> = from_flow.interference(&ranges).iter().collect();
        let direct_mat = from_flow.interference(&ranges).materialize();

        let mut sweep_scratch = InterferenceScratch::default();
        sweep_scratch.build(CopyEquivalenceInputs {
            selected: &function,
            virtual_rows: &ranges.virtual_registers,
            virtual_occurrences: &ranges.virtual_occurrences,
            virtual_fixed_constraints: &ranges.virtual_fixed_constraints,
            virtual_fragments: &ranges.virtual_fragments,
            block_domains: &ranges.block_domains,
            edge_transfers: &ranges.edge_transfers,
        });
        let sweep_pairs: Vec<_> = sweep_scratch
            .view(&ranges.virtual_registers)
            .iter()
            .collect();
        assert_eq!(direct_pairs, sweep_pairs, "vreg_count={vreg_count}");
        assert_eq!(
            direct_mat.iter().collect::<Vec<_>>(),
            sweep_pairs,
            "materialize vreg_count={vreg_count}"
        );
        recycle_function_flow(&mut flow_scratch, flow);
    }
}
