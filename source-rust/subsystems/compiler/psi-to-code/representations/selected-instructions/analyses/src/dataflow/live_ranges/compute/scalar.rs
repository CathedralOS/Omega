// Computes single-class SSA scalar live ranges, call-crossing flags, and interference from `ScalarBlock`s with explicit parallel edge copies.

use register_model::RegisterClassId;
use selected_instructions::{
    BlockPointDomain, FunctionLiveRanges, LiveRangeFragment, LiveRangePoint, SelectedBlockId,
    VirtualLiveRange, VirtualRegisterId,
};
use semantic_vocabulary::{BlockId, MachineId, ValueId};

/// Supply blocks in increasing source identity order, as in the input function.
#[derive(Debug, Clone)]
pub struct ScalarBlock {
    pub source: BlockId, // Must be strictly increasing across the slice; successors resolve via binary search.
    pub parameters: Vec<ValueId>, // Simultaneous definitions at block entry (`point = 0`).
    pub instructions: Vec<ScalarInstruction>,
    pub successors: Vec<BlockId>,
}

#[derive(Debug, Clone)]
pub struct ScalarInstruction {
    pub reads: Vec<ValueId>,
    pub write: Option<ValueId>,
    pub call: bool, // Marks a call boundary separating argument reads from result writes.
}

/// Dense virtual register indices address all three tables in value order.
pub struct ScalarRanges {
    pub values: Vec<ValueId>, // Sorted, unique SSA value IDs; index `i` maps to `VirtualRegisterId(i)`.
    pub crosses_call: Vec<bool>, // Parallel to `values`; true iff any fragment strictly straddles a call point.
    pub ranges: FunctionLiveRanges,
}

/// Register IDs are dense indices into the returned, value-sorted name table.
/// Each operation reads before writing, so a dying input can supply the result
/// register. Even unused definitions need a home for the write itself.
pub fn compute_scalar_ranges(
    machine: MachineId,
    blocks: &[ScalarBlock],
    class: RegisterClassId,
) -> Result<ScalarRanges, String> {
    if blocks.len() >= u32::MAX as usize {
        return Err("too many scalar blocks".to_string());
    }
    let mut definitions: Vec<(ValueId, u32, u32)> = Vec::new();
    let mut reads: Vec<(ValueId, u32, u32)> = Vec::new();
    let mut block_domains = Vec::with_capacity(blocks.len());
    let mut pred_head = vec![u32::MAX; blocks.len()];
    let mut pred_nodes: Vec<(u32, u32)> = Vec::new();
    let mut call_offsets = Vec::with_capacity(blocks.len() + 1);
    call_offsets.push(0u32);
    let mut call_points: Vec<LiveRangePoint> = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        let block_u32 = index as u32;
        for target in &block.successors {
            let successor = blocks
                .binary_search_by_key(target, |block| block.source)
                .map_err(|_| format!("missing scalar successor {target:?}"))?;
            let node = u32::try_from(pred_nodes.len()).map_err(|_| "too many scalar edges")?;
            pred_nodes.push((block_u32, pred_head[successor]));
            pred_head[successor] = node;
        }
        for &parameter in &block.parameters {
            definitions.push((parameter, block_u32, 0));
        }
        let mut end = 1u32;
        for instruction in &block.instructions {
            end = end
                .checked_add(2)
                .ok_or("scalar instruction point overflow")?;
            if instruction.call {
                call_points.push(LiveRangePoint(end - 1));
            }
            for &value in &instruction.reads {
                reads.push((value, block_u32, end - 1));
            }
            if let Some(result) = instruction.write {
                definitions.push((result, block_u32, end - 1));
            }
        }
        call_offsets.push(u32::try_from(call_points.len()).map_err(|_| "too many scalar calls")?);
        block_domains.push(BlockPointDomain {
            block: SelectedBlockId(block_u32),
            source_block: block.source,
            start: LiveRangePoint(0),
            end: LiveRangePoint(end),
        });
    }
    definitions.sort_unstable_by_key(|definition| definition.0);
    reads.sort_unstable_by_key(|read| read.0);
    let mut reads = reads.into_iter().peekable();
    let mut values = Vec::with_capacity(definitions.len());
    let mut virtual_registers = Vec::with_capacity(definitions.len());
    let mut virtual_fragments = Vec::new();
    let mut crosses_call = Vec::with_capacity(definitions.len());
    let mut ends = vec![0u32; blocks.len()];
    let mut touched: Vec<u32> = Vec::new();
    for (value, definition, start) in definitions {
        if values.last() == Some(&value) {
            return Err(format!("multiple definitions of scalar {value:?}"));
        }
        // A value is live from entry through its last local read in each use
        // block. Propagate that demand back through intermediate blocks and
        // backedges, stopping at the unique defining block.
        ends[definition as usize] = start + 1;
        touched.push(definition);
        while let Some((_, block, end)) = reads.next_if(|read| read.0 == value) {
            let slot = &mut ends[block as usize];
            if *slot == 0 {
                touched.push(block);
            }
            *slot = (*slot).max(end);
        }
        let mut pending = 1;
        while pending < touched.len() {
            let mut pred_cursor = pred_head[touched[pending] as usize];
            while pred_cursor != u32::MAX {
                let (block, next) = pred_nodes[pred_cursor as usize];
                let slot = &mut ends[block as usize];
                if *slot == 0 {
                    touched.push(block);
                }
                *slot = block_domains[block as usize].end.0;
                pred_cursor = next;
            }
            pending += 1;
        }
        touched.sort_unstable();
        let frag_start = virtual_fragments.len();
        for block in touched.drain(..) {
            let block_index = block as usize;
            virtual_fragments.push(LiveRangeFragment {
                block: block_domains[block_index].block,
                start: LiveRangePoint(if block == definition { start } else { 0 }),
                end: LiveRangePoint(std::mem::take(&mut ends[block_index])),
            });
        }
        let fragments_slice = selected_instructions::LiveRangeSlice::from_parts(
            frag_start,
            virtual_fragments.len() - frag_start,
        );
        // The call boundary separates operand reads from result writes.
        // A dying argument and a newly defined result can use volatile homes.
        crosses_call.push(
            virtual_fragments[fragments_slice.as_range()]
                .iter()
                .any(|fragment| {
                    let block_index = fragment.block.0 as usize;
                    let block_calls = &call_points[call_offsets[block_index] as usize
                        ..call_offsets[block_index + 1] as usize];
                    let next = block_calls.partition_point(|point| *point <= fragment.start);
                    block_calls
                        .get(next)
                        .is_some_and(|point| *point < fragment.end)
                }),
        );
        let register = u32::try_from(values.len()).map_err(|_| "too many scalar values")?;
        values.push(value);
        virtual_registers.push(VirtualLiveRange {
            virtual_register: VirtualRegisterId(register),
            class,
            occurrences: selected_instructions::LiveRangeSlice::EMPTY,
            fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
            fragments: fragments_slice,
            edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
        });
    }
    if let Some((value, _, _)) = reads.next() {
        return Err(format!("undefined scalar {value:?}"));
    }
    let interference = super::InterferenceScratch::default().compute(
        &virtual_registers,
        &virtual_fragments,
        &block_domains,
    );
    Ok(ScalarRanges {
        values,
        crosses_call,
        ranges: FunctionLiveRanges {
            machine,
            block_domains: block_domains.into(),
            virtual_registers,
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: virtual_fragments.into_boxed_slice(),
            virtual_edge_connectors: Box::new([]),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            architectural_units: Vec::new(),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            interference,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bid(id: u64) -> BlockId {
        BlockId::new(id).expect("nonzero block id")
    }

    fn vid(id: u64) -> ValueId {
        ValueId::new(id).expect("nonzero value id")
    }

    fn mid(id: u64) -> MachineId {
        MachineId::new(id).expect("nonzero machine id")
    }

    #[test]
    fn diamond_backedge_and_call_boundary_crossing() {
        // Block 1 (entry): param v1; inst0 def v2; inst1 call reads [v2], writes v3 -> [2, 3]
        // Block 2 (left):  inst0 reads [v1] -> [4]
        // Block 3 (right): inst0 reads [v3] -> [4]
        // Block 4 (join):  inst0 reads [v1], backedge -> [2]
        let blocks = vec![
            ScalarBlock {
                source: bid(1),
                parameters: vec![vid(1)],
                instructions: vec![
                    ScalarInstruction {
                        reads: vec![],
                        write: Some(vid(2)),
                        call: false,
                    },
                    ScalarInstruction {
                        reads: vec![vid(2)],
                        write: Some(vid(3)),
                        call: true,
                    },
                ],
                successors: vec![bid(2), bid(3)],
            },
            ScalarBlock {
                source: bid(2),
                parameters: vec![],
                instructions: vec![ScalarInstruction {
                    reads: vec![vid(1)],
                    write: None,
                    call: false,
                }],
                successors: vec![bid(4)],
            },
            ScalarBlock {
                source: bid(3),
                parameters: vec![],
                instructions: vec![ScalarInstruction {
                    reads: vec![vid(3)],
                    write: None,
                    call: false,
                }],
                successors: vec![bid(4)],
            },
            ScalarBlock {
                source: bid(4),
                parameters: vec![],
                instructions: vec![ScalarInstruction {
                    reads: vec![vid(1)],
                    write: None,
                    call: false,
                }],
                successors: vec![bid(2)],
            },
        ];

        let out =
            compute_scalar_ranges(mid(1), &blocks, RegisterClassId(0)).expect("valid scalar CFG");
        assert_eq!(out.values, vec![vid(1), vid(2), vid(3)]);
        // v1 crosses the call in block 0 (live 0..5, call at 4);
        // v2 dies as argument to the call (live 2..4, call at 4 -> NOT crossing);
        // v3 is defined by the call (live 4..5, call at 4 -> NOT crossing).
        assert_eq!(out.crosses_call, vec![true, false, false]);
        // v1 is live across blocks 0, 1, 2 (via backedge 3->1 and join 2->3->1), and 3.
        let v1_blocks: Vec<u32> = out
            .ranges
            .fragments(&out.ranges.virtual_registers[0])
            .iter()
            .map(|fragment| fragment.block.0)
            .collect();
        assert_eq!(v1_blocks, vec![0, 1, 2, 3]);
        // v2 is only in block 0 [2, 4).
        assert_eq!(
            out.ranges.fragments(&out.ranges.virtual_registers[1]),
            &[LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(2),
                end: LiveRangePoint(4),
            }]
        );
        // v3 is in blocks 0 [4, 5) and 2 [0, 2).
        assert_eq!(
            out.ranges.fragments(&out.ranges.virtual_registers[2]),
            &[
                LiveRangeFragment {
                    block: SelectedBlockId(0),
                    start: LiveRangePoint(4),
                    end: LiveRangePoint(5),
                },
                LiveRangeFragment {
                    block: SelectedBlockId(2),
                    start: LiveRangePoint(0),
                    end: LiveRangePoint(2),
                },
            ]
        );
    }

    #[test]
    fn scalar_ranges_fail_closed_on_missing_successor_dup_def_and_undef_read() {
        let missing_succ = vec![ScalarBlock {
            source: bid(1),
            parameters: vec![],
            instructions: vec![],
            successors: vec![bid(99)],
        }];
        assert!(compute_scalar_ranges(mid(1), &missing_succ, RegisterClassId(0)).is_err());

        let dup_def = vec![ScalarBlock {
            source: bid(1),
            parameters: vec![vid(5), vid(5)],
            instructions: vec![],
            successors: vec![],
        }];
        assert!(compute_scalar_ranges(mid(1), &dup_def, RegisterClassId(0)).is_err());

        let undef_read = vec![ScalarBlock {
            source: bid(1),
            parameters: vec![],
            instructions: vec![ScalarInstruction {
                reads: vec![vid(7)],
                write: None,
                call: false,
            }],
            successors: vec![],
        }];
        assert!(compute_scalar_ranges(mid(1), &undef_read, RegisterClassId(0)).is_err());
    }
}
