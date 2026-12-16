//! Liveness for a single scalar register class with explicit parallel copies.
//! Selection names the sources of an edge transfer as reads in the predecessor
//! and its destinations as simultaneous definitions at the successor's entry.
//! The selector marks calls after argument staging and before result copies.

use register_model::RegisterClassId;
use selected_instructions::{
    BlockPointDomain, FunctionLiveRanges, LiveRangeFragment, LiveRangePoint, SelectedBlockId,
    VirtualLiveRange, VirtualRegisterId,
};
use semantic_vocabulary::{BlockId, MachineId, ValueId};

/// Supply blocks in increasing source identity order, as in the input function.
#[derive(Debug, Clone)]
pub struct ScalarBlock {
    pub source: BlockId,
    pub parameters: Vec<ValueId>,
    pub instructions: Vec<ScalarInstruction>,
    pub successors: Vec<BlockId>,
}

#[derive(Debug, Clone)]
pub struct ScalarInstruction {
    pub reads: Vec<ValueId>,
    pub write: Option<ValueId>,
    pub call: bool,
}

/// Dense virtual register indices address all three tables in value order.
pub struct ScalarRanges {
    pub values: Vec<ValueId>,
    pub crosses_call: Vec<bool>,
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
    let mut definitions = Vec::new();
    let mut reads = Vec::new();
    let mut block_domains = Vec::with_capacity(blocks.len());
    let mut predecessors = vec![Vec::new(); blocks.len()];
    let mut calls = vec![Vec::new(); blocks.len()];
    for (index, block) in blocks.iter().enumerate() {
        for target in &block.successors {
            let successor = blocks
                .binary_search_by_key(target, |block| block.source)
                .map_err(|_| format!("missing scalar successor {target:?}"))?;
            predecessors[successor].push(index);
        }
        for &parameter in &block.parameters {
            definitions.push((parameter, index, 0));
        }
        let mut end = 1u32;
        for instruction in &block.instructions {
            end = end
                .checked_add(2)
                .ok_or("scalar instruction point overflow")?;
            if instruction.call {
                calls[index].push(LiveRangePoint(end - 1));
            }
            for &value in &instruction.reads {
                reads.push((value, index, end - 1));
            }
            if let Some(result) = instruction.write {
                definitions.push((result, index, end - 1));
            }
        }
        block_domains.push(BlockPointDomain {
            block: SelectedBlockId(u32::try_from(index).map_err(|_| "too many scalar blocks")?),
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
    let mut crosses_call = Vec::with_capacity(definitions.len());
    let mut ends = vec![0; blocks.len()];
    let mut touched = Vec::new();
    for (value, definition, start) in definitions {
        if values.last() == Some(&value) {
            return Err(format!("multiple definitions of scalar {value:?}"));
        }
        // A value is live from entry through its last local read in each use
        // block. Propagate that demand back through intermediate blocks and
        // backedges, stopping at the unique defining block.
        ends[definition] = start + 1;
        touched.push(definition);
        while let Some((_, block, end)) = reads.next_if(|read| read.0 == value) {
            if ends[block] == 0 {
                touched.push(block);
            }
            ends[block] = ends[block].max(end);
        }
        let mut pending = 1;
        while pending < touched.len() {
            for &block in &predecessors[touched[pending]] {
                if ends[block] == 0 {
                    touched.push(block);
                }
                ends[block] = block_domains[block].end.0;
            }
            pending += 1;
        }
        touched.sort_unstable();
        let fragments: Vec<_> = touched
            .drain(..)
            .map(|block| LiveRangeFragment {
                block: block_domains[block].block,
                start: LiveRangePoint(if block == definition { start } else { 0 }),
                end: LiveRangePoint(std::mem::take(&mut ends[block])),
            })
            .collect();
        // The call boundary separates operand reads from result writes.
        // A dying argument and a newly defined result can use volatile homes.
        crosses_call.push(fragments.iter().any(|fragment| {
            let calls = &calls[fragment.block.0 as usize];
            let next = calls.partition_point(|point| *point <= fragment.start);
            calls.get(next).is_some_and(|point| *point < fragment.end)
        }));
        let register = u32::try_from(values.len()).map_err(|_| "too many scalar values")?;
        values.push(value);
        virtual_registers.push(VirtualLiveRange {
            virtual_register: VirtualRegisterId(register),
            class,
            occurrences: Vec::new(),
            fixed_constraints: Vec::new(),
            fragments,
            edge_connectors: Vec::new(),
        });
    }
    if let Some((value, _, _)) = reads.next() {
        return Err(format!("undefined scalar {value:?}"));
    }
    let interference = super::interference_with_domains(&virtual_registers, &block_domains);
    Ok(ScalarRanges {
        values,
        crosses_call,
        ranges: FunctionLiveRanges {
            machine,
            block_domains,
            virtual_registers,
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            architectural_units: Vec::new(),
            interference,
        },
    })
}
