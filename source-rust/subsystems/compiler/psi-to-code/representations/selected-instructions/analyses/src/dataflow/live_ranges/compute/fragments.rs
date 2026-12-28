// Maps liveness positions to half-open `[start, end)` `LiveRangePoint` intervals (`before = 2*pos`, `after = 2*pos + 1`) and packs per-register fragments into a flat CSR table.

use super::{
    BlockLiveness, BlockPointDomain, LiveRangeEdgeConnector, LiveRangeFragment, LiveRangePoint,
    LivenessPosition, RegisterOperandAccess, SelectedBlockId,
};
use crate::LiveRangeError;

pub(super) fn block_domain(
    function: usize,
    block: &BlockLiveness,
) -> Result<BlockPointDomain, LiveRangeError> {
    let first = block
        .instructions
        .first()
        .ok_or(LiveRangeError::BlockDomainMismatch {
            function,
            block: block.block.0,
        })?;
    let last = block
        .instructions
        .last()
        .expect("nonempty block established above");
    Ok(BlockPointDomain {
        block: block.block,
        source_block: block.source_block,
        start: before_point(function, first.position)?,
        end: after_point(function, last.position)?
            .0
            .checked_add(1)
            .map(LiveRangePoint)
            .ok_or(LiveRangeError::PointOverflow { function })?,
    })
}

/// Flat 2-allocation CSR of per-register `LiveRangeFragment` slices, replacing
/// `vec![Vec::<LiveRangeFragment>::new(); register_count]`.
pub(super) struct RegisterFragmentTable {
    offsets: Vec<u32>, // Length `register_count + 1` (or empty); `offsets[r]..offsets[r + 1]` indexes `items`.
    items: Vec<LiveRangeFragment>, // Contiguous fragments ordered by register slot, then ascending point order.
}

impl RegisterFragmentTable {
    fn from_pairs(register_count: usize, pairs: &[(u32, LiveRangeFragment)]) -> Self {
        if register_count == 0 || pairs.is_empty() {
            return Self {
                offsets: Vec::new(),
                items: Vec::new(),
            };
        }
        let mut offsets = vec![0u32; register_count + 1];
        for &(reg_idx, _) in pairs {
            let slot = reg_idx as usize;
            if slot < register_count {
                offsets[slot + 1] += 1;
            }
        }
        let mut total = 0u32;
        for count in &mut offsets[1..] {
            total += *count;
            *count = total;
        }
        if total == 0 {
            return Self {
                offsets: Vec::new(),
                items: Vec::new(),
            };
        }
        let mut items = vec![pairs[0].1; total as usize];
        for &(reg_idx, frag) in pairs {
            let slot = reg_idx as usize;
            if slot < register_count {
                let write_position = offsets[slot] as usize;
                items[write_position] = frag;
                offsets[slot] = (write_position + 1) as u32;
            }
        }
        offsets.copy_within(0..register_count, 1);
        offsets[0] = 0;
        Self { offsets, items }
    }

    pub(super) fn slice(&self, register_index: usize) -> &[LiveRangeFragment] {
        let Some(&start) = self.offsets.get(register_index) else {
            return &[];
        };
        let Some(&end) = self.offsets.get(register_index + 1) else {
            return &[];
        };
        &self.items[start as usize..end as usize]
    }
}

pub(super) fn register_fragments(
    function: usize,
    liveness: &selected_instructions::FunctionLiveness,
    register_count: usize,
    register_index: &[u32],
) -> Result<RegisterFragmentTable, LiveRangeError> {
    let mut open_end = vec![u32::MAX; register_count];
    let mut block_frags = Vec::<(u32, LiveRangeFragment)>::new();
    let mut all_frags = Vec::<(u32, LiveRangeFragment)>::new();
    for block in &liveness.blocks {
        let Some(first) = block.instructions.first() else {
            continue;
        };
        let last = block.instructions.last().unwrap();
        let block_start = before_point(function, first.position)?.0;
        let block_end = after_point(function, last.position)?
            .0
            .checked_add(1)
            .ok_or(LiveRangeError::PointOverflow { function })?;
        for &register in &block.virtual_live_out {
            if let Some(&canonical_index) = register_index.get(register.0 as usize)
                && canonical_index != u32::MAX
            {
                open_end[canonical_index as usize] = block_end;
            }
        }
        // Walking instructions backward lets us close each fragment at its defining instruction using
        // `open_end[idx]`, then reversing `block_frags` restores ascending point order for the block.
        for instruction in block.instructions.iter().rev() {
            let _before = before_point(function, instruction.position)?.0;
            let after = after_point(function, instruction.position)?.0;
            let after_end = after
                .checked_add(1)
                .ok_or(LiveRangeError::PointOverflow { function })?;
            let ops = liveness
                .operand_positions
                .span_or_empty(instruction.operands);
            for (op_idx, operand) in ops.iter().enumerate() {
                if !matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    continue;
                }
                let register = operand.virtual_register;
                if ops[..op_idx].iter().any(|prev| {
                    prev.virtual_register == register
                        && matches!(
                            prev.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        )
                }) {
                    continue;
                }
                if let Some(&canonical_index) = register_index.get(register.0 as usize)
                    && canonical_index != u32::MAX
                {
                    if open_end[canonical_index as usize] == u32::MAX {
                        open_end[canonical_index as usize] = after_end;
                    }
                    let also_used = operand.access == RegisterOperandAccess::UseDef
                        || ops.iter().any(|other| {
                            other.virtual_register == register
                                && matches!(
                                    other.access,
                                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                                )
                        });
                    if !also_used {
                        block_frags.push((
                            canonical_index,
                            LiveRangeFragment {
                                block: block.block,
                                start: LiveRangePoint(after),
                                end: LiveRangePoint(open_end[canonical_index as usize]),
                            },
                        ));
                        open_end[canonical_index as usize] = u32::MAX;
                    }
                }
            }
            for operand in ops {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) && let Some(&canonical_index) =
                    register_index.get(operand.virtual_register.0 as usize)
                    && canonical_index != u32::MAX
                    && open_end[canonical_index as usize] == u32::MAX
                {
                    open_end[canonical_index as usize] = after;
                }
            }
        }
        for &register in &block.virtual_live_in {
            if let Some(&canonical_index) = register_index.get(register.0 as usize)
                && canonical_index != u32::MAX
                && open_end[canonical_index as usize] != u32::MAX
            {
                block_frags.push((
                    canonical_index,
                    LiveRangeFragment {
                        block: block.block,
                        start: LiveRangePoint(block_start),
                        end: LiveRangePoint(open_end[canonical_index as usize]),
                    },
                ));
                open_end[canonical_index as usize] = u32::MAX;
            }
        }
        all_frags.extend(block_frags.drain(..).rev());
    }
    Ok(RegisterFragmentTable::from_pairs(
        register_count,
        &all_frags,
    ))
}

#[cfg(test)]
pub(super) fn append_point(
    function: usize,
    fragments: &mut Vec<LiveRangeFragment>,
    block: SelectedBlockId,
    point: LiveRangePoint,
) -> Result<(), LiveRangeError> {
    let end = point
        .0
        .checked_add(1)
        .map(LiveRangePoint)
        .ok_or(LiveRangeError::PointOverflow { function })?;
    if let Some(last) = fragments.last_mut()
        && last.block == block
        && point <= last.end
    {
        last.end = last.end.max(end);
    } else {
        fragments.push(LiveRangeFragment {
            block,
            start: point,
            end,
        });
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn fragments_from_points(
    block: SelectedBlockId,
    points: &[LiveRangePoint],
) -> Vec<LiveRangeFragment> {
    let mut fragments = Vec::new();
    let mut iterator = points.iter().copied();
    let Some(first) = iterator.next() else {
        return fragments;
    };
    let mut start = first;
    let mut last = first;
    for point in iterator {
        if last.0.checked_add(1) == Some(point.0) {
            last = point;
        } else {
            fragments.push(LiveRangeFragment {
                block,
                start,
                end: LiveRangePoint(last.0 + 1),
            });
            start = point;
            last = point;
        }
    }
    fragments.push(LiveRangeFragment {
        block,
        start,
        end: LiveRangePoint(last.0 + 1),
    });
    fragments
}

pub(super) fn connector(
    source: SelectedBlockId,
    edge: &selected_instructions::SuccessorLiveness,
) -> LiveRangeEdgeConnector {
    LiveRangeEdgeConnector {
        source,
        terminator: edge.terminator,
        polarity_ordinal: edge.polarity_ordinal,
        psi_edge: edge.psi_edge,
        target: edge.target,
    }
}

pub(super) fn operand_point(
    function: usize,
    position: LivenessPosition,
    access: RegisterOperandAccess,
) -> Result<LiveRangePoint, LiveRangeError> {
    match access {
        RegisterOperandAccess::Use => before_point(function, position),
        RegisterOperandAccess::Def => after_point(function, position),
        RegisterOperandAccess::UseDef => Err(LiveRangeError::UnsupportedUseDef {
            function,
            instruction: 0,
            operand: 0,
        }),
    }
}

pub(super) fn before_point(
    function: usize,
    position: LivenessPosition,
) -> Result<LiveRangePoint, LiveRangeError> {
    position
        .0
        .checked_mul(2)
        .map(LiveRangePoint)
        .ok_or(LiveRangeError::PointOverflow { function })
}

pub(super) fn after_point(
    function: usize,
    position: LivenessPosition,
) -> Result<LiveRangePoint, LiveRangeError> {
    position
        .0
        .checked_mul(2)
        .and_then(|point| point.checked_add(1))
        .map(LiveRangePoint)
        .ok_or(LiveRangeError::PointOverflow { function })
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod csr_table_tests {
    use super::*;

    #[test]
    fn register_fragment_table_partitions_and_preserves_order() {
        let f0a = LiveRangeFragment {
            block: SelectedBlockId(0),
            start: LiveRangePoint(1),
            end: LiveRangePoint(4),
        };
        let f0b = LiveRangeFragment {
            block: SelectedBlockId(1),
            start: LiveRangePoint(6),
            end: LiveRangePoint(9),
        };
        let f2a = LiveRangeFragment {
            block: SelectedBlockId(0),
            start: LiveRangePoint(2),
            end: LiveRangePoint(5),
        };
        let table = RegisterFragmentTable::from_pairs(4, &[(0, f0a), (2, f2a), (0, f0b)]);
        assert_eq!(table.slice(0), &[f0a, f0b]);
        assert_eq!(table.slice(1), &[]);
        assert_eq!(table.slice(2), &[f2a]);
        assert_eq!(table.slice(3), &[]);
        assert_eq!(table.slice(9), &[]);

        let empty = RegisterFragmentTable::from_pairs(3, &[]);
        assert_eq!(empty.slice(0), &[]);
    }
}
