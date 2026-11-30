#[cfg(test)]
use super::BTreeSet;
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

pub(super) fn register_fragments(
    function: usize,
    liveness: &selected_instructions::FunctionLiveness,
    register_count: usize,
    register_index: &[u32],
) -> Result<Vec<Vec<LiveRangeFragment>>, LiveRangeError> {
    let mut fragments = vec![Vec::<LiveRangeFragment>::new(); register_count];
    let mut open_end = vec![u32::MAX; register_count];
    let mut touched_in_block = Vec::<(u32, u32)>::new();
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
            if let Some(&idx) = register_index.get(register.0 as usize)
                && idx != u32::MAX
            {
                open_end[idx as usize] = block_end;
            }
        }
        for instruction in block.instructions.iter().rev() {
            let _before = before_point(function, instruction.position)?.0;
            let after = after_point(function, instruction.position)?.0;
            let after_end = after
                .checked_add(1)
                .ok_or(LiveRangeError::PointOverflow { function })?;
            if instruction.virtual_defs.is_empty() && instruction.virtual_uses.is_empty() {
                let ops = liveness
                    .operand_positions
                    .span_or_empty(instruction.operands);
                for (op_idx, op) in ops.iter().enumerate() {
                    if !matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        continue;
                    }
                    let register = op.virtual_register;
                    if ops[..op_idx].iter().any(|prev| {
                        prev.virtual_register == register
                            && matches!(
                                prev.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            )
                    }) {
                        continue;
                    }
                    if let Some(&idx) = register_index.get(register.0 as usize)
                        && idx != u32::MAX
                    {
                        if open_end[idx as usize] == u32::MAX {
                            open_end[idx as usize] = after_end;
                        }
                        let also_used = op.access == RegisterOperandAccess::UseDef
                            || ops.iter().any(|other| {
                                other.virtual_register == register
                                    && matches!(
                                        other.access,
                                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                                    )
                            });
                        if !also_used {
                            let slot = &mut fragments[idx as usize];
                            if slot.last().map(|f| f.block) != Some(block.block) {
                                touched_in_block.push((idx, slot.len() as u32));
                            }
                            slot.push(LiveRangeFragment {
                                block: block.block,
                                start: LiveRangePoint(after),
                                end: LiveRangePoint(open_end[idx as usize]),
                            });
                            open_end[idx as usize] = u32::MAX;
                        }
                    }
                }
                for op in ops {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) && let Some(&idx) = register_index.get(op.virtual_register.0 as usize)
                        && idx != u32::MAX
                        && open_end[idx as usize] == u32::MAX
                    {
                        open_end[idx as usize] = after;
                    }
                }
            } else {
                for &register in &instruction.virtual_defs {
                    if let Some(&idx) = register_index.get(register.0 as usize)
                        && idx != u32::MAX
                    {
                        if open_end[idx as usize] == u32::MAX {
                            open_end[idx as usize] = after_end;
                        }
                        if !instruction.virtual_uses.contains(&register) {
                            let slot = &mut fragments[idx as usize];
                            if slot.last().map(|f| f.block) != Some(block.block) {
                                touched_in_block.push((idx, slot.len() as u32));
                            }
                            slot.push(LiveRangeFragment {
                                block: block.block,
                                start: LiveRangePoint(after),
                                end: LiveRangePoint(open_end[idx as usize]),
                            });
                            open_end[idx as usize] = u32::MAX;
                        }
                    }
                }
                for &register in &instruction.virtual_uses {
                    if let Some(&idx) = register_index.get(register.0 as usize)
                        && idx != u32::MAX
                        && open_end[idx as usize] == u32::MAX
                    {
                        open_end[idx as usize] = after;
                    }
                }
            }
        }
        for &register in &block.virtual_live_in {
            if let Some(&idx) = register_index.get(register.0 as usize)
                && idx != u32::MAX
                && open_end[idx as usize] != u32::MAX
            {
                let slot = &mut fragments[idx as usize];
                if slot.last().map(|f| f.block) != Some(block.block) {
                    touched_in_block.push((idx, slot.len() as u32));
                }
                slot.push(LiveRangeFragment {
                    block: block.block,
                    start: LiveRangePoint(block_start),
                    end: LiveRangePoint(open_end[idx as usize]),
                });
                open_end[idx as usize] = u32::MAX;
            }
        }
        for (idx, first_frag) in touched_in_block.drain(..) {
            fragments[idx as usize][first_frag as usize..].reverse();
        }
    }
    Ok(fragments)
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
    points: BTreeSet<LiveRangePoint>,
) -> Vec<LiveRangeFragment> {
    let mut fragments = Vec::new();
    let mut iterator = points.into_iter();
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
