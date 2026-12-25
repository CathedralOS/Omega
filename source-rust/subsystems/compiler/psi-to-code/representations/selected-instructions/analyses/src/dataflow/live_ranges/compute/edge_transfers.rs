// Derives `EdgeRegisterTransfer` rows pairing each live-in block parameter with its incoming argument across CFG successor edges.

use crate::LiveRangeError;
use selected_instructions::{EdgeRegisterTransfer, FunctionLiveness};
use selected_instructions::{SelectedFunction, terminator_successors};

pub(super) fn derive(
    function_index: usize,
    selected: &SelectedFunction,
    live: &FunctionLiveness,
) -> Result<Vec<EdgeRegisterTransfer>, LiveRangeError> {
    if !selected
        .blocks
        .iter()
        .any(|block| !terminator_successors(&block.terminator).is_empty())
    {
        return Ok(Vec::new());
    }
    let mut rows = Vec::new();
    let index = crate::liveness::edge_values::FunctionIndex::new(selected);
    for block in &selected.blocks {
        let successors = terminator_successors(&block.terminator);
        for edge in successors {
            let target = index
                .block_index(edge.block)
                .and_then(|block_index| live.blocks.get(block_index))
                .filter(|target| target.block == edge.block)
                .ok_or(LiveRangeError::FunctionMismatch {
                    function: function_index,
                })?;
            for parameter in index
                .parameters_of(edge.block)
                .filter(|register| target.virtual_live_in.binary_search(&register.id).is_ok())
            {
                let argument = crate::liveness::edge_values::incoming_argument(
                    function_index,
                    &index,
                    edge,
                    parameter.id,
                )
                .map_err(LiveRangeError::LivenessRevalidation)?;
                rows.push(EdgeRegisterTransfer {
                    source: block.id,
                    target: edge.block,
                    psi_edge: edge.psi_edge.ok_or(LiveRangeError::FunctionMismatch {
                        function: function_index,
                    })?,
                    argument,
                    parameter: parameter.id,
                    class: parameter.class,
                });
            }
        }
    }
    if rows.len() > 1 {
        rows.sort_unstable();
    }
    Ok(rows)
}
