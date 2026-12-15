//! A loop can pass a block parameter to a private call. Join the actual
//! incoming register transfers, including every back edge. An edge split
//! for parallel copies has a single final transfer to the receiving block.

use super::{Argument, Forwarding, Parameter, SelectedFunctionBundle};
use operation_evidence::provenance::ValueDefinitionSite;
use selected_instructions::{
    SelectedBlockOrigin, SelectedSuccessorRole, SelectedValueTransport, VirtualRegisterOrigin,
    terminator_successors,
};

pub(super) fn record(bundle: &SelectedFunctionBundle, forwarding: &mut Forwarding) {
    let function = &bundle.function;
    let Some(ranges) = bundle.transport.selected_value_ranges.as_ref() else {
        return;
    };
    // Count every incoming edge before inspecting any binding. A missing
    // transfer cannot be mistaken for the absence of a predecessor.
    let mut incoming = Vec::new();
    for predecessor in &function.blocks {
        for edge in terminator_successors(&predecessor.terminator) {
            incoming.push((predecessor, edge));
        }
    }
    incoming.sort_unstable_by_key(|(_, edge)| (edge.block, edge.psi_edge));
    for &(id, existing) in ranges.register_ranges.iter() {
        let Some(formal) = function.virtual_register(id) else {
            continue;
        };
        let VirtualRegisterOrigin::BlockParameter {
            block,
            parameter_index,
            source_value,
        } = formal.origin
        else {
            continue;
        };
        let Some(ValueDefinitionSite::BlockParameter { block: target, .. }) =
            formal.definition_site
        else {
            continue;
        };
        if block == function.entry_block
            || function.block(block).map(|block| block.origin)
                != Some(SelectedBlockOrigin::Source(target))
        {
            continue;
        }
        let Some(parameter) = Parameter::of(function.machine, formal) else {
            continue;
        };
        let start = incoming.partition_point(|(_, edge)| edge.block < block);
        let count = incoming[start..].partition_point(|(_, edge)| edge.block == block);
        forwarding.record(
            parameter,
            existing,
            count,
            incoming[start..start + count]
                .iter()
                .map(|&(predecessor, edge)| {
                    let site = edge.psi_edge?;
                    match edge.role {
                        SelectedSuccessorRole::Semantic => {}
                        SelectedSuccessorRole::EdgeTransferContinuation
                            if predecessor.origin
                                == (SelectedBlockOrigin::EdgeTransfer { edge: site, target }) => {}
                        _ => return None,
                    }
                    if edge.source_target != target || edge.structural_case.is_some() {
                        return None;
                    }
                    let binding = edge.bindings.get(parameter_index)?;
                    let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    else {
                        return None;
                    };
                    if parameter != id
                        || binding.semantic.parameter != source_value
                        || binding.semantic.scalar_type != formal.scalar_type
                    {
                        return None;
                    }
                    let input = function.virtual_register(argument)?;
                    let argument = Argument::from_register(
                        bundle,
                        predecessor.id,
                        input,
                        binding.semantic.argument,
                        formal,
                    )?;
                    Some((site, argument))
                }),
        );
    }
}
