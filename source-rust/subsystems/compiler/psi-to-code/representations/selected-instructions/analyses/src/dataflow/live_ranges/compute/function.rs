// Builds a single function's `FunctionLiveRanges` from `SelectedFunction`, materialized `FunctionLiveness`, and optional `LegalizedFunctionAbi`.

use super::{
    FunctionLiveRanges, LiveRangeError, RegisterOperandAccess, VirtualFixedConstraint,
    VirtualFixedConstraintSite, VirtualLiveRange, VirtualOccurrence, architectural_units,
    block_domain, connector, derive_early_clobbers, derive_tied_pairs, operand_point,
    register_fragments,
};

#[derive(Default)]
pub(crate) struct LiveRangesScratch {
    interference: super::InterferenceScratch,
    observed_values: Vec<semantic_vocabulary::ValueId>,
    register_index: Vec<u32>,
    operand_offsets: Vec<u32>,
    operand_indices: Vec<u32>,
    edge_offsets: Vec<u32>,
    edge_connector_indices: Vec<u32>,
    edge_connectors_catalog: Vec<selected_instructions::LiveRangeEdgeConnector>,
}

pub(crate) fn compute_function(
    function_index: usize,
    selected: &selected_instructions::SelectedFunction,
    liveness: &selected_instructions::FunctionLiveness,
    abi: Option<&target_vocabulary::LegalizedFunctionAbi>,
    scratch: &mut LiveRangesScratch,
) -> Result<FunctionLiveRanges, LiveRangeError> {
    reject_unsupported(function_index, liveness)?;
    let block_domains = liveness
        .blocks
        .iter()
        .map(|block| block_domain(function_index, block))
        .collect::<Result<Vec<_>, _>>()?;
    let tied_pairs = derive_tied_pairs(function_index, liveness)?;
    let edge_transfers = super::edge_transfers::derive(function_index, selected, liveness)?;
    let copy_affinities = super::copy_affinities::derive(function_index, selected)?;
    let consecutive_tuples = super::copy_affinities::derive_consecutive_tuples(selected);
    let early_clobbers = derive_early_clobbers(function_index, liveness)?;

    // Each observed register definition is a fixed operand just like the
    // returned use. They refer to the same full ABI register view.
    let observed_values = &mut scratch.observed_values;
    observed_values.clear();
    let assembly_view = if let Some(abi) = abi.filter(|abi| abi.assembly_return.is_some()) {
        observed_values.extend(abi.assembly_register_versions.iter().map(|row| row.value));
        if observed_values.len() > 1 && !observed_values.windows(2).all(|pair| pair[0] < pair[1]) {
            if !observed_values.is_sorted() {
                observed_values.sort_unstable();
            }
            observed_values.dedup();
        }
        let view = selected
            .blocks
            .iter()
            .find_map(|block| {
                let selected_instructions::SelectedTerminator::Return { instruction, .. } =
                    &block.terminator
                else {
                    return None;
                };
                let [result] = instruction.operands.as_slice() else {
                    return None;
                };
                result.fixed_view
            })
            .ok_or(LiveRangeError::FunctionMismatch {
                function: function_index,
            })?;
        Some(view)
    } else {
        None
    };

    let register_count = selected.virtual_registers.len();
    let max_reg_id = selected
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize)
        .max()
        .unwrap_or(0);
    let register_index = &mut scratch.register_index;
    register_index.clear();
    register_index.resize(max_reg_id + 1, u32::MAX);
    for (register_slot, register) in selected.virtual_registers.iter().enumerate() {
        let slot = &mut register_index[register.id.0 as usize];
        if *slot == u32::MAX {
            *slot = register_slot as u32;
        }
    }
    let fragment_rows =
        register_fragments(function_index, liveness, register_count, register_index)?;
    // Bucket flat operand-arena rows by canonical register slot via a 2-pass counting CSR
    // so we avoid allocating a `Vec` per register up front.
    let operand_slice = liveness.operand_positions.storage_slice();
    let operand_offsets = &mut scratch.operand_offsets;
    operand_offsets.clear();
    operand_offsets.resize(register_count + 1, 0u32);
    for row in operand_slice {
        if let Some(&canonical_index) = register_index.get(row.virtual_register.0 as usize)
            && canonical_index != u32::MAX
        {
            operand_offsets[canonical_index as usize + 1] += 1;
        }
    }
    for slot_index in 0..register_count {
        operand_offsets[slot_index + 1] += operand_offsets[slot_index];
    }
    let operand_indices = &mut scratch.operand_indices;
    operand_indices.clear();
    operand_indices.resize(operand_offsets[register_count] as usize, 0u32);
    for (row_index, row) in operand_slice.iter().enumerate() {
        if let Some(&canonical_index) = register_index.get(row.virtual_register.0 as usize)
            && canonical_index != u32::MAX
        {
            let write_position = operand_offsets[canonical_index as usize] as usize;
            operand_indices[write_position] = row_index as u32;
            operand_offsets[canonical_index as usize] = (write_position + 1) as u32;
        }
    }
    operand_offsets.copy_within(0..register_count, 1);
    operand_offsets[0] = 0;
    let total_cfg_edges: usize = liveness
        .blocks
        .iter()
        .map(|block| block.successors.len())
        .sum();
    let edge_connectors_catalog = &mut scratch.edge_connectors_catalog;
    edge_connectors_catalog.clear();
    edge_connectors_catalog.reserve(total_cfg_edges);
    let edge_offsets = &mut scratch.edge_offsets;
    edge_offsets.clear();
    let edge_connector_indices = &mut scratch.edge_connector_indices;
    edge_connector_indices.clear();
    if total_cfg_edges > 0 {
        edge_offsets.resize(register_count + 1, 0u32);
        for block in &liveness.blocks {
            for edge in &block.successors {
                edge_connectors_catalog.push(connector(block.block, edge));
                let mut prev = None;
                for &register in &edge.virtual_live {
                    if prev == Some(register) {
                        continue;
                    }
                    prev = Some(register);
                    if let Some(&canonical_index) = register_index.get(register.0 as usize)
                        && canonical_index != u32::MAX
                    {
                        edge_offsets[canonical_index as usize + 1] += 1;
                    }
                }
            }
        }
        for slot_index in 0..register_count {
            edge_offsets[slot_index + 1] += edge_offsets[slot_index];
        }
        let total_edge_entries = edge_offsets[register_count] as usize;
        if total_edge_entries > 0 {
            edge_connector_indices.resize(total_edge_entries, 0u32);
            let mut edge_catalog_index = 0u32;
            for block in &liveness.blocks {
                for edge in &block.successors {
                    let mut prev = None;
                    for &register in &edge.virtual_live {
                        if prev == Some(register) {
                            continue;
                        }
                        prev = Some(register);
                        if let Some(&canonical_index) = register_index.get(register.0 as usize)
                            && canonical_index != u32::MAX
                        {
                            let write_position = edge_offsets[canonical_index as usize] as usize;
                            edge_connector_indices[write_position] = edge_catalog_index;
                            edge_offsets[canonical_index as usize] = (write_position + 1) as u32;
                        }
                    }
                    edge_catalog_index += 1;
                }
            }
            edge_offsets.copy_within(0..register_count, 1);
            edge_offsets[0] = 0;
        }
    }

    let entry = liveness
        .blocks
        .iter()
        .find(|block| block.block == selected.entry_block)
        .ok_or(LiveRangeError::FunctionMismatch {
            function: function_index,
        })?;
    let mut virtual_rows = Vec::with_capacity(register_count);
    let mut virtual_occurrences = Vec::new();
    let mut virtual_fixed_constraints = Vec::new();
    let mut virtual_fragments = Vec::new();
    let mut virtual_edge_connectors = Vec::new();
    for (register_position, register) in selected.virtual_registers.iter().enumerate() {
        let canonical_idx = register_index[register.id.0 as usize] as usize;
        let row_start = operand_offsets[canonical_idx] as usize;
        let row_end = operand_offsets[canonical_idx + 1] as usize;
        let row_indices = &operand_indices[row_start..row_end];
        let occ_start = virtual_occurrences.len();
        let fix_start = virtual_fixed_constraints.len();
        // An incoming ABI view constrains allocation only while the value is live.
        if let Some(view) = register.entry_fixed_view
            && entry.virtual_live_in.binary_search(&register.id).is_ok()
        {
            virtual_fixed_constraints.push(VirtualFixedConstraint {
                site: VirtualFixedConstraintSite::Entry,
                view,
            });
        }
        let observed_definition = match register.origin {
            selected_instructions::VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } if assembly_view.is_some()
                && observed_values.binary_search(&source_value).is_ok() =>
            {
                Some(instruction)
            }
            selected_instructions::VirtualRegisterOrigin::ActivationOwner
            | selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. }
            | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. }
            | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. }
            | selected_instructions::VirtualRegisterOrigin::StructuralParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::AbiTransport { .. }
            | selected_instructions::VirtualRegisterOrigin::EntryParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::InstructionResult { .. } => None,
        };
        for &row_index in row_indices {
            let row = &operand_slice[row_index as usize];
            let point = operand_point(function_index, row.position, row.access)?;
            virtual_occurrences.push(VirtualOccurrence {
                position: row.position,
                point,
                instruction: row.instruction,
                operand: row.operand,
                access: row.access,
            });
            let authored = if row.access == RegisterOperandAccess::Def
                && observed_definition == Some(row.instruction)
            {
                assembly_view
            } else {
                None
            };
            if row
                .fixed_view
                .zip(authored)
                .is_some_and(|(catalog, authored)| catalog != authored)
            {
                return Err(LiveRangeError::VirtualRegisterMismatch {
                    function: function_index,
                    register: register.id.0,
                });
            }
            if let Some(view) = authored.or(row.fixed_view) {
                virtual_fixed_constraints.push(VirtualFixedConstraint {
                    site: VirtualFixedConstraintSite::Operand {
                        position: row.position,
                        point,
                        instruction: row.instruction,
                        operand: row.operand,
                        access: row.access,
                    },
                    view,
                });
            }
        }
        let occ_slice = selected_instructions::LiveRangeSlice::from_parts(
            occ_start,
            virtual_occurrences.len() - occ_start,
        );
        let fix_slice = selected_instructions::LiveRangeSlice::from_parts(
            fix_start,
            virtual_fixed_constraints.len() - fix_start,
        );
        let frag_start = virtual_fragments.len();
        if register_position == canonical_idx {
            virtual_fragments.extend_from_slice(fragment_rows.slice(canonical_idx));
        }
        let frag_slice = selected_instructions::LiveRangeSlice::from_parts(
            frag_start,
            virtual_fragments.len() - frag_start,
        );
        let edge_start = virtual_edge_connectors.len();
        if !edge_connector_indices.is_empty() {
            let e_start = edge_offsets[canonical_idx] as usize;
            let e_end = edge_offsets[canonical_idx + 1] as usize;
            for &edge_idx in &edge_connector_indices[e_start..e_end] {
                virtual_edge_connectors.push(edge_connectors_catalog[edge_idx as usize]);
            }
        }
        let edge_slice = selected_instructions::LiveRangeSlice::from_parts(
            edge_start,
            virtual_edge_connectors.len() - edge_start,
        );
        virtual_rows.push(VirtualLiveRange {
            virtual_register: register.id,
            class: register.class,
            occurrences: occ_slice,
            fixed_constraints: fix_slice,
            fragments: frag_slice,
            edge_connectors: edge_slice,
        });
    }

    let (architectural_units, arch_actions, arch_fragments, arch_edge_connectors) =
        architectural_units(function_index, selected, liveness)?;

    let raw_interference =
        scratch
            .interference
            .compute(&virtual_rows, &virtual_fragments, &block_domains);
    let interference = scratch.interference.filter_copy_equivalent(
        raw_interference,
        super::CopyEquivalenceInputs {
            selected,
            virtual_rows: &virtual_rows,
            virtual_occurrences: &virtual_occurrences,
            virtual_fixed_constraints: &virtual_fixed_constraints,
            virtual_fragments: &virtual_fragments,
            block_domains: &block_domains,
            edge_transfers: &edge_transfers,
        },
    );
    Ok(FunctionLiveRanges {
        machine: selected.machine,
        block_domains: block_domains.into(),
        virtual_registers: virtual_rows,
        virtual_occurrences: virtual_occurrences.into_boxed_slice(),
        virtual_fixed_constraints: virtual_fixed_constraints.into_boxed_slice(),
        virtual_fragments: virtual_fragments.into_boxed_slice(),
        virtual_edge_connectors: virtual_edge_connectors.into_boxed_slice(),
        tied_pairs,
        edge_transfers,
        copy_affinities,
        consecutive_tuples,
        early_clobbers,
        architectural_units,
        arch_actions,
        arch_fragments,
        arch_edge_connectors,
        interference,
    })
}

fn reject_unsupported(
    function: usize,
    liveness: &selected_instructions::FunctionLiveness,
) -> Result<(), LiveRangeError> {
    for operand in liveness.operand_positions.storage_slice() {
        if operand.access == RegisterOperandAccess::UseDef {
            return Err(LiveRangeError::UnsupportedUseDef {
                function,
                instruction: operand.instruction.0,
                operand: operand.operand,
            });
        }
    }
    Ok(())
}
