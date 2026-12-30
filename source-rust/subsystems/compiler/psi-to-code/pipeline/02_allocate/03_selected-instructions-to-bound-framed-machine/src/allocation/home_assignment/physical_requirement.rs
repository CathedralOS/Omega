// Validates per-register legality/live-range agreement and rejects empty-span
// virtual registers that still appear in constraints, occurrences, or relations.

use crate::allocation::RegisterHomeError;
use register_homes::VirtualRegisterAllocationLegality;
use selected_instruction_analyses::live_ranges::compute::InterferenceView;
use selected_instructions::{FunctionLiveRanges, VirtualLiveRange, VirtualRegisterId};

// Dense bitset indexed by `VirtualRegisterId` tracking every register named in
// ties, edge transfers, copy affinities, early clobbers, or interference edges.
pub(crate) struct ReferencedRegisters(Vec<u64>);

impl ReferencedRegisters {
    #[inline]
    fn insert(&mut self, virtual_register_id: VirtualRegisterId) {
        let word = (virtual_register_id.0 as usize) >> 6;
        if word >= self.0.len() {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= 1u64 << (virtual_register_id.0 & 63);
    }

    #[inline]
    pub(crate) fn contains(&self, virtual_register_id: VirtualRegisterId) -> bool {
        let word = (virtual_register_id.0 as usize) >> 6;
        self.0
            .get(word)
            .is_some_and(|&bits| (bits & (1u64 << (virtual_register_id.0 & 63))) != 0)
    }
}

pub(crate) fn referenced_in_relations(
    ranges: &FunctionLiveRanges,
    interference: InterferenceView<'_>,
) -> ReferencedRegisters {
    let max_register = ranges
        .virtual_registers
        .iter()
        .map(|range| range.virtual_register.0 as usize)
        .max()
        .unwrap_or(0);
    let mut referenced = ReferencedRegisters(vec![0u64; (max_register >> 6) + 1]);
    for tie in &ranges.tied_pairs {
        referenced.insert(tie.use_virtual_register);
        referenced.insert(tie.def_virtual_register);
    }
    for edge in &ranges.edge_transfers {
        referenced.insert(edge.argument);
        referenced.insert(edge.parameter);
    }
    for affinity in &ranges.copy_affinities {
        referenced.insert(affinity.source);
        referenced.insert(affinity.destination);
    }
    for early in &ranges.early_clobbers {
        referenced.insert(early.def_virtual_register);
        for used in &early.uses {
            referenced.insert(used.virtual_register);
        }
    }
    for pair in interference.iter() {
        referenced.insert(pair.lower);
        referenced.insert(pair.higher);
    }
    referenced
}

pub(crate) fn validate(
    function: usize,
    legality: &VirtualRegisterAllocationLegality,
    range: &VirtualLiveRange,
    referenced: Option<&ReferencedRegisters>,
) -> Result<(), RegisterHomeError> {
    let register = legality.virtual_register;
    if register != range.virtual_register || legality.class != range.class {
        return Err(RegisterHomeError::VirtualRegisterMismatch {
            function,
            register: register.0,
        });
    }
    if !legality.spans.is_empty() {
        return Ok(());
    }
    if !legality.entry_transitions.is_empty() {
        return Err(RegisterHomeError::UnresolvedEntryTransitions {
            function,
            register: register.0,
            count: legality.entry_transitions.len(),
        });
    }
    if !legality.early_clobber_points.is_empty()
        || !range.occurrences.is_empty()
        || !range.fragments.is_empty()
        || !range.edge_connectors.is_empty()
        || !range.fixed_constraints.is_empty()
        || referenced.is_some_and(|table| table.contains(register))
    {
        return Err(RegisterHomeError::NoLivePoints {
            function,
            register: register.0,
        });
    }
    Ok(())
}
