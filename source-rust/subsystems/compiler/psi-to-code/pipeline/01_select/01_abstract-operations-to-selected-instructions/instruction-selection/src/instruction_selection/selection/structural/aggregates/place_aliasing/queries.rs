// Read-only query methods on `PlaceAliasingFacts` used during aggregate and vector lowering.

use super::{
    DeferredLocalAlias, PlaceAliasingFacts, TERMINATOR_MENTION_SITE,
    direct_fragment_scalar_read_geometry, is_view_descriptor,
};
use crate::instruction_selection::native_geometry::NativeFunction;
use legalized_operations::{
    LegalizedScalarInstruction, LegalizedScalarInstructionKind as Kind, LegalizedScalarTerminator,
};
use semantic_vocabulary::{OperationId, PlaceId};
use terminal_psi::{RecordFieldValue, StructuralAccess};

impl PlaceAliasingFacts {
    pub(crate) fn is_direct_indirect_return_record(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> bool {
        self.direct_indirect_return_records
            .binary_search(&(operation, place))
            .is_ok()
    }

    pub(crate) fn is_same_block_unmutated_leaf_copy(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> bool {
        self.same_block_unmutated_leaf_copies
            .binary_search(&(operation, place))
            .is_ok()
    }

    pub(crate) fn is_overwritten_before_read(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> bool {
        self.overwritten_before_read
            .binary_search(&(operation, place))
            .is_ok()
    }

    pub(crate) fn is_immutable_result(&self, place: PlaceId) -> bool {
        self.mutated.binary_search(&place).is_err()
    }

    pub(crate) fn is_fragment_eligible(&self, place: PlaceId) -> bool {
        self.mutated.binary_search(&place).is_err()
            && self.needs_memory_home.binary_search(&place).is_err()
    }

    /// True when `place` is an immutable source of a same-block `deferred_locals`
    /// transfer whose destination is read exclusively by static same-block
    /// `StructuralScalarFieldRead`s (so the value can stay in `TransportFragment`
    /// with zero stack slot and zero memory store, e.g. `vpmovmskb` -> `out: [u32; 1]` -> `out[0]`).
    pub(crate) fn is_deferred_fragment_eligible(
        &self,
        source: &NativeFunction<'_>,
        def_op: OperationId,
        place: PlaceId,
    ) -> bool {
        if self.mutated.binary_search(&place).is_ok() || self.has_opaque_sites() {
            return false;
        }
        let mut matched: Option<DeferredLocalAlias> = None;
        for &entry in &self.deferred_locals {
            if entry.source == place {
                if matched.is_some() {
                    return false;
                }
                matched = Some(entry);
            }
        }
        let Some(entry) = matched else {
            return false;
        };
        let mut def_block: Option<u32> = None;
        for &(_, block_index, inst_index) in self.mentions_of(place) {
            if inst_index == TERMINATOR_MENTION_SITE {
                return false;
            }
            let inst = &source.blocks[block_index as usize].instructions[inst_index as usize];
            if inst.operation == def_op {
                def_block = Some(block_index);
            } else if inst.operation != entry.store_op {
                return false;
            }
        }
        let Some(def_block) = def_block else {
            return false;
        };
        for &(_, block_index, inst_index) in self.mentions_of(entry.dest) {
            if inst_index == TERMINATOR_MENTION_SITE || block_index != def_block {
                return false;
            }
            let inst = &source.blocks[block_index as usize].instructions[inst_index as usize];
            if inst.operation == entry.establish_op || inst.operation == entry.store_op {
                continue;
            }
            let Some((read_place, offset, size)) =
                direct_fragment_scalar_read_geometry(source, inst)
            else {
                return false;
            };
            if read_place != entry.dest || offset != 0 || size != 4 {
                return false;
            }
        }
        true
    }

    pub(crate) fn is_immutable_source(&self, place: PlaceId) -> bool {
        if self
            .same_block_unmutated_leaf_copies
            .iter()
            .any(|&(_, copy_place)| copy_place == place)
        {
            return false;
        }
        self.mutated.binary_search(&place).is_err()
            || self
                .deferred_locals
                .binary_search_by_key(&place, |entry| entry.dest)
                .is_ok()
    }

    pub(crate) fn has_mention_index(&self) -> bool {
        self.has_mention_index
    }

    pub(crate) fn mentions_of(&self, place: PlaceId) -> &[(PlaceId, u32, u32)] {
        self.mention_index.mentions_of(place)
    }

    pub(crate) fn has_opaque_sites(&self) -> bool {
        !self.mention_index.opaque_sites.is_empty()
    }

    pub(crate) fn deferred_source_of(
        &self,
        dest: PlaceId,
    ) -> Option<(OperationId, OperationId, PlaceId)> {
        self.deferred_locals
            .binary_search_by_key(&dest, |entry| entry.dest)
            .ok()
            .map(|entry_index| {
                let entry = self.deferred_locals[entry_index];
                (entry.establish_op, entry.store_op, entry.source)
            })
    }

    pub(crate) fn is_deferred_establish(&self, operation: OperationId, place: PlaceId) -> bool {
        self.deferred_locals
            .binary_search_by_key(&place, |entry| entry.dest)
            .is_ok_and(|entry_index| self.deferred_locals[entry_index].establish_op == operation)
    }

    pub(crate) fn is_deferred_store(
        &self,
        operation: OperationId,
        dest: PlaceId,
        source_place: PlaceId,
    ) -> bool {
        self.deferred_locals
            .binary_search_by_key(&dest, |entry| entry.dest)
            .is_ok_and(|entry_index| {
                let entry = self.deferred_locals[entry_index];
                entry.store_op == operation && entry.source == source_place
            })
    }

    pub(crate) fn is_direct_zero_store_establish(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> bool {
        self.direct_zero_stores
            .binary_search_by_key(&place, |entry| entry.zeroed_place)
            .is_ok_and(|entry_index| self.direct_zero_stores[entry_index].establish_op == operation)
    }

    pub(crate) fn is_direct_zero_store(&self, store_op: OperationId, value: PlaceId) -> bool {
        self.direct_zero_stores
            .binary_search_by_key(&value, |entry| entry.zeroed_place)
            .is_ok_and(|entry_index| self.direct_zero_stores[entry_index].store_op == store_op)
    }

    /// True when a 4-, 8-, or 16-byte packed result flows exclusively through
    /// optional deferred-local and single-field zero-offset wrapper forwarding
    /// into a direct GPR `ReturnAggregate`, so it can be extracted into GPR
    /// fragments without allocating a stack slot.
    pub(crate) fn packed_result_returns_in_gprs(
        &self,
        source: &NativeFunction<'_>,
        producer_op: OperationId,
        result_place: PlaceId,
        result_bytes: u32,
    ) -> bool {
        let Some(result_placement) = source.call_plan.result.as_ref() else {
            return false;
        };
        let is_gpr = |reg: &calling_conventions::MachineRegister| {
            !matches!(
                reg,
                calling_conventions::MachineRegister::Aarch64V(_)
                    | calling_conventions::MachineRegister::X86Xmm(_)
            )
        };
        let locations_match = match (result_bytes, result_placement.locations.as_slice()) {
            (
                16,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 8,
                    },
                    calling_conventions::ValueLocation::Register {
                        register: r1,
                        value_byte_offset: 8,
                        byte_size: 8,
                    },
                ],
            ) => is_gpr(r0) && is_gpr(r1),
            (
                8,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 8,
                    },
                ],
            ) => is_gpr(r0),
            (
                4,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 4,
                    },
                ],
            ) => is_gpr(r0),
            _ => false,
        };
        if result_placement.shape.byte_size != result_bytes
            || !locations_match
            || source.structural.is_none()
        {
            return false;
        }
        let mut current = result_place;
        let mut current_producer = producer_op;
        for _ in 0..5 {
            let mut next_hop: Option<(OperationId, PlaceId)> = None;
            let mut saw_return = false;
            for &(opaque_block, opaque_inst) in &self.mention_index.opaque_sites {
                let row = &source.blocks[opaque_block as usize].instructions[opaque_inst as usize];
                if row.operation != current_producer
                    && !self.is_deferred_establish(row.operation, current)
                {
                    return false;
                }
            }
            for &(_, mention_block, mention_inst) in self.mention_index.mentions_of(current) {
                let block = &source.blocks[mention_block as usize];
                if mention_inst == TERMINATOR_MENTION_SITE {
                    match &block.terminator {
                        LegalizedScalarTerminator::Return(_) => {
                            if next_hop.is_some() {
                                return false;
                            }
                            saw_return = true;
                        }
                        LegalizedScalarTerminator::Jump { .. }
                        | LegalizedScalarTerminator::Conditional { .. }
                        | LegalizedScalarTerminator::StructuralCase { .. }
                        | LegalizedScalarTerminator::ReturnCleanup { .. }
                        | LegalizedScalarTerminator::InvokeNoNormal { .. }
                        | LegalizedScalarTerminator::PrivilegeExit { .. } => return false,
                        LegalizedScalarTerminator::EliminateEmpty { .. }
                        | LegalizedScalarTerminator::ExternalCompletion { .. }
                        | LegalizedScalarTerminator::Crash { .. } => {}
                    }
                    continue;
                }
                let row = &block.instructions[mention_inst as usize];
                if row.operation == current_producer
                    || self.is_deferred_establish(row.operation, current)
                {
                    continue;
                }
                if next_hop.is_some() {
                    return false;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                match &row.kind {
                    Kind::StoreStructuralField {
                        destination, value, ..
                    } if *value == current
                        && self.is_deferred_store(
                            row.operation,
                            destination.place(),
                            current,
                        ) =>
                    {
                        next_hop = Some((row.operation, destination.place()));
                    }
                    Kind::StructuralLeafCopy {
                        result,
                        source: copy_src,
                        byte_offset,
                        shape,
                        indices,
                        path,
                        ..
                    } if *copy_src == current
                        && matches!(
                            path,
                            operation_operands::structural_stores::StructuralCopyPath::Ordinary(
                                segments
                            ) if segments.is_empty()
                        )
                        && *byte_offset == 0
                        && shape.byte_size == result_bytes
                        && indices.is_empty()
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && matches!(
                            result.multiplicity,
                            terminal_psi::StructuralMultiplicity::Unrestricted
                                | terminal_psi::StructuralMultiplicity::Affine
                        )
                        && !is_view_descriptor(source, result.structural_type)
                        && self.is_fragment_eligible(result.place)
                        && self.is_immutable_source(current) =>
                    {
                        next_hop = Some((row.operation, result.place));
                    }
                    Kind::EstablishRecord {
                        result,
                        fields: initializers,
                        shape,
                        ..
                    } if shape.byte_size == result_bytes
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && matches!(
                            result.multiplicity,
                            terminal_psi::StructuralMultiplicity::Unrestricted
                                | terminal_psi::StructuralMultiplicity::Affine
                        )
                        && !is_view_descriptor(source, result.structural_type)
                        && self.is_immutable_result(result.place)
                        && self.is_immutable_source(current)
                        && initializers.len() == 1
                        && matches!(
                            &initializers[0].value,
                            RecordFieldValue::Structural(arg)
                                if arg.place == current
                                    && arg.access == StructuralAccess::Owned
                                    && arg.path.is_empty()
                        )
                        && crate::instruction_selection::selection::record_input::fields(
                            source, row,
                        )
                        .is_some_and(|fields| {
                            matches!(
                                fields.as_slice(),
                                [(0, field_shape, _)]
                                    if field_shape.byte_size == shape.byte_size
                                        && field_shape.alignment >= shape.alignment
                            )
                        })
                        && crate::instruction_selection::selection::reference_input::root_type(
                            source, current,
                        )
                        .is_some_and(|root| {
                            !is_view_descriptor(source, root)
                                && source.geometry().shape(root).ok().is_some_and(|src_shape| {
                                    src_shape.byte_size >= shape.byte_size
                                        && src_shape.alignment >= shape.alignment
                                })
                                && crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
                                    root,
                                    crate::instruction_selection::selection::arrival_parameter_input::parameter(
                                        source, current,
                                    ),
                                    &[],
                                    source.geometry(),
                                )
                                .is_some_and(|geometry| {
                                    geometry.readable
                                        && geometry.byte_offset == 0
                                        && geometry.pointer_slots.is_empty()
                                        && geometry.elements.is_empty()
                                })
                        }) =>
                    {
                        next_hop = Some((row.operation, result.place));
                    }
                    _ => return false,
                }
            }
            if saw_return {
                return next_hop.is_none();
            }
            let Some((hop_op, hop_place)) = next_hop else {
                return false;
            };
            current_producer = hop_op;
            current = hop_place;
        }
        false
    }

    /// True when a 16-byte packed result flows (optionally through deferred
    /// local stores across straight-line single-predecessor blocks) exclusively
    /// to later packed vector consumers along that same straight-line chain,
    /// never escaping through other instructions, terminators, or other blocks.
    pub(crate) fn packed_result_is_local_vector_only(
        &self,
        source: &NativeFunction<'_>,
        producer_op: OperationId,
        result_place: PlaceId,
        consumer_admits: impl Fn(&LegalizedScalarInstruction, PlaceId) -> bool,
    ) -> bool {
        if source.structural.is_none() {
            return false;
        }
        let Some((def_block_idx, def_inst_idx)) = self
            .mention_index
            .mentions_of(result_place)
            .iter()
            .find_map(|&(_, b_u32, i_u32)| {
                if i_u32 == TERMINATOR_MENTION_SITE {
                    return None;
                }
                let b_idx = b_u32 as usize;
                let i_idx = i_u32 as usize;
                (source.blocks[b_idx].instructions[i_idx].operation == producer_op)
                    .then_some((b_idx, i_idx))
            })
        else {
            return false;
        };
        // Fast-path single-block chains without heap allocation when `def_block`
        // does not end in a plain ascending jump, reusing precomputed `pred_counts`.
        let first_ascending_target = match &source.blocks[def_block_idx].terminator {
            LegalizedScalarTerminator::Jump { successor, .. }
                if successor.structural_bindings.is_empty()
                    && successor.cleanup_calls.is_empty() =>
            {
                source.block_index(successor.target).filter(|&next_idx| {
                    next_idx > def_block_idx
                        && source.blocks[next_idx].id != source.entry_block
                        && source.blocks[next_idx].structural_parameters.is_empty()
                })
            }
            LegalizedScalarTerminator::EliminateEmpty { .. }
            | LegalizedScalarTerminator::InvokeNoNormal { .. }
            | LegalizedScalarTerminator::ExternalCompletion { .. }
            | LegalizedScalarTerminator::Crash { .. }
            | LegalizedScalarTerminator::PrivilegeExit { .. }
            | LegalizedScalarTerminator::StructuralCase { .. }
            | LegalizedScalarTerminator::Return(_)
            | LegalizedScalarTerminator::ReturnCleanup { .. }
            | LegalizedScalarTerminator::Jump { .. }
            | LegalizedScalarTerminator::Conditional { .. } => None,
        };
        let mut inline_chain = [def_block_idx; 8];
        let mut inline_chain_len = 1usize;
        let mut overflow_chain: Vec<usize> = Vec::new();
        if let Some(first_next) = first_ascending_target {
            let pred_counts = &self.pred_counts;
            // Build the straight-line single-predecessor block chain starting at
            // `def_block_idx` in strictly ascending block index order so lowering
            // always visits the producer before every consumer in the chain.
            if pred_counts.get(first_next).copied() == Some(1) {
                inline_chain[1] = first_next;
                inline_chain_len = 2;
                let mut cur_block = first_next;
                while let LegalizedScalarTerminator::Jump { successor, .. } =
                    &source.blocks[cur_block].terminator
                {
                    if !successor.structural_bindings.is_empty()
                        || !successor.cleanup_calls.is_empty()
                    {
                        break;
                    }
                    let Some(next_idx) = source.block_index(successor.target) else {
                        break;
                    };
                    if next_idx <= cur_block
                        || pred_counts.get(next_idx).copied() != Some(1)
                        || source.blocks[next_idx].id == source.entry_block
                        || !source.blocks[next_idx].structural_parameters.is_empty()
                    {
                        break;
                    }
                    if overflow_chain.is_empty() && inline_chain_len < inline_chain.len() {
                        inline_chain[inline_chain_len] = next_idx;
                        inline_chain_len += 1;
                    } else {
                        if overflow_chain.is_empty() {
                            overflow_chain.reserve(inline_chain_len + 4);
                            overflow_chain.extend_from_slice(&inline_chain[..inline_chain_len]);
                        }
                        overflow_chain.push(next_idx);
                    }
                    cur_block = next_idx;
                }
            }
        }
        let chain: &[usize] = if !overflow_chain.is_empty() {
            &overflow_chain
        } else {
            &inline_chain[..inline_chain_len]
        };
        let block_in_chain = |b_idx: usize| -> bool {
            if chain.len() == 1 {
                b_idx == def_block_idx
            } else {
                chain.binary_search(&b_idx).is_ok()
            }
        };
        let mut current = result_place;
        let mut current_pos = (def_block_idx, def_inst_idx);
        for _ in 0..4 {
            let mut next_hop: Option<((usize, usize), PlaceId)> = None;
            let mut packed_consumers = 0usize;
            for &(opaque_block, opaque_inst) in &self.mention_index.opaque_sites {
                let b_idx = opaque_block as usize;
                let i_idx = opaque_inst as usize;
                let inst = &source.blocks[b_idx].instructions[i_idx];
                if (b_idx, i_idx) == current_pos
                    || self.is_deferred_establish(inst.operation, current)
                {
                    continue;
                }
                if !block_in_chain(b_idx) || (b_idx, i_idx) < current_pos {
                    return false;
                }
                if next_hop.is_none() && consumer_admits(inst, current) {
                    packed_consumers += 1;
                } else {
                    return false;
                }
            }
            for &(_, mention_block, mention_inst) in self.mention_index.mentions_of(current) {
                if mention_inst == TERMINATOR_MENTION_SITE {
                    return false;
                }
                let b_idx = mention_block as usize;
                let i_idx = mention_inst as usize;
                let inst = &source.blocks[b_idx].instructions[i_idx];
                if (b_idx, i_idx) == current_pos
                    || self.is_deferred_establish(inst.operation, current)
                {
                    continue;
                }
                if !block_in_chain(b_idx) || (b_idx, i_idx) < current_pos {
                    return false;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                match &inst.kind {
                    Kind::StoreStructuralField {
                        destination, value, ..
                    } if *value == current
                        && self.is_deferred_store(inst.operation, destination.place(), current) =>
                    {
                        if next_hop.is_some() || packed_consumers > 0 {
                            return false;
                        }
                        next_hop = Some(((b_idx, i_idx), destination.place()));
                    }
                    _ if next_hop.is_none() && consumer_admits(inst, current) => {
                        packed_consumers += 1;
                    }
                    _ => return false,
                }
            }
            if let Some((hop_pos, hop_place)) = next_hop {
                current_pos = hop_pos;
                current = hop_place;
            } else {
                return packed_consumers > 0;
            }
        }
        false
    }
}
