// Support module for `load_forwarding`: performs backward CFG reachability,
// alias/barrier interference checks, block-parameter merging, and copy/zero-extend
// lowering for an individual load candidate.
use super::{ForwardingIndex, work::ForwardingWork};
use crate::selected_rewrites::successors::terminator_successors;
use crate::selected_rewrites::vector_promotion::ScratchArena;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstruction, SelectedInstructionKind, SelectedMemoryAccess, SelectedMemoryAccessRole,
    SelectedStructuralTransport, SelectedSuccessor, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
#[cfg(test)]
use selected_instructions::{SelectedInstructionId, SelectedInstructionProvenance};
use semantic_vocabulary::PlaceId;
use terminal_psi::StructuralPlaceDeclaration;

use super::StoredLoadForwardingError;
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::block_edges::edge_surface;
use crate::selected_rewrites::rewrites::place_storage::{
    extent_intersects, extent_reached_by, local_slot_is_place_storage,
    structural_place_declarations,
};
use crate::selected_rewrites::rewrites::window_hazards::{UnrosteredReach, unrostered_reach};

/// Only the index survives between candidates. Reset the walk columns on
/// entry, including after early alias, budget and barrier refusals.
#[derive(Default)]
pub(crate) struct ForwardingScratch {
    pub(crate) ready: bool,
    index: ForwardingIndex,
    visited: ScratchArena<bool>,
    resolved: ScratchArena<Option<VirtualRegisterId>>,
    merged: ScratchArena<Option<VirtualRegisterId>>,
    open: ScratchArena<bool>,
    conflicted: ScratchArena<bool>,
    walked: ScratchArena<usize>,
    between: ScratchArena<(usize, usize, usize)>,
    pending: ScratchArena<(usize, usize)>,
    deferred_index: ScratchArena<usize>,
    stack: ScratchArena<usize>,
}

pub(super) struct Admission {
    pub load_access: usize,
    pub replacement: SelectedInstruction,
    pub prefix: Vec<SelectedInstruction>,
    pub scratch: Vec<VirtualRegister>,
}

struct Forwarded {
    place: PlaceId,   // Structural place being read by the candidate load.
    byte_offset: u32, // Base byte offset (folded with constant subscript when resolved).
    byte_count: u32,  // Exact load width in bytes including the full packed extent.
    sequence_index: Option<semantic_vocabulary::ValueId>, // Dynamic byte-sequence index when not constant-folded.
}

impl Forwarded {
    fn intersects(&self, access: &SelectedMemoryAccess) -> bool {
        extent_intersects(
            self.byte_offset,
            self.byte_count,
            self.sequence_index.is_some(),
            access,
        )
    }

    fn reached_by<'a>(
        &self,
        access: &SelectedMemoryAccess,
        index: &ForwardingIndex,
        instruction_rows: impl Iterator<Item = &'a SelectedMemoryAccess>,
    ) -> bool {
        extent_reached_by(
            self.byte_offset,
            self.byte_count,
            self.sequence_index.is_some(),
            access,
            |value| index.constant(value),
            instruction_rows,
        )
    }
}

pub(super) fn admit(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    block_index: usize,
    load_index: usize,
    environment: &ValidatedTargetRegisterEnvironment,
    work: &mut ForwardingWork,
    cached_index: &mut Option<Box<ForwardingScratch>>,
) -> Result<Admission, StoredLoadForwardingError> {
    work.scan(1)?;
    let (plan, function) = crate::selected_rewrites::rewrites::plan_function(
        source,
        function_index,
        environment,
        || StoredLoadForwardingError::SourceMismatch,
    )?;
    let forwarded_load = function
        .blocks
        .get(block_index)
        .and_then(|block| block.instructions.get(load_index))
        .ok_or(StoredLoadForwardingError::SourceMismatch)?;
    if crate::selected_rewrites::rewrites::belongs_to_normalized_foreign_call(
        function,
        forwarded_load,
    ) {
        return Err(StoredLoadForwardingError::UnsupportedInstruction);
    }
    let load = forwarded_load.id;
    let scratch = cached_index.get_or_insert_with(Box::default);
    let index = &mut scratch.index;
    if !scratch.ready {
        index.rebuild(
            function,
            plan.contracts.inlined_callees(),
            plan.contracts.specialized_clones(),
            work,
        )?;
        scratch.ready = true;
    }
    work.scan(1)?;
    let positions = index.rows_for(load);
    if positions.is_empty() {
        return Err(StoredLoadForwardingError::UnsupportedInstruction);
    }
    let &[(_, load_access)] = positions else {
        return Err(StoredLoadForwardingError::UnsupportedPair);
    };
    let read = &function.memory_accesses[load_access];
    // Cloned memory accesses from an inlined callee keep that callee's local
    // `PlaceId` and `ValueId` namespaces (and nested inlines collapse onto the
    // outer call site), so never equate them with caller places.
    if index.is_inlined_origin(read.origin) {
        return Err(StoredLoadForwardingError::UnsupportedPair);
    }
    if let Some(slot) = index.frames.local(forwarded_load) {
        let site = super::frame::FrameLoad {
            plan,
            function_index,
            block_index,
            position: load_index,
            load_access,
            slot,
            environment,
        };
        if let Some(admitted) = site.forward(index, work)? {
            return Ok(admitted);
        }
    }
    let indexed = matches!(forwarded_load.kind, SelectedInstructionKind::Load8Indexed);
    let (encoded_offset, width) = if indexed {
        (0, 1)
    } else {
        direct_load(forwarded_load.kind).ok_or(StoredLoadForwardingError::UnsupportedInstruction)?
    };
    if width > 8 && forwarded_load.provenance.has_any_obligations() {
        return Err(StoredLoadForwardingError::UnsupportedUse);
    }
    let sequence_index = match read.role {
        SelectedMemoryAccessRole::ReadPlace
            if !indexed && read.byte_offset == encoded_offset && read.byte_count == width =>
        {
            None
        }
        SelectedMemoryAccessRole::ReadByteSequence { index, .. }
            if indexed && read.byte_count == width =>
        {
            Some(index)
        }
        SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::ReadByteSequence { .. }
        | SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSequence { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. }
        | SelectedMemoryAccessRole::WritePlace
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::WriteBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::WriteBackingSpan
        | SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::WriteLocal { .. }
        | SelectedMemoryAccessRole::AddressLocal { .. }
        | SelectedMemoryAccessRole::WriteOutgoing { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => {
            return Err(StoredLoadForwardingError::UnsupportedPair);
        }
    };
    let mut forwarded = Forwarded {
        place: read.place,
        byte_offset: read.byte_offset,
        byte_count: width,
        sequence_index,
    };
    if forwarded.sequence_index.is_some() {
        work.scan(index.constant_lookup_steps())?;
    }
    if let Some(subscript) = forwarded.sequence_index
        && let Some(landed) = index.constant(subscript)
        && let Some(position) = u64::from(forwarded.byte_offset).checked_add(landed)
        && let Ok(position) = u32::try_from(position)
    {
        forwarded.byte_offset = position;
        forwarded.byte_count = 1;
        forwarded.sequence_index = None;
    }
    work.scan(forwarded_load.operands.len())?;
    let output = single_def(forwarded_load)?;
    let output_register = function
        .virtual_register(output)
        .ok_or(StoredLoadForwardingError::UnsupportedPair)?;
    let VirtualRegisterOrigin::InstructionResult {
        instruction: output_instruction,
        ..
    } = output_register.origin
    else {
        return Err(StoredLoadForwardingError::UnsupportedUse);
    };
    if output_instruction != load {
        return Err(StoredLoadForwardingError::UnsupportedUse);
    }
    let load_row = environment
        .constraint(forwarded_load.constraint)
        .ok_or(StoredLoadForwardingError::ConstraintMismatch)?;
    let load_shape = if indexed {
        load_row.operands.len() == 3
            && load_row.operands[0].operand == 0
            && load_row.operands[0].access == RegisterOperandAccess::Use
            && load_row.operands[1].operand == 1
            && load_row.operands[1].access == RegisterOperandAccess::Use
            && load_row.operands[2].operand == 2
            && load_row.operands[2].access == RegisterOperandAccess::Def
            && load_row.operands[2].class == output_register.class
    } else {
        load_row.operands.len() == 2
            && load_row.operands[0].operand == 0
            && load_row.operands[0].access == RegisterOperandAccess::Use
            && load_row.operands[1].operand == 1
            && load_row.operands[1].access == RegisterOperandAccess::Def
            && load_row.operands[1].class == output_register.class
    };
    if !load_shape {
        return Err(StoredLoadForwardingError::ConstraintMismatch);
    }
    work.scan(function.blocks.len())?;
    let structural_places = structural_place_declarations(function);
    let visited = scratch.visited.filled(function.blocks.len(), false);
    let resolved = scratch.resolved.filled(function.blocks.len(), None);
    let mut deferred = Vec::new();
    let walked = scratch.walked.reset();
    let between = scratch.between.reset();
    let mut crossed = Vec::new();
    let pending = scratch.pending.reset();
    pending.push((block_index, load_index));
    while let Some((cursor, cursor_end)) = pending.pop() {
        work.scan(1)?;
        if visited[cursor] {
            continue;
        }
        visited[cursor] = true;
        walked.push(cursor);
        let current = &function.blocks[cursor];
        let mut found = None;
        for candidate_index in (0..cursor_end).rev() {
            let candidate = &current.instructions[candidate_index];
            work.scan(1)?;
            reject_barrier(candidate)?;
            let accesses = candidate_accesses(
                function,
                index,
                &forwarded,
                candidate,
                structural_places,
                work,
            )?;
            if accesses.interfered {
                found = Some(forwarding_source(
                    candidate,
                    accesses
                        .single
                        .ok_or(StoredLoadForwardingError::AliasingWrite)?,
                    &forwarded,
                    function,
                    environment,
                    work,
                    index,
                )?);
                between.push((cursor, candidate_index + 1, cursor_end));
                break;
            }
            if let Some(row) = accesses.single {
                work.scan(candidate.operands.len())?;
                if matches!(candidate.kind, SelectedInstructionKind::Load8Indexed) {
                    work.scan(index.constant_lookup_steps())?;
                }
                if let Some(reused) =
                    load_reuse_source(candidate, row, &forwarded, function, environment, index)
                {
                    found = Some(reused);
                    between.push((cursor, candidate_index + 1, cursor_end));
                    break;
                }
            }
            if !accesses.has_row {
                reject_unaccounted(candidate)?;
            }
        }
        if let Some(value) = found {
            resolved[cursor] = Some(value);
            continue;
        }
        between.push((cursor, 0, cursor_end));
        if current.id == function.entry_block {
            return Err(StoredLoadForwardingError::UnsupportedPair);
        }
        work.scan(1)?;
        let incoming = index.predecessors_of(cursor);
        if incoming.is_empty() {
            return Err(StoredLoadForwardingError::UnsupportedPair);
        }
        work.scan(incoming.len())?;
        for &predecessor_index in incoming {
            let predecessor = &function.blocks[predecessor_index];
            let successors = terminator_successors(&predecessor.terminator);
            work.scan(successors.len())?;
            let edges = successors
                .into_iter()
                .filter(|successor| successor.block == current.id);
            let terminator = terminator_instruction(&predecessor.terminator);
            if terminator.kind.is_call_or_barrier() {
                return Err(StoredLoadForwardingError::UnsupportedInstruction);
            }
            if candidate_accesses(
                function,
                index,
                &forwarded,
                terminator,
                structural_places,
                work,
            )?
            .interfered
            {
                return Err(StoredLoadForwardingError::AliasingWrite);
            }
            crossed.extend(edges.map(|edge| (predecessor_index, cursor, edge)));
            if !visited[predecessor_index] {
                pending.push((predecessor_index, predecessor.instructions.len()));
            }
        }
        deferred.push((cursor, incoming));
    }
    let merged = scratch.merged.filled(function.blocks.len(), None);

    loop {
        if resolved[block_index].is_some() {
            break;
        }
        let mut progressed = false;
        for (block, predecessors) in &deferred {
            work.scan(1)?;
            if resolved[*block].is_some() {
                continue;
            }
            work.scan(predecessors.len())?;
            let mut values = predecessors
                .iter()
                .map(|predecessor| resolved[*predecessor]);
            if let Some(Some(first)) = values.next()
                && values.all(|value| value == Some(first))
            {
                resolved[*block] = Some(first);
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }
    let open = scratch.open.filled(function.blocks.len(), false);
    work.scan(deferred.len())?;
    for (block, _) in &deferred {
        open[*block] = resolved[*block].is_none();
    }
    let conflicted = scratch.conflicted.filled(function.blocks.len(), false);
    loop {
        let mut progressed = false;
        for (block, predecessors) in &deferred {
            work.scan(1)?;
            if !open[*block] || conflicted[*block] {
                continue;
            }
            // Check reachability, then compare or merge the incoming values.
            work.scan(predecessors.len())?;
            if predecessors
                .iter()
                .all(|predecessor| resolved[*predecessor].is_some())
            {
                work.scan(predecessors.len())?;
                let mut legs = predecessors
                    .iter()
                    .map(|predecessor| resolved[*predecessor].unwrap());
                let first = legs.next().unwrap();
                if legs.all(|leg| leg == first) {
                    if resolved[*block] != Some(first) {
                        resolved[*block] = Some(first);
                        progressed = true;
                    }
                    merged[*block] = None;
                } else if let Some(parameter) =
                    merged_parameter(*block, predecessors, resolved, function, work)?
                {
                    if resolved[*block] != Some(parameter) {
                        resolved[*block] = Some(parameter);
                        progressed = true;
                    }
                    merged[*block] = Some(parameter);
                } else {
                    conflicted[*block] = true;
                    resolved[*block] = None;
                    merged[*block] = None;
                    progressed = true;
                }
                continue;
            }
            let mut candidate = None;
            let mut conflict = false;
            work.scan(predecessors.len())?;
            for predecessor in *predecessors {
                if conflicted[*predecessor] {
                    conflict = true;
                    break;
                }
                if let Some(register) = resolved[*predecessor] {
                    match candidate {
                        None => candidate = Some(register),
                        Some(current) if current == register => {}
                        Some(_) => {
                            conflict = true;
                            break;
                        }
                    }
                }
            }
            if conflict {
                conflicted[*block] = true;
                resolved[*block] = None;
                merged[*block] = None;
                progressed = true;
            } else if resolved[*block] != candidate {
                resolved[*block] = candidate;
                merged[*block] = None;
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }
    let value = resolved[block_index].ok_or(StoredLoadForwardingError::UnsupportedPair)?;
    let head_looped = {
        let deferred_index = scratch
            .deferred_index
            .filled(function.blocks.len(), usize::MAX);
        work.scan(deferred.len())?;
        for (entry_index, (block, _)) in deferred.iter().enumerate() {
            deferred_index[*block] = entry_index;
        }
        let seen = scratch.visited.filled(function.blocks.len(), false);
        let stack = scratch.stack.reset();
        if let Some((_, predecessors)) = deferred.get(deferred_index[block_index]) {
            work.scan(predecessors.len())?;
            stack.extend(
                predecessors
                    .iter()
                    .copied()
                    .filter(|predecessor| deferred_index[*predecessor] != usize::MAX),
            );
        }
        let mut loops = false;
        while let Some(block) = stack.pop() {
            work.scan(1)?;
            if block == block_index {
                loops = true;
                break;
            }
            if seen[block] {
                continue;
            }
            seen[block] = true;
            let entry_index = deferred_index[block];
            if entry_index != usize::MAX {
                let predecessors = &deferred[entry_index].1;
                work.scan(predecessors.len())?;
                stack.extend(
                    predecessors
                        .iter()
                        .copied()
                        .filter(|predecessor| deferred_index[*predecessor] != usize::MAX),
                );
            }
        }
        loops
    };
    if head_looped {
        let tail = &function.blocks[block_index].instructions[load_index + 1..];
        for candidate in tail {
            work.scan(1)?;
            reject_barrier(candidate)?;
            let accesses = candidate_accesses(
                function,
                index,
                &forwarded,
                candidate,
                structural_places,
                work,
            )?;
            if accesses.interfered {
                let row = accesses
                    .single
                    .ok_or(StoredLoadForwardingError::AliasingWrite)?;
                if forwarding_source(
                    candidate,
                    row,
                    &forwarded,
                    function,
                    environment,
                    work,
                    index,
                )? != value
                {
                    return Err(StoredLoadForwardingError::AliasingWrite);
                }
                continue;
            }
            if !accesses.has_row {
                reject_unaccounted(candidate)?;
            }
        }
        between.push((
            block_index,
            load_index + 1,
            function.blocks[block_index].instructions.len(),
        ));
    }
    if value == output {
        return Err(StoredLoadForwardingError::UnsupportedUse);
    }
    let value_register = function
        .virtual_register(value)
        .ok_or(StoredLoadForwardingError::UnsupportedPair)?;
    for (predecessor, target, successor) in &crossed {
        work.scan(1)?;
        work.scan(edge_surface(successor))?;
        edge_preserves(
            successor,
            &forwarded,
            resolved[*predecessor],
            merged[*target],
            output,
        )?;
    }
    for (walked_block, start, end) in between.iter() {
        for instruction in &function.blocks[*walked_block].instructions[*start..*end] {
            work.scan(1)?;
            work.scan(instruction.operands.len())?;
            registers_untouched(instruction, resolved[*walked_block], output)?;
        }
    }
    for walked_block in walked.iter() {
        if *walked_block != block_index || head_looped {
            let terminator = terminator_instruction(&function.blocks[*walked_block].terminator);
            work.scan(terminator.operands.len())?;
            registers_untouched(terminator, resolved[*walked_block], output)?;
        }
    }
    let mismatch = || StoredLoadForwardingError::ConstraintMismatch;
    let (kind, copy) = if forwarded.byte_count > 8 {
        let keys = environment.selected_keys();
        let (kind, key) = match forwarded.byte_count {
            32 => (
                SelectedInstructionKind::PackedCopy256Reg,
                keys.packed_copy_256_reg,
            ),
            64 => (
                SelectedInstructionKind::PackedCopy512Reg,
                keys.packed_copy_512_reg,
            ),
            _ => return Err(mismatch()),
        };
        let row = environment
            .constraint(key.ok_or_else(mismatch)?)
            .ok_or_else(mismatch)?;
        let [input, result] = row.operands.as_slice() else {
            return Err(mismatch());
        };
        if input.access != RegisterOperandAccess::Use
            || result.access != RegisterOperandAccess::Def
            || input.class != value_register.class
            || result.class != output_register.class
            || input.class != result.class
        {
            return Err(mismatch());
        }
        (kind, row)
    } else {
        let copy = crate::selected_rewrites::rewrites::integer_copy_row(
            environment,
            value_register.class,
            output_register.class,
            mismatch,
        )?;
        let kind = match forwarded.byte_count {
            8 => SelectedInstructionKind::CopyI64,
            4 => SelectedInstructionKind::ZeroExtendU32,
            2 => SelectedInstructionKind::ZeroExtendU16,
            1 => SelectedInstructionKind::ZeroExtendU8,
            _ => return Err(mismatch()),
        };
        (kind, copy)
    };
    // A successful edit detaches the selected function and removes its load row.
    work.scan(plan.functions.len())?;
    work.scan(function.blocks.len())?;
    work.scan(function.blocks[block_index].instructions.len())?;
    work.scan(function.memory_accesses.len())?;
    work.scan(function.virtual_registers.len())?;
    Ok(Admission {
        replacement: crate::selected_rewrites::rewrites::selected_operands::copy_shaped(
            load,
            kind,
            copy,
            value,
            output,
            forwarded_load.provenance.clone(),
        ),
        load_access,
        prefix: Vec::new(),
        scratch: Vec::new(),
    })
}

fn single_def(
    instruction: &SelectedInstruction,
) -> Result<VirtualRegisterId, StoredLoadForwardingError> {
    let mut defs = instruction
        .operands
        .iter()
        .filter(|operand| operand.access == RegisterOperandAccess::Def);
    let result = defs
        .next()
        .ok_or(StoredLoadForwardingError::UnsupportedInstruction)?;
    if defs.next().is_some()
        || result.fixed_view.is_some()
        || result.tied_to.is_some()
        || result.early_clobber
    {
        return Err(StoredLoadForwardingError::UnsupportedUse);
    }
    Ok(result.virtual_register)
}

fn interferes<'a>(
    forwarded: &Forwarded,
    access: &SelectedMemoryAccess,
    structural_places: &[StructuralPlaceDeclaration],
    facts: &ForwardingIndex,
    instruction_rows: impl Iterator<Item = &'a SelectedMemoryAccess>,
) -> bool {
    if facts.is_inlined_origin(access.origin) {
        // An inlined callee's `access.place` is in the callee's local `PlaceId`
        // namespace and may alias any caller place at any offset. Only reads,
        // outgoing-argument staging, and the callee's own private inlined stack
        // slots are disjoint from caller structural places.
        return match access.role {
            SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. } => true,
            SelectedMemoryAccessRole::WriteLocal { slot }
            | SelectedMemoryAccessRole::AddressLocal { slot } => {
                !matches!(slot, LocalStorageSlotId::Inlined { .. })
            }
            SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::ReadLocal { .. }
            | SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
        };
    }
    match access.role {
        SelectedMemoryAccessRole::WriteBacking | SelectedMemoryAccessRole::WriteBackingSpan => true,
        SelectedMemoryAccessRole::WritePlace => {
            access.place != forwarded.place || forwarded.intersects(access)
        }
        SelectedMemoryAccessRole::WriteByteSequence { .. }
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. } => {
            access.place != forwarded.place || forwarded.reached_by(access, facts, instruction_rows)
        }
        SelectedMemoryAccessRole::WriteLocal { slot } => {
            (access.place != forwarded.place
                && local_slot_is_place_storage(slot, access.place, structural_places))
                || (local_slot_is_place_storage(slot, forwarded.place, structural_places)
                    && forwarded.intersects(access))
        }
        SelectedMemoryAccessRole::AddressLocal { slot } => {
            local_slot_is_place_storage(slot, access.place, structural_places)
        }
        SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::ReadByteSequence { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteOutgoing { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
    }
}

// Only plain loads produce the same bits for an equal byte extent. In
// particular, a memory broadcast cannot supply a narrower scalar read.
fn direct_load(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    use SelectedInstructionKind as Kind;
    if !matches!(
        kind,
        Kind::Load8 { .. }
            | Kind::Load16 { .. }
            | Kind::Load32 { .. }
            | Kind::Load64 { .. }
            | Kind::PackedLoad256 { .. }
            | Kind::PackedLoad512 { .. }
    ) {
        return None;
    }
    let (false, offset, width) = kind.pointer_access()? else {
        return None;
    };
    Some((offset, u32::try_from(width).ok()?))
}

fn load_reuse_source(
    instruction: &SelectedInstruction,
    row: &SelectedMemoryAccess,
    forwarded: &Forwarded,
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    facts: &ForwardingIndex,
) -> Option<VirtualRegisterId> {
    if facts.is_inlined_origin(row.origin) || row.place != forwarded.place {
        return None;
    }
    let matches_read = match (instruction.kind, row.role) {
        (kind, SelectedMemoryAccessRole::ReadPlace) => {
            forwarded.sequence_index.is_none()
                && direct_load(kind) == Some((forwarded.byte_offset, forwarded.byte_count))
                && row.byte_offset == forwarded.byte_offset
                && row.byte_count == forwarded.byte_count
        }
        (
            SelectedInstructionKind::Load8Indexed,
            SelectedMemoryAccessRole::ReadByteSequence { index, .. },
        ) => {
            if forwarded.byte_count != 1 || row.byte_count != 1 {
                false
            } else if let Some(target_idx) = forwarded.sequence_index {
                index == target_idx && row.byte_offset == forwarded.byte_offset
            } else if let Some(landed) = facts.constant(index)
                && let Some(wide_position) = u64::from(row.byte_offset).checked_add(landed)
                && let Ok(byte_position) = u32::try_from(wide_position)
            {
                byte_position == forwarded.byte_offset
            } else {
                false
            }
        }
        _ => false,
    };
    if !matches_read {
        return None;
    }
    let def = single_def(instruction).ok()?;
    let register = function.virtual_register(def)?;
    if !matches!(
        register.origin,
        VirtualRegisterOrigin::InstructionResult { instruction: id, .. } if id == instruction.id
    ) {
        return None;
    }
    let row_constraint = environment.constraint(instruction.constraint)?;
    let expected_operands = if matches!(instruction.kind, SelectedInstructionKind::Load8Indexed) {
        3
    } else {
        2
    };
    if row_constraint.operands.len() != expected_operands {
        return None;
    }
    Some(def)
}

fn forwarding_source(
    instruction: &SelectedInstruction,
    row: &SelectedMemoryAccess,
    forwarded: &Forwarded,
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    work: &mut ForwardingWork,
    facts: &ForwardingIndex,
) -> Result<VirtualRegisterId, StoredLoadForwardingError> {
    work.scan(instruction.operands.len())?;
    let reject = || StoredLoadForwardingError::AliasingWrite;
    let structural_places = structural_place_declarations(function);
    // Wide reuse requires a prior load, including on loop backedges.
    if forwarded.byte_count > 8
        || facts.is_inlined_origin(row.origin)
        || row.place != forwarded.place
    {
        return Err(reject());
    }
    if let SelectedMemoryAccessRole::WriteByteSequence { index, .. } = row.role {
        if forwarded.sequence_index != Some(index) {
            work.scan(facts.constant_lookup_steps())?;
            if forwarded.sequence_index.is_some() {
                work.scan(facts.constant_lookup_steps())?;
            }
        }
        return sequence_source(instruction, forwarded, row, index, facts, environment);
    }
    work.scan(structural_places.len())?;
    if row.byte_offset != forwarded.byte_offset || row.byte_count != forwarded.byte_count {
        return Err(reject());
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted forwarding-store matcher; all other kinds fail closed with AliasingWrite.
    match instruction.kind {
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } => {
            let place_route = match (forwarded.sequence_index, row.role) {
                (None, SelectedMemoryAccessRole::WritePlace) => {
                    byte_offset == forwarded.byte_offset
                        && u32::from(byte_size) == forwarded.byte_count
                }
                (None, SelectedMemoryAccessRole::WriteLocal { slot }) => {
                    byte_offset == forwarded.byte_offset
                        && u32::from(byte_size) == forwarded.byte_count
                        && local_slot_is_place_storage(slot, forwarded.place, structural_places)
                }
                _ => false,
            };
            if !place_route {
                return Err(reject());
            }
            place_store_value(instruction, environment)
        }
        SelectedInstructionKind::Store64 {
            slot: packed_slot,
            byte_offset,
        } if let FrameStorageSlotId::Local(slot) = packed_slot.expand() => {
            if byte_offset != forwarded.byte_offset || forwarded.byte_count != 8 {
                return Err(reject());
            }
            if row.role != (SelectedMemoryAccessRole::WriteLocal { slot })
                || !local_slot_is_place_storage(slot, forwarded.place, structural_places)
            {
                return Err(reject());
            }
            if environment.selected_keys().store64 != Some(instruction.constraint) {
                return Err(StoredLoadForwardingError::ConstraintMismatch);
            }
            let row_constraint = environment
                .constraint(instruction.constraint)
                .ok_or(StoredLoadForwardingError::ConstraintMismatch)?;
            let mut stored = row_constraint
                .operands
                .iter()
                .filter(|operand| operand.access == RegisterOperandAccess::Use);
            if stored.next().is_none_or(|operand| operand.operand != 0) || stored.next().is_some() {
                return Err(StoredLoadForwardingError::ConstraintMismatch);
            }
            let mut uses = instruction
                .operands
                .iter()
                .filter(|operand| operand.access == RegisterOperandAccess::Use);
            let value = uses.next().ok_or_else(reject)?;
            if uses.next().is_some() || value.operand != 0 {
                return Err(reject());
            }
            Ok(value.virtual_register)
        }
        _ => Err(reject()),
    }
}

fn place_store_value(
    instruction: &SelectedInstruction,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<VirtualRegisterId, StoredLoadForwardingError> {
    let reject = || StoredLoadForwardingError::AliasingWrite;
    let row_constraint = environment
        .constraint(instruction.constraint)
        .ok_or(StoredLoadForwardingError::ConstraintMismatch)?;
    if !crate::selected_rewrites::rewrites::declares_pair(
        row_constraint,
        RegisterOperandAccess::Use,
        RegisterOperandAccess::Use,
    ) {
        return Err(StoredLoadForwardingError::ConstraintMismatch);
    }
    let mut uses = instruction
        .operands
        .iter()
        .filter(|operand| operand.access == RegisterOperandAccess::Use);
    let pointer = uses.next().ok_or_else(reject)?;
    let value = uses.next().ok_or_else(reject)?;
    if uses.next().is_some() || pointer.operand != 0 || value.operand != 1 {
        return Err(reject());
    }
    Ok(value.virtual_register)
}

fn sequence_source(
    instruction: &SelectedInstruction,
    forwarded: &Forwarded,
    row: &SelectedMemoryAccess,
    written: semantic_vocabulary::ValueId,
    facts: &ForwardingIndex,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<VirtualRegisterId, StoredLoadForwardingError> {
    let reject = || StoredLoadForwardingError::AliasingWrite;
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::Store {
            byte_offset: 0,
            byte_size: 1
        }
    ) || row.byte_count != 1
    {
        return Err(reject());
    }
    let lands_on_read = match forwarded.sequence_index {
        None => {
            forwarded.byte_count == 1
                && facts
                    .constant(written)
                    .and_then(|landed| u64::from(row.byte_offset).checked_add(landed))
                    == Some(u64::from(forwarded.byte_offset))
        }
        Some(index) if written == index => row.byte_offset == forwarded.byte_offset,
        Some(index) => match (facts.constant(written), facts.constant(index)) {
            (Some(written), Some(read)) => {
                u64::from(row.byte_offset).checked_add(written)
                    == u64::from(forwarded.byte_offset).checked_add(read)
            }
            _ => false,
        },
    };
    if !lands_on_read {
        return Err(reject());
    }
    place_store_value(instruction, environment)
}

fn edge_preserves(
    successor: &SelectedSuccessor,
    _forwarded: &Forwarded,
    carried: Option<VirtualRegisterId>,
    defined: Option<VirtualRegisterId>,
    output: VirtualRegisterId,
) -> Result<(), StoredLoadForwardingError> {
    for binding in &successor.bindings {
        if let SelectedValueTransport::Registers {
            argument,
            parameter,
        } = binding.transport
        {
            if Some(parameter) == defined {
                if Some(argument) != carried {
                    return Err(StoredLoadForwardingError::UnsupportedUse);
                }
                continue;
            }
            if Some(parameter) == carried || parameter == output {
                return Err(StoredLoadForwardingError::UnsupportedUse);
            }
        }
    }
    for binding in &successor.structural_bindings {
        let destination = match binding.transport {
            SelectedStructuralTransport::Unused => continue,
            SelectedStructuralTransport::WholeValue { destination, .. }
            | SelectedStructuralTransport::ScalarReference { destination, .. }
            | SelectedStructuralTransport::Address { destination, .. } => destination,
        };
        if destination.structural_place().is_some() {
            return Err(StoredLoadForwardingError::AliasingWrite);
        }
    }
    if let Some(case) = &successor.structural_case {
        if case.source.place().is_some() || !case.cleanup_actions.is_empty() {
            return Err(StoredLoadForwardingError::AliasingWrite);
        }
        for payload in &case.payloads {
            let parameter = match payload.transport {
                SelectedCasePayloadTransport::Unused => continue,
                SelectedCasePayloadTransport::Unmaterialized { parameter }
                | SelectedCasePayloadTransport::Registers { parameter, .. } => parameter,
            };
            if Some(parameter) == carried || Some(parameter) == defined || parameter == output {
                return Err(StoredLoadForwardingError::UnsupportedUse);
            }
        }
    }
    Ok(())
}

fn registers_untouched(
    instruction: &SelectedInstruction,
    carried: Option<VirtualRegisterId>,
    output: VirtualRegisterId,
) -> Result<(), StoredLoadForwardingError> {
    for operand in &instruction.operands {
        if operand.access != RegisterOperandAccess::Use
            && (Some(operand.virtual_register) == carried || operand.virtual_register == output)
        {
            return Err(StoredLoadForwardingError::UnsupportedUse);
        }
    }
    Ok(())
}

fn merged_parameter(
    block: usize,
    predecessors: &[usize],
    resolved: &[Option<VirtualRegisterId>],
    function: &SelectedFunction,
    work: &mut ForwardingWork,
) -> Result<Option<VirtualRegisterId>, StoredLoadForwardingError> {
    let block_id = function.blocks[block].id;
    work.scan(function.virtual_registers.len())?;
    for register in &function.virtual_registers {
        let VirtualRegisterOrigin::BlockParameter {
            block: parameter_block,
            ..
        } = register.origin
        else {
            continue;
        };
        if parameter_block != block_id {
            continue;
        }
        let mut binds = true;
        for predecessor in predecessors {
            work.scan(1)?;
            let successors = terminator_successors(&function.blocks[*predecessor].terminator);
            work.scan(successors.len())?;
            for edge in successors {
                if edge.block != block_id {
                    continue;
                }
                work.scan(edge.bindings.len())?;
                let mut arguments =
                    edge.bindings
                        .iter()
                        .filter_map(|binding| match binding.transport {
                            SelectedValueTransport::Registers {
                                argument,
                                parameter,
                            } if parameter == register.id => Some(argument),
                            SelectedValueTransport::Registers { .. }
                            | SelectedValueTransport::Unused => None,
                        });
                let Some(argument) = arguments.next() else {
                    binds = false;
                    break;
                };
                if arguments.next().is_some() || Some(argument) != resolved[*predecessor] {
                    binds = false;
                    break;
                }
            }
            if !binds {
                break;
            }
        }
        if binds {
            return Ok(Some(register.id));
        }
    }
    Ok(None)
}

#[derive(Default)]
struct CandidateAccesses<'function> {
    single: Option<&'function SelectedMemoryAccess>, // Populated only when the instruction owns exactly one access row.
    has_row: bool, // True if the instruction appears in `function.memory_accesses` at all.
    interfered: bool, // True if any of the instruction's access rows may alias `Forwarded`.
}

fn candidate_accesses<'function>(
    function: &'function SelectedFunction,
    index: &ForwardingIndex,
    forwarded: &Forwarded,
    candidate: &SelectedInstruction,
    structural_places: &[StructuralPlaceDeclaration],
    work: &mut ForwardingWork,
) -> Result<CandidateAccesses<'function>, StoredLoadForwardingError> {
    work.scan(1)?;
    let mut result = CandidateAccesses::default();
    let positions = index.rows_for(candidate.id);
    if positions.is_empty() {
        return Ok(result);
    }
    work.scan(positions.len())?;
    let instruction_rows = || {
        positions
            .iter()
            .map(|&(_, position)| &function.memory_accesses[position])
    };
    for access in instruction_rows() {
        result.single = (!result.has_row).then_some(access);
        result.has_row = true;
        match access.role {
            SelectedMemoryAccessRole::AddressLocal { .. } => work.scan(structural_places.len())?,
            SelectedMemoryAccessRole::WriteLocal { .. } => {
                // The store can touch either its authored place or the forwarded place.
                work.scan(structural_places.len())?;
                work.scan(structural_places.len())?;
            }
            SelectedMemoryAccessRole::WriteByteSequence { .. }
                if !index.is_inlined_origin(access.origin) && access.place == forwarded.place =>
            {
                work.scan(index.constant_lookup_steps())?;
            }
            SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                if !index.is_inlined_origin(access.origin) && access.place == forwarded.place =>
            {
                // Resolving the position visits these rows and looks up at
                // most one constant subscript per row.
                work.scan(positions.len())?;
                work.scan(
                    positions
                        .len()
                        .checked_mul(index.constant_lookup_steps())
                        .ok_or(StoredLoadForwardingError::IdentityOverflow)?,
                )?;
            }
            SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::ReadLocal { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
        }
        result.interfered |= interferes(
            forwarded,
            access,
            structural_places,
            index,
            instruction_rows(),
        );
    }
    Ok(result)
}

fn reject_barrier(instruction: &SelectedInstruction) -> Result<(), StoredLoadForwardingError> {
    if instruction.kind.is_call_or_barrier() || instruction.kind.is_control_flow_terminator() {
        return Err(StoredLoadForwardingError::UnsupportedInstruction);
    }
    Ok(())
}

fn reject_unaccounted(instruction: &SelectedInstruction) -> Result<(), StoredLoadForwardingError> {
    match unrostered_reach(instruction) {
        UnrosteredReach::Private => Ok(()),
        UnrosteredReach::Store => Err(StoredLoadForwardingError::AliasingWrite),
        UnrosteredReach::Unaccounted => Err(StoredLoadForwardingError::UnsupportedInstruction),
    }
}

#[cfg(test)]
mod backing_tests;

#[cfg(test)]
mod barrier_tests {
    use super::*;
    use register_model::RegisterConstraintKey;
    use selected_instructions::{LocalStorageSlotId, SelectedCallTarget};
    use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, PlaceId};

    fn dummy_inst(kind: SelectedInstructionKind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn reject_barrier_refuses_all_calls_barriers_and_control_flow() {
        let machine = MachineId::new(1).unwrap();
        let boundary = BoundaryMachineId::new(1).unwrap();
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let refused = [
            SelectedInstructionKind::NormalizedForeignCall {
                boundary,
                ordinal: 0,
            },
            SelectedInstructionKind::TailCall {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::InvokeNoNormal {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::CallScalar {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::AtomicFence,
            SelectedInstructionKind::AccessorScalarAccess {
                form: selected_instructions::AccessorScalarForm {
                    write: false,
                    bytes: 4,
                },
                contract: selected_instructions::SelectedPayloads::default()
                    .accessor_contracts
                    .push([0; 32]),
                byte_offset: 0,
            },
            SelectedInstructionKind::AccessorScalarAccess {
                form: selected_instructions::AccessorScalarForm {
                    write: true,
                    bytes: 4,
                },
                contract: selected_instructions::SelectedPayloads::default()
                    .accessor_contracts
                    .push([0; 32]),
                byte_offset: 4,
            },
            SelectedInstructionKind::PortWrite {
                service: semantic_vocabulary::ServiceId::new(1).unwrap(),
                port: 0x3f8,
                value: 0x55,
            },
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::PortWrite,
            },
            SelectedInstructionKind::SaveFloatingControl { slot: slot.into() },
            SelectedInstructionKind::RestoreFloatingControl { slot: slot.into() },
            SelectedInstructionKind::Crash,
            SelectedInstructionKind::PrivilegedCrash,
            SelectedInstructionKind::BranchIfZeroI64,
            SelectedInstructionKind::BranchIfNonZeroI64,
            SelectedInstructionKind::Jump,
            SelectedInstructionKind::ReturnUnit,
        ];
        for kind in refused {
            assert_eq!(
                reject_barrier(&dummy_inst(kind)),
                Err(StoredLoadForwardingError::UnsupportedInstruction),
                "{kind:?} must be rejected by load-forwarding barrier check"
            );
        }

        let permitted = [
            SelectedInstructionKind::CopyI64,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            SelectedInstructionKind::CompareI64,
        ];
        for kind in permitted {
            assert_eq!(
                reject_barrier(&dummy_inst(kind)),
                Ok(()),
                "{kind:?} should not be rejected as a barrier"
            );
        }
    }
}
