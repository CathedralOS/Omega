use super::work::ForwardingWork;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, SelectedCasePayloadTransport, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedMemoryAccess, SelectedMemoryAccessRole, SelectedStructuralTransport, SelectedSuccessor,
    SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::PlaceId;
use std::collections::HashMap;
use terminal_psi::StructuralPlaceDeclaration;

use super::StoredLoadForwardingError;
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::block_edges::{edge_surface, terminator_successors};
use crate::selected_rewrites::rewrites::place_storage::{
    constant_index, extent_intersects, extent_reached_by, local_slot_is_place_storage,
    structural_place_declarations,
};
use crate::selected_rewrites::rewrites::window_hazards::{UnrosteredReach, unrostered_reach};

pub(crate) struct Admission<'source> {
    pub block_index: usize,
    pub load_index: usize,
    pub load_id: SelectedInstructionId,
    pub provenance: SelectedInstructionProvenance,
    pub value: VirtualRegisterId,
    pub output: VirtualRegisterId,
    pub load_access: usize,
    pub copy: &'source RegisterInstructionConstraint,
    pub kind: SelectedInstructionKind,
}

struct Forwarded {
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    sequence_index: Option<semantic_vocabulary::ValueId>,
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
        function: &SelectedFunction,
        instruction_rows: impl Iterator<Item = &'a SelectedMemoryAccess>,
    ) -> bool {
        extent_reached_by(
            self.byte_offset,
            self.byte_count,
            self.sequence_index.is_some(),
            access,
            function,
            instruction_rows,
        )
    }
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    block_index: usize,
    load_index: usize,
    environment: &'source ValidatedTargetRegisterEnvironment,
    work: &mut ForwardingWork,
) -> Result<Admission<'source>, StoredLoadForwardingError> {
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
    let load = forwarded_load.id;
    let indexed = matches!(forwarded_load.kind, SelectedInstructionKind::Load8Indexed);
    let (encoded_offset, width): (u32, u32) = match forwarded_load.kind {
        SelectedInstructionKind::Load8 { byte_offset } => (byte_offset, 1),
        SelectedInstructionKind::Load16 { byte_offset } => (byte_offset, 2),
        SelectedInstructionKind::Load32 { byte_offset } => (byte_offset, 4),
        SelectedInstructionKind::Load64 { byte_offset } => (byte_offset, 8),
        SelectedInstructionKind::Load8Indexed => (0, 1),
        _ => return Err(StoredLoadForwardingError::UnsupportedInstruction),
    };
    // Keep original row positions so duplicate and out-of-order records retain
    // their meaning, including the exact read to remove on a successful proof.
    work.scan(function.memory_accesses.len())?;
    let mut rows_by_instruction = HashMap::<_, Vec<usize>>::new();
    for (position, access) in function.memory_accesses.iter().enumerate() {
        rows_by_instruction
            .entry(access.instruction)
            .or_default()
            .push(position);
    }
    work.scan(1)?;
    let positions = rows_by_instruction
        .get(&load)
        .ok_or(StoredLoadForwardingError::UnsupportedInstruction)?;
    let &[load_access] = positions.as_slice() else {
        return Err(StoredLoadForwardingError::UnsupportedPair);
    };
    let read = &function.memory_accesses[load_access];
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
        _ => return Err(StoredLoadForwardingError::UnsupportedPair),
    };
    let mut forwarded = Forwarded {
        place: read.place,
        byte_offset: read.byte_offset,
        byte_count: width,
        sequence_index,
    };
    if forwarded.sequence_index.is_some() {
        work.constant_lookup(function)?;
    }
    if let Some(index) = forwarded.sequence_index
        && let Some(landed) = constant_index(function, index)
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
    let mut visited = vec![false; function.blocks.len()];
    let mut resolved = vec![None; function.blocks.len()];
    let mut deferred = Vec::new();
    let mut walked = Vec::new();
    let mut between = Vec::new();
    let mut crossed = Vec::new();
    let mut pending = vec![(block_index, load_index)];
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
                &rows_by_instruction,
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
                )?);
                between.push((cursor, candidate_index + 1, cursor_end));
                break;
            }
            if let Some(row) = accesses.single {
                work.scan(candidate.operands.len())?;
                if matches!(candidate.kind, SelectedInstructionKind::Load8Indexed) {
                    work.constant_lookup(function)?;
                }
                if let Some(reused) =
                    load_reuse_source(candidate, row, &forwarded, function, environment)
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
        work.scan(function.blocks.len())?;
        let mut predecessors = Vec::new();
        for (predecessor_index, predecessor) in function.blocks.iter().enumerate() {
            let successors = terminator_successors(&predecessor.terminator);
            work.scan(successors.len())?;
            let edges: Vec<&SelectedSuccessor> = successors
                .into_iter()
                .filter(|successor| successor.block == current.id)
                .collect();
            if edges.is_empty() {
                continue;
            }
            let terminator = terminator_instruction(&predecessor.terminator);
            if candidate_accesses(
                function,
                &rows_by_instruction,
                &forwarded,
                terminator,
                structural_places,
                work,
            )?
            .interfered
            {
                return Err(StoredLoadForwardingError::AliasingWrite);
            }
            crossed.extend(edges.iter().map(|edge| (predecessor_index, cursor, *edge)));
            predecessors.push(predecessor_index);
            if !visited[predecessor_index] {
                pending.push((predecessor_index, predecessor.instructions.len()));
            }
        }
        if predecessors.is_empty() {
            return Err(StoredLoadForwardingError::UnsupportedPair);
        }
        deferred.push((cursor, predecessors));
    }
    let mut merged = vec![None; function.blocks.len()];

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
    let mut open = vec![false; function.blocks.len()];
    work.scan(deferred.len())?;
    for (block, _) in &deferred {
        open[*block] = resolved[*block].is_none();
    }
    let mut conflicted = vec![false; function.blocks.len()];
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
                    merged_parameter(*block, predecessors, &resolved, function, work)?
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
            for predecessor in predecessors {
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
        let mut deferred_block = vec![false; function.blocks.len()];
        work.scan(deferred.len())?;
        for (block, _) in &deferred {
            deferred_block[*block] = true;
        }
        work.scan(deferred.len())?;
        let mut seen = vec![false; function.blocks.len()];
        let mut stack: Vec<usize> = deferred
            .iter()
            .find(|(block, _)| *block == block_index)
            .map(|(_, predecessors)| {
                predecessors
                    .iter()
                    .copied()
                    .filter(|predecessor| deferred_block[*predecessor])
                    .collect()
            })
            .unwrap_or_default();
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
            work.scan(deferred.len())?;
            if let Some((_, predecessors)) = deferred.iter().find(|(entry, _)| *entry == block) {
                work.scan(predecessors.len())?;
                stack.extend(
                    predecessors
                        .iter()
                        .copied()
                        .filter(|predecessor| deferred_block[*predecessor]),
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
                &rows_by_instruction,
                &forwarded,
                candidate,
                structural_places,
                work,
            )?;
            if accesses.interfered {
                let row = accesses
                    .single
                    .ok_or(StoredLoadForwardingError::AliasingWrite)?;
                if forwarding_source(candidate, row, &forwarded, function, environment, work)?
                    != value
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
    for (walked_block, start, end) in &between {
        for instruction in &function.blocks[*walked_block].instructions[*start..*end] {
            work.scan(1)?;
            work.scan(instruction.operands.len())?;
            registers_untouched(instruction, resolved[*walked_block], output)?;
        }
    }
    for walked_block in &walked {
        if *walked_block != block_index || head_looped {
            let terminator = terminator_instruction(&function.blocks[*walked_block].terminator);
            work.scan(terminator.operands.len())?;
            registers_untouched(terminator, resolved[*walked_block], output)?;
        }
    }
    let copy = crate::selected_rewrites::rewrites::integer_copy_row(
        environment,
        value_register.class,
        output_register.class,
        || StoredLoadForwardingError::ConstraintMismatch,
    )?;
    let kind = match forwarded.byte_count {
        8 => SelectedInstructionKind::CopyI64,
        4 => SelectedInstructionKind::ZeroExtendU32,
        2 => SelectedInstructionKind::ZeroExtendU16,
        _ => SelectedInstructionKind::ZeroExtendU8,
    };
    // A successful edit detaches the selected function and removes its load row.
    work.scan(plan.functions.len())?;
    work.scan(function.blocks.len())?;
    work.scan(function.blocks[block_index].instructions.len())?;
    work.scan(function.memory_accesses.len())?;
    work.scan(function.virtual_registers.len())?;
    Ok(Admission {
        block_index,
        load_index,
        load_id: load,
        provenance: forwarded_load.provenance.clone(),
        value,
        output,
        load_access,
        copy,
        kind,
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
    function: &SelectedFunction,
    instruction_rows: impl Iterator<Item = &'a SelectedMemoryAccess>,
) -> bool {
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
            access.place != forwarded.place
                || forwarded.reached_by(access, function, instruction_rows)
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

fn load_reuse_source(
    instruction: &SelectedInstruction,
    row: &SelectedMemoryAccess,
    forwarded: &Forwarded,
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<VirtualRegisterId> {
    if row.place != forwarded.place {
        return None;
    }
    let matches_read = match (instruction.kind, row.role) {
        (SelectedInstructionKind::Load8 { byte_offset }, SelectedMemoryAccessRole::ReadPlace) => {
            forwarded.sequence_index.is_none()
                && forwarded.byte_count == 1
                && byte_offset == forwarded.byte_offset
                && row.byte_offset == forwarded.byte_offset
                && row.byte_count == 1
        }
        (SelectedInstructionKind::Load16 { byte_offset }, SelectedMemoryAccessRole::ReadPlace) => {
            forwarded.sequence_index.is_none()
                && forwarded.byte_count == 2
                && byte_offset == forwarded.byte_offset
                && row.byte_offset == forwarded.byte_offset
                && row.byte_count == 2
        }
        (SelectedInstructionKind::Load32 { byte_offset }, SelectedMemoryAccessRole::ReadPlace) => {
            forwarded.sequence_index.is_none()
                && forwarded.byte_count == 4
                && byte_offset == forwarded.byte_offset
                && row.byte_offset == forwarded.byte_offset
                && row.byte_count == 4
        }
        (SelectedInstructionKind::Load64 { byte_offset }, SelectedMemoryAccessRole::ReadPlace) => {
            forwarded.sequence_index.is_none()
                && forwarded.byte_count == 8
                && byte_offset == forwarded.byte_offset
                && row.byte_offset == forwarded.byte_offset
                && row.byte_count == 8
        }
        (
            SelectedInstructionKind::Load8Indexed,
            SelectedMemoryAccessRole::ReadByteSequence { index, .. },
        ) => {
            if forwarded.byte_count != 1 || row.byte_count != 1 {
                false
            } else if let Some(target_idx) = forwarded.sequence_index {
                index == target_idx && row.byte_offset == forwarded.byte_offset
            } else if let Some(landed) = constant_index(function, index)
                && let Some(pos) = u64::from(row.byte_offset).checked_add(landed)
                && let Ok(pos) = u32::try_from(pos)
            {
                pos == forwarded.byte_offset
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
    let reg = function.virtual_register(def)?;
    if !matches!(
        reg.origin,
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
) -> Result<VirtualRegisterId, StoredLoadForwardingError> {
    work.scan(instruction.operands.len())?;
    let reject = || StoredLoadForwardingError::AliasingWrite;
    let structural_places = structural_place_declarations(function);
    if row.place != forwarded.place {
        return Err(reject());
    }
    if let SelectedMemoryAccessRole::WriteByteSequence { index, .. } = row.role {
        if forwarded.sequence_index != Some(index) {
            work.constant_lookup(function)?;
            if forwarded.sequence_index.is_some() {
                work.constant_lookup(function)?;
            }
        }
        return sequence_source(instruction, forwarded, row, index, function, environment);
    }
    work.scan(structural_places.len())?;
    if row.byte_offset != forwarded.byte_offset || row.byte_count != forwarded.byte_count {
        return Err(reject());
    }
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
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => {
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
    function: &SelectedFunction,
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
                && constant_index(function, written)
                    .and_then(|landed| u64::from(row.byte_offset).checked_add(landed))
                    == Some(u64::from(forwarded.byte_offset))
        }
        Some(index) if written == index => row.byte_offset == forwarded.byte_offset,
        Some(index) => match (
            constant_index(function, written),
            constant_index(function, index),
        ) {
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
                            _ => None,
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
    single: Option<&'function SelectedMemoryAccess>,
    has_row: bool,
    interfered: bool,
}

fn candidate_accesses<'function>(
    function: &'function SelectedFunction,
    rows_by_instruction: &HashMap<SelectedInstructionId, Vec<usize>>,
    forwarded: &Forwarded,
    candidate: &SelectedInstruction,
    structural_places: &[StructuralPlaceDeclaration],
    work: &mut ForwardingWork,
) -> Result<CandidateAccesses<'function>, StoredLoadForwardingError> {
    work.scan(1)?;
    let mut result = CandidateAccesses::default();
    let Some(positions) = rows_by_instruction.get(&candidate.id) else {
        return Ok(result);
    };
    work.scan(positions.len())?;
    let instruction_rows = || {
        positions
            .iter()
            .map(|&position| &function.memory_accesses[position])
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
                if access.place == forwarded.place =>
            {
                work.constant_lookup(function)?;
            }
            SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                if access.place == forwarded.place =>
            {
                // Count the dimensions below, then inspect the same rows when
                // resolving the projected write's position.
                work.scan(positions.len())?;
                work.scan(positions.len())?;
                for _ in instruction_rows()
                    .filter(|row| row.origin == access.origin && row.place == access.place)
                {
                    work.constant_lookup(function)?;
                }
            }
            _ => {}
        }
        result.interfered |= interferes(
            forwarded,
            access,
            structural_places,
            function,
            instruction_rows(),
        );
    }
    Ok(result)
}

fn reject_barrier(instruction: &SelectedInstruction) -> Result<(), StoredLoadForwardingError> {
    use SelectedInstructionKind::*;
    match instruction.kind {
        CallUnit { .. }
        | CallScalar { .. }
        | CallAggregate { .. }
        | HostedReadByte { .. }
        | HostedWriteByteI32 { .. }
        | HostedExitProcessI32
        | ReturnScalar
        | ReturnAggregate { .. }
        | ReturnUnit
        | Jump
        | ConditionalBranchNonZero
        | ConditionalBranchU64LessThan
        | ConditionalBranchI64LessThan => Err(StoredLoadForwardingError::UnsupportedInstruction),
        _ => Ok(()),
    }
}

fn reject_unaccounted(instruction: &SelectedInstruction) -> Result<(), StoredLoadForwardingError> {
    match unrostered_reach(instruction) {
        UnrosteredReach::Private => Ok(()),
        UnrosteredReach::Store => Err(StoredLoadForwardingError::AliasingWrite),
        UnrosteredReach::Unaccounted => Err(StoredLoadForwardingError::UnsupportedInstruction),
    }
}

pub(crate) fn forwarded(admitted: &Admission<'_>) -> SelectedInstruction {
    crate::selected_rewrites::rewrites::selected_operands::copy_shaped(
        admitted.load_id,
        admitted.kind,
        admitted.copy,
        admitted.value,
        admitted.output,
        admitted.provenance.clone(),
    )
}

#[cfg(test)]
mod backing_tests;
