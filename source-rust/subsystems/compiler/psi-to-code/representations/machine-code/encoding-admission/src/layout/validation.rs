// Support module validating function-relative layouts by re-deriving canonical block order, recomputing byte spans and AArch64 branch widening, and decoding every row against the physical model.

use machine_code::layout_requirements::*;

use machine_code::{
    DeferredControlEncodingReason, ResolvedMachineLayout, SelectedFormEncodedRowStore,
    SelectedFormEncoding, SelectedFormEncodingRow, SelectedFormEncodingState,
    SelectedFormMachineDisposition,
};
use register_model::ValidatedPhysicalRegisterModel;
use selected_instructions::SelectedBlockId;
use target::Architecture;

use super::geometry::{
    BaselineBranchTargets, BlockTable, ConditionalBranchDescriptor, InstructionTable,
    WidenedBranches, branch_size, conditional_branch_descriptor, conditional_branch_family,
    derive_plan, function_pre_rows, instructions, resolve_baseline_branches, select,
};
use super::{
    OptimizedResolvedSelectedFormLayoutError as Error, ResolvedBranchEvidence,
    ResolvedConditionalBranchPredicate, ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout,
    SelectedFunctionLayoutPolicy, declared_size_matches,
};

type PreLayoutRows<'a> = std::slice::Iter<'a, SelectedFormEncodingRow>;

pub(crate) fn validate(
    selected: &EncodedLayoutRequirements,
    physical: &ValidatedPhysicalRegisterModel,
    pre_layout: &SelectedFormEncoding,
    artifact: &ResolvedMachineLayout,
    allow_x86_short: bool,
) -> Result<(), Error> {
    let selected_plan = selected;
    let machine = selected;
    let machine_plan = machine;
    if *pre_layout.machine() != machine.machine
        || selected_plan.target != machine_plan.target
        || selected_plan.target.architecture != physical.model().architecture
        || selected_plan.functions.len() != machine_plan.alternatives.len()
    {
        return Err(Error::RootMismatch);
    }
    let expected_policy = select(&selected_plan.functions)?;
    validate_roots(selected, machine, pre_layout, expected_policy, artifact)?;
    validate_ordinary(
        selected,
        machine,
        physical,
        pre_layout,
        expected_policy,
        artifact,
        allow_x86_short,
    )
}

fn validate_roots(
    selected: &EncodedLayoutRequirements,
    machine: &EncodedLayoutRequirements,
    pre_layout: &SelectedFormEncoding,
    policy: SelectedFunctionLayoutPolicy,
    artifact: &ResolvedMachineLayout,
) -> Result<(), Error> {
    if *artifact.machine() != machine.machine
        || !artifact.pre_layout().names(pre_layout)
        || artifact.target() != selected.target
        || artifact.policy() != policy
    {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

fn validate_ordinary(
    selected: &EncodedLayoutRequirements,
    machine: &EncodedLayoutRequirements,
    physical: &ValidatedPhysicalRegisterModel,
    pre_layout: &SelectedFormEncoding,
    policy: SelectedFunctionLayoutPolicy,
    artifact: &ResolvedMachineLayout,
    allow_x86_short: bool,
) -> Result<(), Error> {
    let selected_plan = selected;
    let machine_plan = machine;
    if artifact.functions().len() != selected_plan.functions.len() {
        return Err(Error::ArtifactMismatch);
    }
    let mut pre_rows = pre_layout.rows().iter();
    for ((selected_function, machine_function), candidate) in selected_plan
        .functions
        .iter()
        .zip(&machine_plan.alternatives)
        .zip(artifact.functions())
    {
        validate_function(
            selected_plan.target.architecture,
            selected_function,
            machine_function,
            physical,
            policy,
            &mut pre_rows,
            candidate,
            pre_layout.encoded(),
            allow_x86_short,
        )?;
    }
    if pre_rows.next().is_some() {
        return Err(Error::RootMismatch);
    }
    Ok(())
}

pub fn validate_function(
    architecture: Architecture,
    selected: &EncodedLayoutFunction,
    machine: &EncodedFunctionAlternatives,
    physical: &ValidatedPhysicalRegisterModel,
    policy: SelectedFunctionLayoutPolicy,
    pre_rows: &mut PreLayoutRows<'_>,
    candidate: &ResolvedSelectedFunctionLayout,
    encoded: &SelectedFormEncodedRowStore,
    allow_x86_short: bool,
) -> Result<(), Error> {
    if selected.machine != machine.machine
        || selected.machine != candidate.machine
        || selected.blocks.len() != machine.blocks.len()
    {
        return Err(Error::ArtifactMismatch);
    }
    let pre_rows = function_pre_rows(selected, pre_rows)?;
    let machine_blocks =
        BlockTable::from_unique_entries(machine.blocks.iter().map(|block| (block.block, block)))
            .map_err(|_| Error::RootMismatch)?;
    let ordered = derive_order(selected, policy)?;
    if candidate.blocks.len() != ordered.len() {
        return Err(Error::ArtifactMismatch);
    }
    let layout = if allow_x86_short && architecture == Architecture::X86_64 {
        let branches = resolve_baseline_branches(architecture, &ordered, &pre_rows)?;
        current_x86_spans(&ordered, candidate, branches)?
    } else {
        derive_plan(architecture, &ordered, &pre_rows)?
    };
    if candidate.byte_count != layout.function_size {
        return Err(Error::ArtifactMismatch);
    }
    for (block, candidate_block) in ordered.iter().copied().zip(&candidate.blocks) {
        let machine_block = machine_blocks.get(block.id).ok_or(Error::RootMismatch)?;
        let instruction_count = block.instructions.len() + 1;
        if machine_block.instructions.len() != instruction_count
            || candidate_block.instructions.len() != instruction_count
            || candidate_block.block != block.id
            || layout.block_offsets.get(block.id) != Some(&candidate_block.offset)
            || layout.block_sizes.get(block.id) != Some(&candidate_block.byte_count)
        {
            return Err(Error::ArtifactMismatch);
        }
        let mut instruction_offset = candidate_block.offset;
        for ((instruction, machine_instruction), candidate_row) in instructions(block)
            .zip(&machine_block.instructions)
            .zip(&candidate_block.instructions)
        {
            if machine_instruction.instruction != instruction.id {
                return Err(Error::RootMismatch);
            }
            let pre = pre_rows
                .get(instruction.id)
                .ok_or(Error::MissingInstruction(instruction.id))?;
            validate_row(
                architecture,
                block,
                instruction,
                machine_instruction,
                pre,
                physical,
                instruction_offset,
                &layout.block_offsets,
                &layout.branches,
                candidate_row,
                layout.widened_branches.contains(instruction.id),
                encoded,
                allow_x86_short,
            )?;
            instruction_offset = instruction_offset
                .checked_add(
                    u64::try_from(candidate_row.bytes.len())
                        .map_err(|_| Error::ArtifactMismatch)?,
                )
                .ok_or(Error::ArtifactMismatch)?;
        }
        if instruction_offset
            != candidate_block
                .offset
                .checked_add(candidate_block.byte_count)
                .ok_or(Error::ArtifactMismatch)?
        {
            return Err(Error::ArtifactMismatch);
        }
    }
    Ok(())
}

// A relaxed x86 layout admits two exact conditional widths. Accumulate its
// actual row widths, then independently decode every row and verify each edge
// against these offsets. This checks the current result without retaining or
// reconstructing the earlier near-branch layout.
fn current_x86_spans(
    ordered: &[&EncodedLayoutBlock],
    candidate: &ResolvedSelectedFunctionLayout,
    branches: BaselineBranchTargets,
) -> Result<super::geometry::LayoutPlan, Error> {
    let mut block_offsets = Vec::with_capacity(ordered.len());
    let mut block_sizes = Vec::with_capacity(ordered.len());
    let mut function_size = 0_u64;
    for (block, claimed) in ordered.iter().zip(&candidate.blocks) {
        if claimed.block != block.id || claimed.instructions.len() != block.instructions.len() + 1 {
            return Err(Error::ArtifactMismatch);
        }
        let start = function_size;
        block_offsets.push((block.id, start));
        for (instruction, row) in instructions(block).zip(&claimed.instructions) {
            if row.instruction != instruction.id {
                return Err(Error::ArtifactMismatch);
            }
            function_size = function_size
                .checked_add(u64::try_from(row.bytes.len()).map_err(|_| Error::OffsetOverflow)?)
                .ok_or(Error::OffsetOverflow)?;
        }
        block_sizes.push((block.id, function_size - start));
    }
    Ok(super::geometry::LayoutPlan {
        block_offsets: BlockTable::from_entries(block_offsets),
        block_sizes: BlockTable::from_entries(block_sizes),
        instruction_offsets: InstructionTable::new(),
        function_size,
        widened_branches: WidenedBranches::new(),
        branches,
    })
}

pub fn derive_order(
    function: &EncodedLayoutFunction,
    policy: SelectedFunctionLayoutPolicy,
) -> Result<Vec<&EncodedLayoutBlock>, Error> {
    let invalid = || Error::UnsupportedFunctionShape(function.machine);
    if let [only] = function.blocks.as_slice() {
        if only.id != function.entry_block
            || (policy == SelectedFunctionLayoutPolicy::SingleEntryBlockV1
                && !matches!(only.terminator, EncodedLayoutTerminator::Return { .. }))
            || fallthrough(only).is_some()
        {
            return Err(invalid());
        }
        return Ok(vec![only]);
    }
    let positions = BlockTable::from_unique_entries(
        function
            .blocks
            .iter()
            .enumerate()
            .map(|(position, block)| (block.id, position)),
    )
    .map_err(|_| invalid())?;
    const NONE_BLOCK: u32 = u32::MAX;
    let count = function.blocks.len();
    if count >= NONE_BLOCK as usize {
        return Err(invalid());
    }
    let entry_pos = *positions.get(function.entry_block).ok_or_else(invalid)?;
    let entry = &function.blocks[entry_pos];
    if policy == SelectedFunctionLayoutPolicy::SingleEntryBlockV1
        && (count != 1 || !matches!(entry.terminator, EncodedLayoutTerminator::Return { .. }))
    {
        return Err(invalid());
    }
    let position_of = |identity| positions.get(identity).copied();
    let mut following = vec![NONE_BLOCK; count];
    let mut preceding = vec![NONE_BLOCK; count];
    for (source, block) in function.blocks.iter().enumerate() {
        if let Some(destination_id) = fallthrough(block) {
            let destination = position_of(destination_id).ok_or_else(invalid)?;
            if destination == source
                || destination == entry_pos
                || preceding[destination] != NONE_BLOCK
            {
                return Err(invalid());
            }
            preceding[destination] = source as u32;
            following[source] = destination as u32;
        }
    }
    if preceding[entry_pos] != NONE_BLOCK {
        return Err(invalid());
    }
    let mut in_degree = vec![0u32; count];
    let mut jump_target: Vec<u32> = Vec::new();
    let mut has_jump = false;
    for (source, block) in function.blocks.iter().enumerate() {
        let mut count_edge = |successor: &EncodedLayoutSuccessor| {
            if let Some(destination) = position_of(successor.block) {
                in_degree[destination] = in_degree[destination].saturating_add(1);
                Some(destination)
            } else {
                None
            }
        };
        match &block.terminator {
            EncodedLayoutTerminator::Return { .. } | EncodedLayoutTerminator::Stop { .. } => {}
            EncodedLayoutTerminator::Jump { successor, .. } => {
                if let Some(destination) = count_edge(successor) {
                    if jump_target.is_empty() {
                        jump_target.resize(count, NONE_BLOCK);
                    }
                    jump_target[source] = destination as u32;
                    has_jump = true;
                }
            }
            EncodedLayoutTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } => {
                count_edge(when_nonzero);
                count_edge(when_zero);
            }
            EncodedLayoutTerminator::ConditionalBranchZero {
                when_zero,
                when_nonzero,
                ..
            } => {
                count_edge(when_zero);
                count_edge(when_nonzero);
            }
            EncodedLayoutTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            }
            | EncodedLayoutTerminator::ConditionalBranchI64LessThan {
                when_less,
                when_not_less,
                ..
            }
            | EncodedLayoutTerminator::ConditionalBranchU64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            }
            | EncodedLayoutTerminator::ConditionalBranchI64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            } => {
                count_edge(when_less);
                count_edge(when_not_less);
            }
            EncodedLayoutTerminator::ConditionalBranchU64LessOrEqual {
                when_less_or_equal,
                when_greater,
                ..
            }
            | EncodedLayoutTerminator::ConditionalBranchU64GreaterThan {
                when_greater,
                when_less_or_equal,
                ..
            } => {
                count_edge(when_less_or_equal);
                count_edge(when_greater);
            }
        }
    }
    let mut visited = vec![false; count];
    if has_jump {
        let mut chain_head: Vec<u32> = (0..count as u32).collect();
        let mut chain_tail: Vec<u32> = (0..count as u32).collect();
        for root in 0..count {
            if preceding[root] == NONE_BLOCK {
                let mut current = root;
                visited[current] = true;
                while following[current] != NONE_BLOCK {
                    let next = following[current] as usize;
                    if std::mem::replace(&mut visited[next], true) {
                        return Err(invalid());
                    }
                    current = next;
                }
                chain_head[current] = root as u32;
                chain_tail[root] = current as u32;
            }
        }
        let link_jump = |source: usize,
                         destination: usize,
                         following: &mut [u32],
                         preceding: &mut [u32],
                         chain_head: &mut [u32],
                         chain_tail: &mut [u32]| {
            if following[source] != NONE_BLOCK
                || destination == entry_pos
                || destination == source
                || preceding[destination] != NONE_BLOCK
                || chain_head[source] == destination as u32
            {
                return;
            }
            let head = chain_head[source];
            let tail = chain_tail[destination];
            following[source] = destination as u32;
            preceding[destination] = source as u32;
            chain_tail[head as usize] = tail;
            chain_head[tail as usize] = head;
        };
        for (source, &target) in jump_target.iter().enumerate() {
            if target != NONE_BLOCK && in_degree[target as usize] == 1 {
                link_jump(
                    source,
                    target as usize,
                    &mut following,
                    &mut preceding,
                    &mut chain_head,
                    &mut chain_tail,
                );
            }
        }
        for (source, &target) in jump_target.iter().enumerate() {
            if target != NONE_BLOCK && preceding[source] == NONE_BLOCK {
                link_jump(
                    source,
                    target as usize,
                    &mut following,
                    &mut preceding,
                    &mut chain_head,
                    &mut chain_tail,
                );
            }
        }
        for (source, &target) in jump_target.iter().enumerate() {
            if target != NONE_BLOCK {
                link_jump(
                    source,
                    target as usize,
                    &mut following,
                    &mut preceding,
                    &mut chain_head,
                    &mut chain_tail,
                );
            }
        }
        visited.fill(false);
    }
    let roots = std::iter::once(entry_pos)
        .chain((0..count).filter(|&index| index != entry_pos && preceding[index] == NONE_BLOCK));
    let mut order = Vec::with_capacity(count);
    for root in roots {
        let mut current = root as u32;
        while current != NONE_BLOCK {
            let position = current as usize;
            if std::mem::replace(&mut visited[position], true) {
                return Err(invalid());
            }
            order.push(&function.blocks[position]);
            current = following[position];
        }
    }
    if order.len() != count {
        return Err(invalid());
    }
    Ok(order)
}

fn fallthrough(block: &EncodedLayoutBlock) -> Option<SelectedBlockId> {
    conditional_branch_descriptor(block).map(|descriptor| descriptor.when_fallthrough.block)
}

pub fn validate_row(
    architecture: Architecture,
    block: &EncodedLayoutBlock,
    instruction: &EncodedLayoutRow,
    machine: &EncodedAlternativeRequirement,
    pre: &SelectedFormEncodingRow,
    physical: &ValidatedPhysicalRegisterModel,
    expected_offset: u64,
    block_offsets: &BlockTable<u64>,
    branches: &BaselineBranchTargets,
    candidate: &ResolvedSelectedFormRow,
    widened: bool,
    encoded: &SelectedFormEncodedRowStore,
    allow_x86_short: bool,
) -> Result<(), Error> {
    let short_branch = allow_x86_short
        && architecture == Architecture::X86_64
        && candidate.bytes.len() == 2
        && conditional_branch_descriptor(block)
            .is_some_and(|branch| branch.terminator.id == instruction.id);
    let mut expected_alternative = machine.alternative.key;
    if short_branch
        && (machine.alternative.key.variant != 0
            || !declared_size_matches(machine.alternative.size, 6))
    {
        return Err(Error::ArtifactMismatch);
    }
    if short_branch
        && !matches!(
            instruction.kind,
            EncodedLayoutOperation::ConditionalBranchNonZero
                | EncodedLayoutOperation::ConditionalBranchZero
        )
    {
        expected_alternative.variant = 1;
    }
    if candidate.instruction != instruction.id
        || pre.alternative != machine.alternative.key
        || candidate.alternative != expected_alternative
        || candidate.offset != expected_offset
    {
        return Err(Error::ArtifactMismatch);
    }
    let bytes = encoded.bytes(pre.code);
    match (&pre.machine_disposition, &pre.state) {
        (SelectedFormMachineDisposition::RetainedV1, SelectedFormEncodingState::Encoded) => {
            if candidate.bytes != bytes
                || candidate.branch.is_some()
                || candidate.internal_machine_fixup.is_some()
                || candidate.normalized_foreign_call_fixup.is_some()
                || candidate.image_address_fixup.is_some()
            {
                return Err(Error::ArtifactMismatch);
            }
            Ok(())
        }
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::UnresolvedInternalMachineCall { fixup },
        ) => {
            if !matches!(
                instruction.kind,
                EncodedLayoutOperation::Call { callee: Some(callee) } if callee == fixup.callee
            ) || candidate.bytes != bytes
                || candidate.branch.is_some()
                || candidate.internal_machine_fixup() != Some(**fixup)
                || candidate.normalized_foreign_call_fixup.is_some()
                || candidate.image_address_fixup.is_some()
            {
                return Err(Error::ArtifactMismatch);
            }
            Ok(())
        }
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::UnresolvedNormalizedForeignCall { fixup },
        ) => {
            if !matches!(
                instruction.kind,
                EncodedLayoutOperation::NormalizedForeignCall { boundary, ordinal }
                    if boundary == fixup.boundary && ordinal == fixup.ordinal
            ) || candidate.bytes != bytes
                || candidate.branch.is_some()
                || candidate.internal_machine_fixup.is_some()
                || candidate.normalized_foreign_call_fixup() != Some(fixup.as_ref())
                || candidate.image_address_fixup.is_some()
            {
                return Err(Error::ArtifactMismatch);
            }
            Ok(())
        }
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::UnresolvedImageAddress { fixup },
        ) => {
            if !matches!(
                instruction.kind,
                EncodedLayoutOperation::ImageAddress { reference } if fixup.reference == reference
            ) || candidate.bytes != bytes
                || candidate.branch.is_some()
                || candidate.internal_machine_fixup.is_some()
                || candidate.normalized_foreign_call_fixup.is_some()
                || candidate.image_address_fixup() != Some(**fixup)
            {
                return Err(Error::ArtifactMismatch);
            }
            Ok(())
        }
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::DeferredControl {
                reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives,
            },
        ) => validate_branch(
            architecture,
            block,
            instruction,
            expected_offset,
            block_offsets,
            branches,
            machine,
            alternatives,
            physical,
            candidate,
            widened,
            short_branch,
        ),
        _ => Err(Error::ArtifactMismatch),
    }
}

fn validate_branch(
    architecture: Architecture,
    block: &EncodedLayoutBlock,
    instruction: &EncodedLayoutRow,
    instruction_offset: u64,
    block_offsets: &BlockTable<u64>,
    branches: &BaselineBranchTargets,
    machine: &EncodedAlternativeRequirement,
    alternatives: &machine_code::EncodedControlAlternatives,
    physical: &ValidatedPhysicalRegisterModel,
    candidate: &ResolvedSelectedFormRow,
    widened: bool,
    short_branch: bool,
) -> Result<(), Error> {
    if candidate.internal_machine_fixup.is_some()
        || candidate.normalized_foreign_call_fixup.is_some()
        || candidate.image_address_fixup.is_some()
    {
        return Err(Error::ArtifactMismatch);
    }
    if let EncodedLayoutTerminator::Jump {
        instruction: jump,
        successor,
    } = &block.terminator
    {
        if jump.id != instruction.id {
            return Err(Error::ArtifactMismatch);
        }
        let Some(ResolvedBranchEvidence::Jump(actual)) = candidate.branch.as_deref() else {
            return Err(Error::ArtifactMismatch);
        };
        let target_block = branches
            .elided_jump_target(instruction.id)
            .unwrap_or_else(|| branches.resolve(successor.block));
        let target = *block_offsets
            .get(target_block)
            .ok_or(Error::ArtifactMismatch)?;
        if branches.is_elided(instruction.id) {
            if !candidate.bytes.is_empty()
                || machine.alternative.key.family
                    != selected_instructions::MachineAlternativeFamily::Jump
                || actual.source_block != block.id
                || actual.target_edge != successor.psi_edge
                || actual.target_block != target_block
                || actual.target_offset != target
                || target != instruction_offset
                || actual.byte_displacement != 0
                || actual.decoded_effects.as_ref() != &machine.alternative.encoded
            {
                return Err(Error::ArtifactMismatch);
            }
            return Ok(());
        }
        if actual.source_block != block.id
            || actual.target_edge != successor.psi_edge
            || actual.target_block != target_block
            || actual.target_offset != target
            || actual.decoded_effects.as_ref() != &machine.alternative.encoded
            || !declared_size_matches(machine.alternative.size, candidate.bytes.len() as u64)
        {
            return Err(Error::ArtifactMismatch);
        }
        let effects_match = match architecture {
            Architecture::X86_64 => {
                let end = instruction_offset
                    .checked_add(5)
                    .ok_or(Error::ArtifactMismatch)?;
                let displacement = checked_delta(target, end)?;
                if displacement != actual.byte_displacement {
                    return Err(Error::ArtifactMismatch);
                }
                let decoded = isa_x86_64::validate_x86_64_selected_jump_form(
                    physical,
                    machine.alternative.key,
                    displacement,
                    &candidate.bytes,
                )
                .map_err(|_| Error::ArtifactMismatch)?;
                decoded.footprint().encoded == *actual.decoded_effects
            }
            Architecture::Aarch64 => {
                let displacement = checked_delta(target, instruction_offset)?;
                if displacement != actual.byte_displacement {
                    return Err(Error::ArtifactMismatch);
                }
                let decoded = isa_aarch64::validate_aarch64_selected_jump_form(
                    physical,
                    machine.alternative.key,
                    displacement,
                    &candidate.bytes,
                )
                .map_err(|_| Error::ArtifactMismatch)?;
                decoded.footprint().encoded == *actual.decoded_effects
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                return Err(Error::ArtifactMismatch);
            }
        };
        if !effects_match {
            return Err(Error::ArtifactMismatch);
        }
        return Ok(());
    }
    let Some(descriptor) = conditional_branch_descriptor(block) else {
        return Err(Error::ArtifactMismatch);
    };
    let ConditionalBranchDescriptor {
        predicate,
        terminator,
        when_taken,
        when_fallthrough,
    } = descriptor;
    if terminator.id != instruction.id {
        return Err(Error::ArtifactMismatch);
    }
    if machine.alternative.key.family != conditional_branch_family(predicate) {
        return Err(Error::ArtifactMismatch);
    }
    let taken_block = branches.resolve(when_taken.block);
    let taken_offset = *block_offsets
        .get(taken_block)
        .ok_or(Error::ArtifactMismatch)?;
    let fallthrough_offset = *block_offsets
        .get(when_fallthrough.block)
        .ok_or(Error::ArtifactMismatch)?;
    let branch_size = if short_branch {
        2
    } else if widened {
        8
    } else {
        branch_size(architecture).ok_or(Error::ArtifactMismatch)?
    };
    let branch_end = instruction_offset
        .checked_add(branch_size)
        .ok_or(Error::ArtifactMismatch)?;
    if fallthrough_offset != branch_end {
        return Err(Error::ArtifactMismatch);
    }
    let displacement = match architecture {
        Architecture::X86_64 => checked_delta(taken_offset, branch_end)?,
        Architecture::Aarch64 => checked_delta(taken_offset, instruction_offset)?,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(Error::ArtifactMismatch);
        }
    };
    let Some(ResolvedBranchEvidence::Conditional(actual)) = candidate.branch.as_deref() else {
        return Err(Error::ArtifactMismatch);
    };
    if actual.predicate != predicate
        || actual.source_block != block.id
        || actual.when_taken_edge != when_taken.psi_edge
        || actual.when_taken_block != taken_block
        || actual.when_taken_offset != taken_offset
        || actual.when_fallthrough_edge != when_fallthrough.psi_edge
        || actual.when_fallthrough_block != when_fallthrough.block
        || actual.when_fallthrough_offset != fallthrough_offset
        || actual.byte_displacement != displacement
        || actual.decoded_effects.as_ref() != &machine.alternative.encoded
        || u64::try_from(candidate.bytes.len()).ok() != Some(branch_size)
        || (!short_branch && !declared_size_matches(machine.alternative.size, branch_size))
    {
        return Err(Error::ArtifactMismatch);
    }
    let footprint_matches = match architecture {
        Architecture::X86_64 => {
            let decoded = match predicate {
                ResolvedConditionalBranchPredicate::NonZeroV1 => {
                    let validate = if short_branch {
                        isa_x86_64::validate_x86_64_selected_short_nonzero_branch_form
                    } else {
                        isa_x86_64::validate_x86_64_selected_nonzero_branch_form
                    };
                    validate(
                        physical,
                        candidate.alternative,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::ZeroV1 => {
                    let validate = if short_branch {
                        isa_x86_64::validate_x86_64_selected_short_zero_branch_form
                    } else {
                        isa_x86_64::validate_x86_64_selected_zero_branch_form
                    };
                    validate(
                        physical,
                        candidate.alternative,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::U64LessThanV1 => {
                    isa_x86_64::validate_x86_64_selected_u64_less_than_branch_form(
                        physical,
                        candidate.alternative,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::I64LessThanV1 => {
                    isa_x86_64::validate_x86_64_selected_i64_less_than_branch_form(
                        physical,
                        candidate.alternative,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => {
                    isa_x86_64::validate_x86_64_selected_u64_greater_or_equal_branch_form(
                        physical,
                        candidate.alternative,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => {
                    isa_x86_64::validate_x86_64_selected_i64_greater_or_equal_branch_form(
                        physical,
                        candidate.alternative,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => {
                    isa_x86_64::validate_x86_64_selected_u64_less_or_equal_branch_form(
                        physical,
                        candidate.alternative,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::U64GreaterThanV1 => {
                    isa_x86_64::validate_x86_64_selected_u64_greater_than_branch_form(
                        physical,
                        candidate.alternative,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
                | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
                    return Err(Error::ArtifactMismatch);
                }
            }
            .map_err(|_| Error::ArtifactMismatch)?;
            let fp = decoded.footprint();
            fp.register_reads.as_slice() == actual.decoded_register_reads.as_ref()
                && fp.encoded == *actual.decoded_effects
        }
        Architecture::Aarch64 => {
            let form = if widened {
                isa_aarch64::Aarch64ConditionalBranchForm::WidenedPairV1
            } else {
                isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1
            };
            let decoded = match predicate {
                ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
                | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
                    let [source] = alternatives.baseline.footprint.register_reads.as_slice() else {
                        return Err(Error::ArtifactMismatch);
                    };
                    isa_aarch64::validate_aarch64_selected_branch_if_zero_form(
                        physical,
                        machine.alternative.key,
                        conditional_branch_family(predicate),
                        form,
                        *source,
                        displacement,
                        &candidate.bytes,
                    )
                }
                ResolvedConditionalBranchPredicate::NonZeroV1
                | ResolvedConditionalBranchPredicate::ZeroV1
                | ResolvedConditionalBranchPredicate::U64LessThanV1
                | ResolvedConditionalBranchPredicate::I64LessThanV1
                | ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1
                | ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1
                | ResolvedConditionalBranchPredicate::U64LessOrEqualV1
                | ResolvedConditionalBranchPredicate::U64GreaterThanV1 => {
                    isa_aarch64::validate_aarch64_selected_conditional_branch_form(
                        physical,
                        machine.alternative.key,
                        conditional_branch_family(predicate),
                        form,
                        displacement,
                        &candidate.bytes,
                    )
                }
            }
            .map_err(|_| Error::ArtifactMismatch)?;
            let fp = decoded.footprint();
            fp.register_reads.as_slice() == actual.decoded_register_reads.as_ref()
                && fp.encoded == *actual.decoded_effects
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(Error::ArtifactMismatch);
        }
    };
    if !footprint_matches {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

fn checked_delta(target: u64, base: u64) -> Result<i64, Error> {
    i64::try_from(i128::from(target) - i128::from(base)).map_err(|_| Error::ArtifactMismatch)
}
