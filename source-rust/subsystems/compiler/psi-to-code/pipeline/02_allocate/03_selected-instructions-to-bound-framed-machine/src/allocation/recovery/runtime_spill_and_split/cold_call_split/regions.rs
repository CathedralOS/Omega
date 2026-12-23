// Split untouched words across natural loops before per-use spill recovery.
use super::*;

#[derive(Default, Clone, Copy)]
struct Boundary {
    incoming: usize,
    outgoing: usize,
    targets: usize,
    peak: usize,
}

impl Boundary {
    fn absorb(&mut self, child: Self) {
        self.incoming += child.incoming;
        self.outgoing += child.outgoing;
        self.targets ^= child.targets;
        self.peak = self.peak.max(child.peak);
    }
}

struct Region {
    header: usize,
    parent: Option<usize>,
    gates: Option<(usize, usize)>,
    excess: usize,
}

struct Forest {
    owner: Vec<Option<usize>>,
    regions: Vec<Region>, // Children precede parents.
}

// A latch can reach both its own header and an enclosing loop. Carry
// the outer constraint to the inner header, which is still pending in
// reverse topological order. Ambiguous nonlocal exits use normal recovery.
fn include_header(
    block: usize,
    header: usize,
    enclosing: &mut [Option<usize>],
    outer: &mut [Option<usize>],
    dominance: &BlockDominance,
) -> Option<()> {
    if block == header || enclosing[block] == Some(header) {
        return Some(());
    }
    if !dominance.dominates(header, block) {
        return None;
    }
    if let Some(previous) = enclosing[block] {
        let (inner, parent) = if dominance.dominates(previous, header) {
            (header, previous)
        } else {
            (previous, header)
        };
        if outer[inner]
            .replace(parent)
            .is_some_and(|known| known != parent)
        {
            return None;
        }
        enclosing[block] = Some(inner);
    } else {
        enclosing[block] = Some(header);
    }
    Some(())
}

/// Remove dominance backedges. On the remaining DAG a block belongs to the
/// deepest loop reached through its successors. Entering a child from outside
/// contributes its parent. A backedge contributes its own header. Reject
/// irreducible cycles rather than guessing a nesting order.
fn forest(
    body: &SelectedFunction,
    dominance: &BlockDominance,
    peaks: &[usize],
    capacity: usize,
) -> Option<Forest> {
    let count = body.blocks.len();
    let mut predecessors = vec![Vec::new(); count];
    let mut pending = vec![0usize; count];
    let mut headers = vec![false; count];
    let mut enclosing = vec![None; count];
    let mut outer = vec![None; count];
    let mut boundary = vec![Boundary::default(); count];
    let mut incoming = vec![0usize; count];
    for (source, block) in body.blocks.iter().enumerate() {
        boundary[source].peak = peaks[source];
        for edge in terminator_successors(&block.terminator) {
            let target = body.block_index(edge.block)?;
            incoming[target] += 1;
            // Every internal edge cancels when folding the subtree. With
            // one entry and one exit, removing the header leaves the exit ID.
            boundary[source].outgoing += 1;
            boundary[source].targets ^= target;
            boundary[target].incoming += 1;
            boundary[target].targets ^= target;
            if dominance.dominates(target, source) {
                headers[target] = true;
                include_header(source, target, &mut enclosing, &mut outer, dominance)?;
            } else {
                pending[source] += 1;
                predecessors[target].push(source);
            }
        }
    }
    let mut ready: Vec<_> = (0..count).filter(|&index| pending[index] == 0).collect();
    let mut order = Vec::with_capacity(count);
    while let Some(block) = ready.pop() {
        order.push(block);
        if let Some(parent) = outer[block] {
            include_header(block, parent, &mut enclosing, &mut outer, dominance)?;
        }
        for &source in &predecessors[block] {
            if let Some(header) = enclosing[block] {
                include_header(source, header, &mut enclosing, &mut outer, dominance)?;
            }
            pending[source] -= 1;
            if pending[source] == 0 {
                ready.push(source);
            }
        }
    }
    if order.len() != count {
        return None;
    }
    let mut indices = vec![None; count];
    let mut regions = Vec::new();
    for &block in &order {
        if headers[block] {
            indices[block] = Some(regions.len());
            regions.push(Region {
                header: block,
                parent: None,
                gates: None,
                excess: 0,
            });
        }
    }
    let mut owner = vec![None; count];
    for block in order {
        let parent = enclosing[block];
        if let Some(header) = parent {
            if !dominance.dominates(header, block) {
                return None;
            }
            let child = boundary[block];
            boundary[header].absorb(child);
            owner[block] = indices[header];
        }
        if let Some(index) = indices[block] {
            let region = &mut regions[index];
            region.parent = owner[block];
            owner[block] = Some(index);
            let summary = boundary[block];
            region.excess = summary.peak.saturating_sub(capacity);
            if let &[entry] = predecessors[block].as_slice()
                && summary.incoming == summary.outgoing
                && matches!(
                    body.blocks[entry].terminator,
                    selected_instructions::SelectedTerminator::Jump { .. }
                )
            {
                let exit = summary.targets ^ block;
                if incoming.get(exit) == Some(&1)
                    && body.blocks[exit].id != body.entry_block
                    && entry != exit
                {
                    region.gates = Some((entry, exit));
                }
            }
        }
    }
    Some(Forest { owner, regions })
}

#[derive(Default)]
struct Gap {
    loads: Vec<SelectedInstruction>,
    stores: Vec<SelectedInstruction>,
}

/// Fold uses up the tree and carry saves down it. A value already in memory
/// throughout a parent needs no transfers in its children. Reuse block
/// scratch across words so the cost after indexing is loops × words.
pub(crate) fn split(
    source: &impl ValidatedSelectedAnalysis,
    function: usize,
    ranges: &FunctionLiveRanges,
    candidates: impl Iterator<Item = VirtualRegisterId>,
    environment: &ValidatedTargetRegisterEnvironment,
    dominance: &BlockDominance,
) -> Option<(VirtualRegisterId, SelectedProgram)> {
    let body = source.selected_plan().functions.get(function)?;
    let (word, available) = word_capacity(environment)?;
    // Leave a transient home for a phase transition (a two-address copy
    // or the address scratch of a direct frame transfer).
    let capacity = available.checked_sub(1)?;
    let count = body.blocks.len();
    let peaks = peak_pressure(body, ranges, &vec![true; count], word);
    if !peaks.iter().any(|&peak| peak > capacity) {
        return None;
    }
    let Forest { owner, regions } = forest(body, dominance, &peaks, capacity)?;
    if !regions
        .iter()
        .any(|region| region.gates.is_some() && region.excess > 0)
    {
        return None;
    }
    let mut excluded = vec![true; body.virtual_registers.len()];
    for register in candidates {
        excluded[register.0 as usize] = false;
    }
    for transfer in &ranges.edge_transfers {
        excluded[transfer.argument.0 as usize] = true;
        excluded[transfer.parameter.0 as usize] = true;
    }
    for slot in &body.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            *excluded.get_mut(register.0 as usize)? = true;
        }
    }
    let mut settled = vec![false; count];
    for settlement in &body.boundary_settlements {
        settled[body.block_index(settlement.block)?] = true;
    }
    // Short blocks intentionally have conservative spans in SelectedBlocks.
    // Index exact preheader gaps once, before extending any live ranges.
    let mut gaps = vec![Vec::new(); excluded.len()];
    for region in &regions {
        if let Some((entry, _)) = region.gates {
            for (position, instruction) in body.blocks[entry].instructions.iter().enumerate() {
                for operand in &instruction.operands {
                    gaps[operand.virtual_register.0 as usize].push((entry, position + 1));
                }
            }
        }
    }
    let mut last = vec![0; count];
    let mut next_inst = next_instruction_id(body)?;
    let mut next_reg = next_register_id(body)?;
    let mut added = Vec::new();
    let mut slots = Vec::new();
    let mut edits: Vec<Vec<Gap>> = (0..count).map(|_| Vec::new()).collect();

    let mut live_in = vec![false; count];
    let mut live_out = vec![false; count];
    let mut touched = vec![false; regions.len()];
    let mut saved = vec![false; regions.len()];
    let mut local_saves = vec![0; regions.len()];
    let mut inherited = vec![0; regions.len()];
    let mut first = None;
    let mut saves_at_entry = vec![None; count];
    let mut reloads_at_exit = vec![None; count];
    let mut boundaries = Vec::new();
    let mut renamed = vec![None; excluded.len()];
    let mut rebind = vec![false; count];
    let structural: Vec<_> = body
        .blocks
        .iter()
        .map(|block| {
            terminator_successors(&block.terminator)
                .into_iter()
                .any(|edge| !edge.structural_bindings.is_empty() || edge.structural_case.is_some())
        })
        .collect();
    for range in &ranges.virtual_registers {
        let register = range.virtual_register;
        let index = register.0 as usize;
        if range.class != word || excluded[index] {
            continue;
        }
        let value = body.virtual_register(register)?;
        if value.entry_fixed_view.is_some()
            || !matches!(
                value.origin,
                VirtualRegisterOrigin::InstructionResult { .. }
                    | VirtualRegisterOrigin::BlockParameter { .. }
            )
            || !matches!(spill_width_for_register(value), Some(SpillWidth::Word))
        {
            continue;
        }
        for &(entry, gap) in &gaps[index] {
            last[entry] = gap;
        }
        touched.fill(false);
        let fragments = ranges.fragments(range);
        for fragment in fragments {
            let block = body.block_index(fragment.block)?;
            if let Some(region) = owner[block]
                && body.blocks.block_references_register(block, register)
            {
                touched[region] = true;
            }
            let domain = &ranges.block_domains[block];
            live_in[block] |= fragment.start == domain.start;
            live_out[block] |= fragment.end == domain.end;
        }
        for (ordinal, region) in regions.iter().enumerate() {
            if let Some(parent) = region.parent {
                touched[parent] |= touched[ordinal];
            }
        }
        let slot = LocalStorageSlotId::Spill { register };
        boundaries.clear();
        for (ordinal, region) in regions.iter().enumerate().rev() {
            saved[ordinal] = region.parent.is_some_and(|parent| saved[parent]);
            inherited[ordinal] = region
                .parent
                .map_or(0, |parent| inherited[parent] + local_saves[parent]);
            let Some((entry, exit)) = region.gates else {
                continue;
            };
            if saved[ordinal]
                || touched[ordinal]
                || local_saves[ordinal] + inherited[ordinal] >= region.excess
                || settled[entry]
                || settled[exit]
                || !live_out[entry]
                || !live_in[exit]
                || !live_in[region.header]
                || !live_out[region.header]
            {
                continue;
            }
            saved[ordinal] = true;
            local_saves[ordinal] += 1;
            boundaries.push((entry, exit));
            if last[entry] == 0 {
                saves_at_entry[entry] = Some(register);
            }
            reloads_at_exit[exit] = Some(register);
        }
        if !boundaries.is_empty() {
            let constraints =
                verify_spill_constraints(environment, value, SpillWidth::Word, false).ok()?;
            if !matches!(
                constraints.transfer_kind,
                SpillTransferKind::GprWordDirectFrame
            ) {
                return None;
            }
            first.get_or_insert(register);
            let descriptor = constraints.transfer_kind.descriptor();
            slots.push(SelectedLocalStorageSlot {
                id: slot,
                byte_size: descriptor.byte_size,
                alignment: descriptor.alignment,
                reason: selected_instructions::StackSlotReason::RegisterSpill(register),
            });
            for &(entry, exit) in &boundaries {
                for block in [entry, exit] {
                    if edits[block].is_empty() {
                        edits[block]
                            .resize_with(body.blocks[block].instructions.len() + 1, Gap::default);
                    }
                }
                // Save before the preheader creates the next phase's temporaries.
                let save_at = last[entry];
                // At a shared exit/preheader, leave a word in its slot if the
                // next loop also parks it without an intervening use.
                if save_at != 0 || reloads_at_exit[entry] != Some(register) {
                    emit_cold_store(
                        &constraints,
                        slot,
                        register,
                        &mut next_inst,
                        &mut next_reg,
                        &mut added,
                        &mut edits[entry].get_mut(save_at)?.stores,
                    )?;
                }
                if saves_at_entry[exit] != Some(register) {
                    // A bank produced in the preheader can interfere with
                    // every hot home there. Give its post-loop segment an
                    // independent home when the exit dominates all later
                    // references. Never rename through a join or backedge.
                    let mut destination = register;
                    if boundaries.len() == 1
                        && !live_in[entry]
                        && save_at > 0
                        && let VirtualRegisterOrigin::InstructionResult { source_value, .. } =
                            value.origin
                        && fragments.iter().all(|fragment| {
                            let block = fragment.block.0 as usize;
                            block == entry
                                || !body.blocks.block_references_register(block, register)
                                || (dominance.dominates(exit, block)
                                    && !structural[block]
                                    && !settled[block])
                        })
                    {
                        destination = VirtualRegisterId(next_reg);
                        next_reg = next_reg.checked_add(1)?;
                        added.push(VirtualRegister {
                            id: destination,
                            origin: VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(next_inst),
                                source_value,
                            },
                            ..value.clone()
                        });
                        renamed[index] = Some((entry, destination));
                        for fragment in fragments {
                            let block = fragment.block.0 as usize;
                            if block != entry
                                && body.blocks.block_references_register(block, register)
                            {
                                rebind[block] = true;
                            }
                        }
                    }
                    emit_cold_reload(
                        &constraints,
                        slot,
                        destination,
                        &mut next_inst,
                        &mut next_reg,
                        &mut added,
                        &mut edits[exit][0].loads,
                    )?;
                }
            }
        }
        for &(entry, _) in &gaps[index] {
            last[entry] = 0;
        }
        for fragment in fragments {
            let block = body.block_index(fragment.block)?;
            live_in[block] = false;
            live_out[block] = false;
        }
    }
    let first = first?;
    apply(source, function, edits, slots, added, renamed, rebind).map(|program| (first, program))
}

fn apply(
    source: &impl ValidatedSelectedAnalysis,
    function: usize,
    edits: Vec<Vec<Gap>>,
    slots: Vec<SelectedLocalStorageSlot>,
    added: Vec<VirtualRegister>,
    renamed: Vec<Option<(usize, VirtualRegisterId)>>,
    rebind: Vec<bool>,
) -> Option<SelectedProgram> {
    let body = source.selected_plan().functions.get(function)?;
    let count = body.blocks.len();
    let mut positions = Vec::new();
    positions.resize_with(count, BlockUsePositions::default);
    let mut clobbers = Vec::new();
    for (block, gaps) in edits.iter().enumerate() {
        for (position, gap) in gaps.iter().enumerate() {
            if !gap.loads.is_empty() || !gap.stores.is_empty() {
                positions[block].unpinned.push(position);
                for instruction in gap.loads.iter().chain(&gap.stores) {
                    for &unit in instruction
                        .clobbers
                        .iter()
                        .chain(&instruction.implicit_defs)
                    {
                        if !clobbers.contains(&unit) {
                            clobbers.push(unit);
                        }
                    }
                }
            }
        }
    }
    unit_effects::preserve_live_units(function, body, &[], &positions, &clobbers, &[]).ok()?;
    let mut plan = source.selected_plan().clone();
    plan.functions
        .function_parts_mut(function, |storage, registers, _, blocks| {
            storage.extend(slots);
            registers.extend(added);
            for (index, gaps) in edits.into_iter().enumerate() {
                if rebind[index] {
                    let block = &mut blocks[index];
                    for instruction in block.instructions.iter_mut().chain([
                        selected_instructions::terminator_instruction_mut(&mut block.terminator),
                    ]) {
                        for operand in &mut instruction.operands {
                            if let Some((entry, fresh)) =
                                renamed[operand.virtual_register.0 as usize]
                                && entry != index
                            {
                                operand.virtual_register = fresh;
                            }
                        }
                    }
                }
                if gaps.is_empty() {
                    continue;
                }
                let block = &blocks[index];
                let mut instructions = Vec::new();
                for (position, gap) in gaps.into_iter().enumerate() {
                    // Retire outgoing words before bringing the next bank in.
                    instructions.extend(gap.stores);
                    instructions.extend(gap.loads);
                    if let Some(instruction) = block.instructions.get(position) {
                        instructions.push(instruction.clone());
                    }
                }
                blocks.replace_block_contents(index, instructions, block.terminator.clone());
            }
        });
    Some(SelectedProgram {
        plan: Arc::new(plan),
        optimization_unit: source.optimization_unit_identity(),
        work_schedule: source.work_schedule_identity(),
    })
}
