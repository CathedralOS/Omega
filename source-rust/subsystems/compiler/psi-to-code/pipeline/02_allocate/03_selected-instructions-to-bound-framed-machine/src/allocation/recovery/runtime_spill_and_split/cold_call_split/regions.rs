// Split untouched scalar words and packed vectors across natural loops
// (including dedicated multi-exit loops) before per-use spill recovery.
use super::*;

#[derive(Clone, Copy)]
struct RegionGates {
    entry: usize,
    exits_start: u32,
    exits_len: u32,
}

struct Region {
    header: usize,
    parent: Option<usize>,
    gates: Option<RegionGates>,
    excess: usize,
}

struct Forest {
    owner: Vec<Option<usize>>,
    regions: Vec<Region>, // Children precede parents.
    exit_targets: Box<[usize]>,
}

impl Forest {
    fn exits(&self, gates: RegionGates) -> &[usize] {
        let start = gates.exits_start as usize;
        &self.exit_targets[start..start + gates.exits_len as usize]
    }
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
///
/// A loop region receives valid `RegionGates` iff:
/// 1. Its header has a single non-backedge predecessor `entry` ending in `Jump`,
///    and no non-header block inside the region has an outside predecessor.
/// 2. Every exit target `e` reachable from the region has ALL of its CFG
///    incoming edges strictly from inside the region (`e` is dedicated),
///    guaranteeing `entry` dominates every exit so stores at `entry` dominate
///    reloads at any live exit without polluting shared merge blocks.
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
    let mut peak = peaks.to_vec();
    let mut incoming = vec![0usize; count];
    let mut succ_offsets = Vec::with_capacity(count + 1);
    let mut succ_targets = Vec::with_capacity(count.saturating_mul(2));
    succ_offsets.push(0);
    for (source, block) in body.blocks.iter().enumerate() {
        for edge in terminator_successors(&block.terminator) {
            let target = body.block_index(edge.block)?;
            succ_targets.push(target);
            incoming[target] += 1;
            if dominance.dominates(target, source) {
                headers[target] = true;
                include_header(source, target, &mut enclosing, &mut outer, dominance)?;
            } else {
                pending[source] += 1;
                predecessors[target].push(source);
            }
        }
        succ_offsets.push(succ_targets.len());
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
            peak[header] = peak[header].max(peak[block]);
            owner[block] = indices[header];
        }
        if let Some(index) = indices[block] {
            regions[index].parent = owner[block];
            owner[block] = Some(index);
            regions[index].excess = peak[block].saturating_sub(capacity);
        }
    }

    // Build flat region -> member-blocks CSR so gate validation touches only
    // each region's member blocks and their outgoing edges.
    let region_count = regions.len();
    let mut region_counts = vec![0usize; region_count];
    for &first_region in &owner {
        let mut cursor = first_region;
        while let Some(region_idx) = cursor {
            region_counts[region_idx] += 1;
            cursor = regions[region_idx].parent;
        }
    }
    let mut region_offsets = Vec::with_capacity(region_count + 1);
    region_offsets.push(0);
    let mut total_members = 0usize;
    for &len in &region_counts {
        total_members += len;
        region_offsets.push(total_members);
    }
    let mut region_blocks = vec![0usize; total_members];
    let mut region_cursor = region_offsets[..region_count].to_vec();
    for (block, &first_region) in owner.iter().enumerate() {
        let mut cursor = first_region;
        while let Some(region_idx) = cursor {
            let slot = region_cursor[region_idx];
            region_blocks[slot] = block;
            region_cursor[region_idx] = slot + 1;
            cursor = regions[region_idx].parent;
        }
    }

    let mut in_region = vec![false; count];
    let mut internal_in = vec![0usize; count];
    let mut exit_edges_to = vec![0usize; count];
    let mut region_exits = Vec::new();
    let mut exit_targets = Vec::new();

    for region_idx in 0..region_count {
        let header = regions[region_idx].header;
        let &[entry] = predecessors[header].as_slice() else {
            continue;
        };
        if !matches!(
            body.blocks[entry].terminator,
            selected_instructions::SelectedTerminator::Jump { .. }
        ) {
            continue;
        }
        let members = &region_blocks[region_offsets[region_idx]..region_offsets[region_idx + 1]];
        for &block in members {
            in_region[block] = true;
        }
        let mut valid_region = !in_region[entry];
        if valid_region {
            for &block in members {
                let start = succ_offsets[block];
                let end = succ_offsets[block + 1];
                for &target in &succ_targets[start..end] {
                    if in_region[target] {
                        internal_in[target] += 1;
                    } else {
                        if exit_edges_to[target] == 0 {
                            region_exits.push(target);
                        }
                        exit_edges_to[target] += 1;
                    }
                }
            }
            for &block in members {
                let expected = if block == header {
                    internal_in[block] + 1
                } else {
                    internal_in[block]
                };
                if incoming[block] != expected {
                    valid_region = false;
                    break;
                }
            }
        }
        if valid_region && !region_exits.is_empty() {
            let all_dedicated = region_exits.iter().all(|&exit| {
                exit != entry
                    && body.blocks[exit].id != body.entry_block
                    && exit_edges_to[exit] == incoming[exit]
            });
            if all_dedicated {
                region_exits.sort_unstable();
                let exits_start = u32::try_from(exit_targets.len()).ok()?;
                let exits_len = u32::try_from(region_exits.len()).ok()?;
                exit_targets.extend_from_slice(&region_exits);
                regions[region_idx].gates = Some(RegionGates {
                    entry,
                    exits_start,
                    exits_len,
                });
            }
        }
        for &block in members {
            in_region[block] = false;
            internal_in[block] = 0;
        }
        for &exit in &region_exits {
            exit_edges_to[exit] = 0;
        }
        region_exits.clear();
    }

    Some(Forest {
        owner,
        regions,
        exit_targets: exit_targets.into_boxed_slice(),
    })
}

#[derive(Default)]
struct Gap {
    loads: Vec<SelectedInstruction>,
    stores: Vec<SelectedInstruction>,
}

#[derive(Clone, Copy)]
enum SplitBank {
    ScalarWord(register_model::RegisterClassId),
    Packed {
        classes: [Option<register_model::RegisterClassId>; 2],
        allow_512: bool,
    },
}

impl SplitBank {
    fn contains(self, class: register_model::RegisterClassId) -> bool {
        match self {
            Self::ScalarWord(word) => class == word,
            Self::Packed { classes, .. } => classes.contains(&Some(class)),
        }
    }

    fn allows_register(self, value: &VirtualRegister) -> Option<SpillWidth> {
        if value.entry_fixed_view.is_some() {
            return None;
        }
        let width = spill_width_for_register(value)?;
        match self {
            Self::ScalarWord(_) => {
                if !matches!(
                    value.origin,
                    VirtualRegisterOrigin::InstructionResult { .. }
                        | VirtualRegisterOrigin::BlockParameter { .. }
                ) || width != SpillWidth::Word
                {
                    return None;
                }
                Some(width)
            }
            Self::Packed { allow_512, .. } => {
                if !matches!(
                    value.origin,
                    VirtualRegisterOrigin::InstructionResult { .. }
                        | VirtualRegisterOrigin::BlockParameter { .. }
                        | VirtualRegisterOrigin::InstructionScratch { .. }
                ) {
                    return None;
                }
                match width {
                    SpillWidth::Packed128 | SpillWidth::Packed256 if !allow_512 => Some(width),
                    SpillWidth::Packed512 if allow_512 => Some(width),
                    SpillWidth::Word
                    | SpillWidth::Packed128
                    | SpillWidth::Packed256
                    | SpillWidth::Packed512 => None,
                }
            }
        }
    }

    fn allows_transfer(self, transfer_kind: SpillTransferKind) -> bool {
        match self {
            Self::ScalarWord(_) => matches!(transfer_kind, SpillTransferKind::GprWordDirectFrame),
            Self::Packed { .. } => matches!(
                transfer_kind,
                SpillTransferKind::PackedDirectFrame(_) | SpillTransferKind::PackedIndirect(_)
            ),
        }
    }
}

fn def_class_for_key(
    environment: &ValidatedTargetRegisterEnvironment,
    key: Option<register_model::RegisterConstraintKey>,
) -> Option<register_model::RegisterClassId> {
    let row = environment.constraint(key?)?;
    row.operands
        .iter()
        .find(|operand| operand.access == RegisterOperandAccess::Def)
        .map(|operand| operand.class)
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
    let candidate_list: Vec<VirtualRegisterId> = candidates.collect();
    if let Some((word, available)) = word_capacity(environment)
        && let Some(result) = split_for_bank(
            source,
            function,
            ranges,
            &candidate_list,
            environment,
            dominance,
            SplitBank::ScalarWord(word),
            available,
        )
    {
        return Some(result);
    }

    let body = source.selected_plan().functions.get(function)?;
    let has_candidate_in_classes =
        |first: Option<register_model::RegisterClassId>,
         second: Option<register_model::RegisterClassId>| {
            candidate_list.iter().any(|&register| {
                body.virtual_register(register)
                    .is_some_and(|value| first == Some(value.class) || second == Some(value.class))
            })
        };
    let keys = environment.selected_keys_ref();
    let vec128 = def_class_for_key(
        environment,
        keys.packed_load_128_frame.or(keys.packed_load_128),
    );
    let vec256 = def_class_for_key(
        environment,
        keys.packed_load_256_frame.or(keys.packed_load_256),
    );
    if (vec128.is_some() || vec256.is_some()) && has_candidate_in_classes(vec128, vec256) {
        let bank = if source
            .selected_plan()
            .contracts
            .x86_deployment_features()
            .contains(target::X86TargetFeature::Avx512vl)
        {
            selected_instruction_analyses::loop_optimization::legality::LoopVectorBank::ShortEvex
        } else {
            selected_instruction_analyses::loop_optimization::legality::LoopVectorBank::Baseline
        };
        let available = usize::from(
            bank.capacities(environment.physical(), environment.reservations())
                .1,
        );
        if available > 1
            && let Some(result) = split_for_bank(
                source,
                function,
                ranges,
                &candidate_list,
                environment,
                dominance,
                SplitBank::Packed {
                    classes: [vec128, vec256],
                    allow_512: false,
                },
                available,
            )
        {
            return Some(result);
        }
    }

    if let Some(vec512) = def_class_for_key(
        environment,
        keys.packed_load_512_frame.or(keys.packed_load_512),
    ) && has_candidate_in_classes(Some(vec512), None)
    {
        let available = usize::from(
            selected_instruction_analyses::loop_optimization::legality::LoopVectorBank::Zmm
                .capacities(environment.physical(), environment.reservations())
                .1,
        );
        if available > 1 {
            return split_for_bank(
                source,
                function,
                ranges,
                &candidate_list,
                environment,
                dominance,
                SplitBank::Packed {
                    classes: [Some(vec512), None],
                    allow_512: true,
                },
                available,
            );
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn split_for_bank(
    source: &impl ValidatedSelectedAnalysis,
    function: usize,
    ranges: &FunctionLiveRanges,
    candidates: &[VirtualRegisterId],
    environment: &ValidatedTargetRegisterEnvironment,
    dominance: &BlockDominance,
    bank: SplitBank,
    available: usize,
) -> Option<(VirtualRegisterId, SelectedProgram)> {
    let body = source.selected_plan().functions.get(function)?;
    // Leave a transient home for a phase transition (a two-address copy
    // or the address scratch of a direct frame transfer).
    let capacity = available.checked_sub(1)?;
    let count = body.blocks.len();
    let peaks = peak_pressure_for_classes(body, ranges, &vec![true; count], |class| {
        bank.contains(class)
    });
    if !peaks.iter().any(|&peak| peak > capacity) {
        return None;
    }
    let forest = forest(body, dominance, &peaks, capacity)?;
    if !forest
        .regions
        .iter()
        .any(|region| region.gates.is_some() && region.excess > 0)
    {
        return None;
    }
    let mut excluded = vec![true; body.virtual_registers.len()];
    for &register in candidates {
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
    for region in &forest.regions {
        if let Some(gates) = region.gates {
            let entry = gates.entry;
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
    let mut touched = vec![false; forest.regions.len()];
    let mut saved = vec![false; forest.regions.len()];
    let mut local_saves = vec![0; forest.regions.len()];
    let mut inherited = vec![0; forest.regions.len()];
    let mut first = None;
    let mut saves_at_entry = vec![None; count];
    let mut reloads_at_exit = vec![None; count];
    let mut boundaries: Vec<(usize, usize, usize)> = Vec::new();
    let mut live_exits_pool: Vec<usize> = Vec::new();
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
        if !bank.contains(range.class) || excluded[index] {
            continue;
        }
        let value = body.virtual_register(register)?;
        let Some(width) = bank.allows_register(value) else {
            continue;
        };
        for &(entry, gap) in &gaps[index] {
            last[entry] = gap;
        }
        touched.fill(false);
        let fragments = ranges.fragments(range);
        for fragment in fragments {
            let block = body.block_index(fragment.block)?;
            if let Some(region) = forest.owner[block]
                && body.blocks.block_references_register(block, register)
            {
                touched[region] = true;
            }
            let domain = &ranges.block_domains[block];
            live_in[block] |= fragment.start == domain.start;
            live_out[block] |= fragment.end == domain.end;
        }
        for (ordinal, region) in forest.regions.iter().enumerate() {
            if let Some(parent) = region.parent {
                touched[parent] |= touched[ordinal];
            }
        }
        let slot = LocalStorageSlotId::Spill { register };
        boundaries.clear();
        live_exits_pool.clear();
        for (ordinal, region) in forest.regions.iter().enumerate().rev() {
            saved[ordinal] = region.parent.is_some_and(|parent| saved[parent]);
            inherited[ordinal] = region
                .parent
                .map_or(0, |parent| inherited[parent] + local_saves[parent]);
            let Some(gates) = region.gates else {
                continue;
            };
            let entry = gates.entry;
            if saved[ordinal]
                || touched[ordinal]
                || local_saves[ordinal] + inherited[ordinal] >= region.excess
                || settled[entry]
                || !live_out[entry]
                || !live_in[region.header]
                || !live_out[region.header]
            {
                continue;
            }
            let exits = forest.exits(gates);
            let exits_start = live_exits_pool.len();
            let mut any_live_exit_settled = false;
            for &exit in exits {
                if live_in[exit] {
                    if settled[exit] {
                        any_live_exit_settled = true;
                        break;
                    }
                    live_exits_pool.push(exit);
                }
            }
            let exits_len = live_exits_pool.len() - exits_start;
            if any_live_exit_settled || exits_len == 0 {
                live_exits_pool.truncate(exits_start);
                continue;
            }
            saved[ordinal] = true;
            local_saves[ordinal] += 1;
            boundaries.push((entry, exits_start, exits_len));
            if last[entry] == 0 {
                saves_at_entry[entry] = Some(register);
            }
            for &exit in &live_exits_pool[exits_start..exits_start + exits_len] {
                reloads_at_exit[exit] = Some(register);
            }
        }
        if !boundaries.is_empty() {
            let constraints = verify_spill_constraints(environment, value, width, false).ok()?;
            if !bank.allows_transfer(constraints.transfer_kind) {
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
            for &(entry, exits_start, exits_len) in &boundaries {
                if edits[entry].is_empty() {
                    edits[entry]
                        .resize_with(body.blocks[entry].instructions.len() + 1, Gap::default);
                }
                // Save before the preheader creates the next phase's temporaries.
                let save_at = last[entry];
                // At a shared exit/preheader, leave a value in its slot if the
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
                let live_exits = &live_exits_pool[exits_start..exits_start + exits_len];
                for &exit in live_exits {
                    if edits[exit].is_empty() {
                        edits[exit]
                            .resize_with(body.blocks[exit].instructions.len() + 1, Gap::default);
                    }
                    if saves_at_entry[exit] != Some(register) {
                        // A bank produced in the preheader can interfere with
                        // every hot home there. Give its post-loop segment an
                        // independent home when the single live exit dominates
                        // all later references. Never rename through a join or
                        // backedge.
                        let mut destination = register;
                        if boundaries.len() == 1
                            && live_exits.len() == 1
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
                    // Retire outgoing values before bringing the next bank in.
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
