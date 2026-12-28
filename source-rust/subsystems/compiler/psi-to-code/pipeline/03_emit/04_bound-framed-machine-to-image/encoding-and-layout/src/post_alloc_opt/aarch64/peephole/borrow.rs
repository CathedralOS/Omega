//! Promote fields of a small, exclusively borrowed record in an ordinary
//! leaf procedure. Only accept a single memory base, fixed whole-word
//! transfers, no pointer escape, and no implicit side effects. The borrow
//! contract supplies the initialized extent and exclusive write access.
use crate::post_alloc_opt::aarch64::decode::{
    PairRegClass, SingleRegClass, encode_ldp_stp, match_signed_offset_pair_op, match_single_mem_op,
    read_u32_le,
};
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use crate::post_alloc_opt::{ForeignSiteSet, has_instruction_boundary};
use calling_conventions::{
    IndirectPointerLocation, MachineRegister::Aarch64X, ValueClass, ValueLocation,
};
use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence as Branch,
    FunctionFragmentControlProvenance as Control,
};
use selected_instructions::SelectedProgramContracts;

const MOV: u32 = 0xaa00_03e0;
fn mov(destination: u32, source: u32) -> u32 {
    MOV | (source << 16) | destination
}
fn transfers(load: bool, base: u32, fields: &[u32]) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    for (pair_index, chunk) in fields.chunks(2).enumerate() {
        let instruction_word = match *chunk {
            [first_register, second_register] => encode_ldp_stp(
                load,
                PairRegClass::X,
                first_register,
                second_register,
                base,
                16 * pair_index as i64,
            )?,
            [single_register] => {
                0xf900_0000
                    | (u32::from(load) << 22)
                    | ((pair_index as u32) << 11)
                    | (base << 5)
                    | single_register
            }
            _ => return None,
        };
        bytes.extend_from_slice(&instruction_word.to_le_bytes())
    }
    Some(bytes)
}

pub(in crate::post_alloc_opt) fn promote(
    fragment: &mut FunctionFragment,
    edges: &SuccessorGraph,
    contracts: &SelectedProgramContracts,
    controls: &mut crate::pgo_layout::ResolvedControls<'_>,
    writable_gprs: u32,
) -> Option<()> {
    let abi = contracts.function_abi(fragment.machine)?;
    let [param] = abi.structural_parameters.as_ref() else {
        return None;
    };
    if param.access != terminal_psi::StructuralAccess::MutableBorrow
        || !param.projected_qualifications.is_empty()
        || param.shape.class != ValueClass::BorrowedReference
        || param.shape != param.placement.shape
        || param.shape.alignment < 8
        || !abi.call_plan.policy.is_aapcs64()
        || abi.call_plan.result.is_some()
        || abi.assembly_verbatim
        || abi.assembly_return.is_some()
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
        || fragment.blocks.len() > 64
        || fragment.byte_count > 4096
    {
        return None;
    }
    let &[
        ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(Aarch64X(pointer_register @ 0..=7)),
            copy_stack_byte_offset: None,
            byte_size,
            alignment,
        },
    ] = param.placement.locations.as_slice()
    else {
        return None;
    };
    if byte_size != param.shape.byte_size
        || alignment < 8
        || !(16..=56).contains(&byte_size)
        || byte_size % 8 != 0
    {
        return None;
    }
    let base = u32::from(pointer_register);
    let count = (byte_size / 8) as usize;
    let volatile = crate::post_alloc_opt::aarch64::arguments::return_scratch(&abi.call_plan);
    // Skip empty entry jumps. Require the constant prefix to execute once
    // and dominate every subsequent block, including all returns.
    let prefix_block = fragment
        .blocks
        .iter()
        .position(|block| block.instructions.iter().any(|row| !row.bytes.is_empty()))?;
    for block_index in 0..fragment.blocks.len() {
        if block_index <= prefix_block && edges.of(block_index) != [block_index as u32 + 1]
            || edges
                .of(block_index)
                .iter()
                .any(|&to| to as usize <= prefix_block && block_index >= prefix_block)
        {
            return None;
        }
    }
    let mut aliases = [None; 32];
    let mut fields = Vec::new();
    let mut sites = ForeignSiteSet::default();
    let mut defined = 0u32;
    let mut copies = Vec::new();
    // Earlier passes can already have promoted every field. Recognize a
    // complete, non-aliasing load suffix and keep it in its original rows.
    let mut resident = Vec::new();
    let mut prefix_loads = Vec::new();
    for (row_index, row) in fragment.blocks[prefix_block]
        .instructions
        .iter()
        .enumerate()
    {
        if row.bytes.is_empty() {
            continue;
        }
        if let Some(word) = read_u32_le(&row.bytes) {
            if let Some(pair) = match_signed_offset_pair_op(word) {
                resident.extend([pair.rt1, pair.rt2]);
                prefix_loads.extend_from_slice(&row.bytes);
                continue;
            }
            if let Some(single) = match_single_mem_op(word) {
                resident.push(single.rt);
                prefix_loads.extend_from_slice(&row.bytes);
                continue;
            }
        }
        if !resident.is_empty() {
            return None;
        }
        for &bytes in row.bytes.as_chunks::<4>().0 {
            let instruction_word = u32::from_le_bytes(bytes);
            let destination_register = instruction_word & 31;
            if destination_register == base || destination_register == 31 {
                return None;
            }
            if copies.is_empty() && instruction_word & 0xff80_0000 == 0xd280_0000 {
                defined |= 1 << destination_register
            } else if copies.is_empty()
                && instruction_word & 0xff80_0000 == 0xf280_0000
                && defined & (1 << destination_register) != 0
            {
            } else if instruction_word & 0xffe0_ffe0 == MOV
                && row.bytes.len() == 4
                && volatile & (1 << destination_register) != 0
                && defined & (1 << destination_register) == 0
            {
                let source_register = (instruction_word >> 16) & 31;
                if defined & (1 << source_register) == 0
                    || aliases[destination_register as usize]
                        .replace(source_register)
                        .is_some()
                {
                    return None;
                }
                fields.push(destination_register);
                copies.push(row_index);
            } else {
                return None;
            }
        }
    }
    let already_promoted = !resident.is_empty();
    let reserved = aliases
        .iter()
        .enumerate()
        .fold(0u32, |mask, (register_index, alias)| {
            mask | if alias.is_some() {
                1 << register_index
            } else {
                0
            }
        });
    if already_promoted {
        if resident.len() != count
            || !valid_resident(base, &resident, &prefix_loads, reserved | defined)
        {
            return None;
        }
        fields = resident;
    } else {
        if fields.len() < count {
            return None;
        }
        fields.truncate(count);
    }
    let stores = transfers(false, base, &fields)?;
    let mut edits = Vec::new();
    let mut exits = Vec::new();
    let mut writebacks = 0u64;
    let mut loaded = 0u32;
    let mut stored = 0u32;
    for (block_index, block) in fragment.blocks.iter().enumerate() {
        sites.populate_from_rows(&block.instructions);
        if !sites.is_empty() {
            return None;
        }
        let writeback = already_promoted
            && block
                .instructions
                .last()
                .is_some_and(|row| matches!(row.control, Control::Return { .. }));
        if writeback
            && !block.instructions[..block.instructions.len() - 1]
                .iter()
                .flat_map(|row| row.bytes.iter())
                .eq(stores.iter())
        {
            return None;
        }
        if writeback {
            writebacks |= 1 << block_index;
        }
        for (row_index, row) in block.instructions.iter().enumerate() {
            if row.normalized_foreign_call_fixup.is_some()
                || row.image_address_fixup.is_some()
                || row.internal_machine_fixup.is_some()
            {
                return None;
            }
            if let Some(branch) = row.branch.as_deref() {
                if row_index + 1 != block.instructions.len() {
                    return None;
                }
                match branch {
                    Branch::Jump(_)
                        if row.bytes.is_empty() || read_u32_le(&row.bytes)? >> 26 == 5 => {}
                    Branch::Conditional(_) => {
                        let instruction_word = read_u32_le(&row.bytes)?;
                        if instruction_word & 0xff00_0010 != 0x5400_0000
                            && !(instruction_word & 0x7e00_0000 == 0x3400_0000
                                && (reserved | (1 << base)) & (1 << (instruction_word & 31)) == 0)
                        {
                            return None;
                        }
                    }
                    _ => return None,
                }
                continue;
            }
            if matches!(row.control, Control::Return { .. })
                && read_u32_le(&row.bytes)? == 0xd65f_03c0
                && row_index + 1 == block.instructions.len()
            {
                exits.push((block_index, row_index));
                continue;
            }
            if has_instruction_boundary(row, &sites) || row.bytes.len() % 4 != 0 {
                return None;
            }
            if block_index <= prefix_block || writeback || row.bytes.is_empty() {
                continue;
            }
            let instruction_word = read_u32_le(&row.bytes)?;
            let memory_access = if let Some(single_access) = match_single_mem_op(instruction_word) {
                if single_access.rn != base || single_access.class != SingleRegClass::X {
                    return None;
                }
                Some((
                    single_access.is_load,
                    single_access.offset,
                    [Some(single_access.rt), None],
                ))
            } else if let Some(pair_access) = match_signed_offset_pair_op(instruction_word) {
                if pair_access.rn != base || pair_access.class != PairRegClass::X {
                    return None;
                }
                Some((
                    pair_access.is_load,
                    pair_access.offset,
                    [Some(pair_access.rt1), Some(pair_access.rt2)],
                ))
            } else {
                None
            };
            if let Some((load, byte_offset, registers)) = memory_access {
                if already_promoted || byte_offset < 0 || byte_offset % 8 != 0 {
                    return None;
                }
                let mut words = Vec::new();
                for (lane_index, target_register) in registers.into_iter().flatten().enumerate() {
                    let index = byte_offset as usize / 8 + lane_index;
                    let field = *fields.get(index)?;
                    if target_register == base
                        || reserved & (1 << target_register) != 0
                        || (load && defined & (1 << target_register) != 0)
                    {
                        return None;
                    }
                    if load {
                        loaded |= 1 << index;
                        words.push(mov(target_register, field))
                    } else {
                        stored |= 1 << index;
                        words.push(mov(field, target_register))
                    }
                }
                edits.push((block_index, row_index, words));
                continue;
            }
            // No calls, traps, system, memory or opaque instructions.
            let second_source_register = (instruction_word >> 16) & 31;
            let first_source_register = (instruction_word >> 5) & 31;
            let destination_register = instruction_word & 31;
            if instruction_word & 0xffe0_ffff == 0xeb00_001f | (first_source_register << 5)
                && (reserved | (1 << base))
                    & ((1 << second_source_register) | (1 << first_source_register))
                    == 0
            {
                continue;
            }
            let mut rewritten_word = instruction_word;
            if matches!(
                instruction_word & 0xff20_0000,
                0x8b00_0000 | 0xcb00_0000 | 0xaa00_0000 | 0xca00_0000
            ) {
                if first_source_register == base || second_source_register == base {
                    return None;
                }
                if let Some(source_register) = aliases[second_source_register as usize] {
                    rewritten_word = (rewritten_word & !(31 << 16)) | (source_register << 16)
                }
                if let Some(source_register) = aliases[first_source_register as usize] {
                    rewritten_word = (rewritten_word & !(31 << 5)) | (source_register << 5)
                }
            } else if matches!(
                instruction_word & 0xffc0_0000,
                0x9100_0000
                    | 0xd100_0000
                    | 0xf100_0000
                    | 0xd340_0000
                    | 0x9240_0000
                    | 0xd240_0000
                    | 0xb240_0000
            ) {
                if first_source_register == base
                    || first_source_register == 31
                    || reserved & (1 << first_source_register) != 0
                {
                    return None;
                }
            } else if instruction_word & 0xffe0_0000 == 0x93c0_0000
                || instruction_word & 0xffe0_fc00 == 0x9b00_7c00
            {
                if (reserved | (1 << base))
                    & ((1 << first_source_register) | (1 << second_source_register))
                    != 0
                {
                    return None;
                }
            } else {
                return None;
            }
            if (instruction_word & 0xffc0_0000 == 0xf100_0000 && destination_register != 31)
                || (reserved | defined | (1 << base)) & (1 << destination_register) != 0
                || (destination_register == 31 && instruction_word & 0xffc0_0000 != 0xf100_0000)
            {
                return None;
            }
            if rewritten_word != instruction_word {
                edits.push((block_index, row_index, vec![rewritten_word]))
            }
        }
    }
    if exits.is_empty() || (!already_promoted && (loaded != ((1 << count) - 1) || stored != loaded))
    {
        return None;
    }
    let loads = if already_promoted {
        None
    } else {
        Some(transfers(true, base, &fields)?)
    };

    for (block_index, row_index, words) in edits {
        fragment.blocks[block_index].instructions[row_index].bytes =
            words.into_iter().flat_map(u32::to_le_bytes).collect()
    }
    for &copy_index in &copies {
        fragment.blocks[prefix_block].instructions[copy_index]
            .bytes
            .clear()
    }
    if let Some(loads) = loads {
        fragment.blocks[prefix_block].instructions[copies[0]].bytes = loads.into();
    }
    let pinned = fields
        .iter()
        .fold(1 << base, |mask, &register| mask | (1 << register));
    let live = coalesce(
        fragment,
        edges,
        prefix_block,
        volatile & !pinned & !reserved,
        writebacks,
        pinned,
    );
    for block_index in prefix_block + 1..fragment.blocks.len() {
        let Some(branch_row) = fragment.blocks[block_index].instructions.last() else {
            continue;
        };
        if controls.get(branch_row.instruction).is_none_or(|forms| {
            forms.baseline.alternative != branch_row.alternative || forms.baseline.bytes.len() != 4
        }) {
            continue;
        }
        if let Some((fallthrough_index, code)) = diamond(
            fragment,
            edges,
            block_index,
            &live,
            pinned,
            volatile & writable_gprs,
            prefix_block,
        ) {
            let branch_row = fragment.blocks[block_index]
                .instructions
                .last_mut()
                .unwrap();
            branch_row.bytes.clear();
            controls.record_fallthrough_guard(branch_row.instruction);
            let rows = &mut fragment.blocks[fallthrough_index].instructions;
            let (_, body) = rows.split_last_mut().unwrap();
            for row in body.iter_mut() {
                row.bytes.clear();
            }
            body[0].bytes = code.into_iter().flat_map(u32::to_le_bytes).collect();
            break;
        }
    }
    if already_promoted {
        return Some(());
    }
    for (block_index, row_index) in exits {
        fragment.blocks[block_index].instructions[row_index]
            .bytes
            .splice(..0, stores.iter().copied());
    }
    Some(())
}

fn valid_resident(base: u32, fields: &[u32], bytes: &[u8], unavailable: u32) -> bool {
    let mut used = unavailable | (1 << base);
    for &register in fields {
        if !matches!(register, 0..=17 | 19..=28) || used & (1 << register) != 0 {
            return false;
        }
        used |= 1 << register;
    }
    transfers(true, base, fields).as_deref() == Some(bytes)
}

// The admission scan has restricted body words to register arithmetic,
// immediate arithmetic and bitfield extracts. SP operands are excluded.
fn binary(instruction_word: u32) -> bool {
    matches!(
        instruction_word >> 24,
        0x8b | 0xcb | 0xaa | 0xca | 0x93 | 0x9b | 0xeb
    )
}
fn reads(instruction_word: u32) -> u32 {
    let mut read_mask = 1 << ((instruction_word >> 5) & 31);
    if binary(instruction_word) {
        read_mask |= 1 << ((instruction_word >> 16) & 31)
    }
    read_mask & 0x7fff_ffff
}
fn rewrite(instruction_word: u32, from: u32, to: u32) -> u32 {
    let mut out = instruction_word;
    if (instruction_word >> 5) & 31 == from {
        out = (out & !(31 << 5)) | (to << 5)
    }
    if binary(instruction_word) && (instruction_word >> 16) & 31 == from {
        out = (out & !(31 << 16)) | (to << 16)
    }
    out
}
fn coalesce(
    fragment: &mut FunctionFragment,
    edges: &SuccessorGraph,
    prefix_block: usize,
    available: u32,
    writebacks: u64,
    pinned: u32,
) -> [u32; 64] {
    // Keep branch operands and every value consumed on any successor path.
    let mut uses = [0u32; 64];
    let mut defs = [0u32; 64];
    let mut tail = [0u32; 64];
    for (block_index, block) in fragment.blocks.iter().enumerate().skip(prefix_block + 1) {
        // A verified store-only exit consumes all fields and the base.
        // Never decode STP or STR as a register definition.
        if writebacks & (1 << block_index) != 0 {
            uses[block_index] = pinned;
            continue;
        }
        for row in &block.instructions {
            if row.branch.is_some() {
                if let Some(instruction_word) = read_u32_le(&row.bytes)
                    && instruction_word & 0x7e00_0000 == 0x3400_0000
                {
                    tail[block_index] = 1 << (instruction_word & 31);
                }
                continue;
            }
            if !matches!(row.control, Control::None) {
                continue;
            }
            for &bytes in row.bytes.as_chunks::<4>().0 {
                let instruction_word = u32::from_le_bytes(bytes);
                uses[block_index] |= reads(instruction_word) & !defs[block_index];
                defs[block_index] |= 1 << (instruction_word & 31)
            }
        }
    }
    let mut entry = uses;
    loop {
        let mut changed = false;
        for block_index in (prefix_block + 1..fragment.blocks.len()).rev() {
            for &to in edges.of(block_index) {
                tail[block_index] |= entry[to as usize];
            }
            let updated_live = uses[block_index] | (tail[block_index] & !defs[block_index]);
            changed |= updated_live != entry[block_index];
            entry[block_index] = updated_live;
        }
        if !changed {
            break;
        }
    }
    for (block_index, block) in fragment
        .blocks
        .iter_mut()
        .enumerate()
        .skip(prefix_block + 1)
    {
        if writebacks & (1 << block_index) != 0 {
            continue;
        }
        let scratch = available & !tail[block_index];
        let mut operations = Vec::new();
        for (row_index, row) in block.instructions.iter().enumerate() {
            if row.branch.is_some() || !matches!(row.control, Control::None) {
                continue;
            }
            for &bytes in row.bytes.as_chunks::<4>().0 {
                operations.push((row_index, u32::from_le_bytes(bytes)))
            }
        }
        if !operations
            .iter()
            .any(|&(_, instruction_word)| instruction_word & 0xffe0_ffe0 == MOV)
        {
            continue;
        }
        for &(row_index, _) in &operations {
            block.instructions[row_index].bytes.clear()
        }
        // Propagate copies until either physical register changes.
        for operation_index in 0..operations.len() {
            let instruction_word = operations[operation_index].1;
            if instruction_word & 0xffe0_ffe0 != MOV {
                continue;
            }
            let destination_register = instruction_word & 31;
            let source_register = (instruction_word >> 16) & 31;
            if destination_register == 31 || source_register == 31 {
                continue;
            }
            for (_, operation) in &mut operations[operation_index + 1..] {
                *operation = rewrite(*operation, destination_register, source_register);
                if *operation & 31 == destination_register || *operation & 31 == source_register {
                    break;
                }
            }
        }
        let mut live = !scratch;
        let mut keep = vec![true; operations.len()];
        for operation_index in (0..operations.len()).rev() {
            let instruction_word = operations[operation_index].1;
            let destination_register = instruction_word & 31;
            if destination_register != 31 && live & (1 << destination_register) == 0 {
                keep[operation_index] = false;
                continue;
            }
            live = (live & !(1 << destination_register)) | reads(instruction_word);
        }
        let mut position = 0;
        operations.retain(|_| {
            position += 1;
            keep[position - 1]
        });
        // Compute straight into the field register when the source
        // temporary is local and there is no intervening interference.
        for operation_index in (0..operations.len()).rev() {
            let instruction_word = operations[operation_index].1;
            if instruction_word & 0xffe0_ffe0 != MOV {
                continue;
            }
            let destination_register = instruction_word & 31;
            let source_register = (instruction_word >> 16) & 31;
            if source_register == destination_register
                || destination_register == 31
                || scratch & (1 << source_register) == 0
            {
                continue;
            }
            let Some(producer_index) = (0..operation_index)
                .rev()
                .find(|&candidate| operations[candidate].1 & 31 == source_register)
            else {
                continue;
            };
            if operations[producer_index + 1..operation_index]
                .iter()
                .any(|&(_, operation)| {
                    operation & 31 == destination_register
                        || reads(operation) & (1 << destination_register) != 0
                })
            {
                continue;
            }
            let end = (operation_index + 1..operations.len())
                .find(|&later_index| operations[later_index].1 & 31 == source_register)
                .map_or(operations.len(), |later_index| later_index + 1);
            let mut conflict = false;
            let mut blocked = false;
            for &(_, operation) in &operations[operation_index + 1..end] {
                if blocked && reads(operation) & (1 << source_register) != 0 {
                    conflict = true
                }
                blocked |= operation & 31 == destination_register;
            }
            if conflict {
                continue;
            }
            operations[producer_index].1 =
                (operations[producer_index].1 & !31) | destination_register;
            for (_, operation) in &mut operations[producer_index + 1..end] {
                *operation = rewrite(*operation, source_register, destination_register)
            }
            operations.remove(operation_index);
        }
        for (row_index, instruction_word) in operations {
            block.instructions[row_index]
                .bytes
                .extend_from_slice(&instruction_word.to_le_bytes())
        }
    }
    entry
}

// If both arms are pure and reconverge, speculate their integer operations
// and select live results under the original flags. Never speculate a load.
fn diamond(
    fragment: &FunctionFragment,
    edges: &SuccessorGraph,
    guard_index: usize,
    live: &[u32; 64],
    pinned: u32,
    volatile: u32,
    prefix_block: usize,
) -> Option<(usize, Vec<u32>)> {
    let blocks = &fragment.blocks;
    let branch_row = blocks[guard_index].instructions.last()?;
    let Some(Branch::Conditional(conditional)) = branch_row.branch.as_deref() else {
        return None;
    };
    if read_u32_le(&branch_row.bytes)? & 0xff00_001f != 0x5400_0000
        || blocks.get(guard_index + 1)?.block != conditional.when_fallthrough_block
    {
        return None;
    }
    let fallthrough_index = guard_index + 1;
    let taken = blocks
        .iter()
        .position(|block| block.block == conditional.when_taken_block)?;
    if taken == fallthrough_index
        || taken <= prefix_block
        || (0..blocks.len()).any(|block_index| {
            block_index != guard_index
                && edges.of(block_index).contains(&(fallthrough_index as u32))
        })
    {
        return None;
    }
    let &[join] = edges.of(fallthrough_index) else {
        return None;
    };
    if edges.of(taken) != [join]
        || join as usize == taken
        || join as usize == fallthrough_index
        || join as usize == guard_index
    {
        return None;
    }
    let mut operations = Vec::new();
    let mut writes = u32::MAX;
    let mut paths = Vec::new();
    for arm in [taken, fallthrough_index] {
        let (last, body) = blocks[arm].instructions.split_last()?;
        if !matches!(last.branch.as_deref(),Some(Branch::Jump(jump)) if jump.target_block==blocks[join as usize].block)
        {
            return None;
        }
        let mut environment: [usize; 32] = std::array::from_fn(|register_index| register_index);
        let mut changed = 0u32;
        let start = operations.len();
        for row in body {
            if !matches!(row.control, Control::None) {
                return None;
            }
            for &raw in row.bytes.as_chunks::<4>().0 {
                let instruction_word = u32::from_le_bytes(raw);
                let destination_register = (instruction_word & 31) as usize;
                if destination_register == 31 || instruction_word & 0xffc0_0000 == 0xf100_0000 {
                    return None;
                }
                changed |= 1 << destination_register;
                let first_source = environment[((instruction_word >> 5) & 31) as usize];
                let second_source = if binary(instruction_word) {
                    environment[((instruction_word >> 16) & 31) as usize]
                } else {
                    31
                };
                environment[destination_register] = 32 + operations.len();
                operations.push((instruction_word, first_source, second_source));
            }
        }
        if !(2..=20).contains(&(operations.len() - start)) {
            return None;
        }
        writes &= changed;
        paths.push(environment);
    }
    let mut rematerialized = Vec::new();
    let mut needed = live[join as usize] | pinned;
    for row in &blocks[prefix_block].instructions {
        if let Some(instruction_word) = read_u32_le(&row.bytes)
            && instruction_word & 0xff80_0000 == 0xd280_0000
            && volatile & (1 << (instruction_word & 31)) != 0
        {
            let destination_register = (instruction_word & 31) as usize;
            if paths
                .iter()
                .all(|environment| environment[destination_register] == destination_register)
                && !operations.iter().any(|&(_, first_source, second_source)| {
                    first_source == destination_register || second_source == destination_register
                })
                && blocks[prefix_block]
                    .instructions
                    .iter()
                    .flat_map(|row| row.bytes.as_chunks::<4>().0)
                    .filter(|&&raw| u32::from_le_bytes(raw) & 31 == destination_register as u32)
                    .count()
                    == 1
            {
                rematerialized.push(instruction_word);
                needed &= !(1 << destination_register);
            }
        }
    }
    let mut pool = (volatile | writes) & 0x1ffb_ffff;
    let mut last = vec![0; 32 + operations.len()];
    for (operation_index, &(_, first_source, second_source)) in operations.iter().enumerate() {
        last[first_source] = operation_index + 1;
        last[second_source] = operation_index + 1;
    }
    let mut outputs = Vec::new();
    for destination_register in 0..31 {
        if needed & (1 << destination_register) == 0 {
            continue;
        }
        let (first_source, second_source) = (
            paths[0][destination_register],
            paths[1][destination_register],
        );
        if first_source == second_source {
            pool &= !(1 << destination_register);
            continue;
        }
        outputs.push((destination_register as u32, first_source, second_source));
        last[first_source] = usize::MAX;
        last[second_source] = usize::MAX;
    }
    let mut registers: Vec<u32> = (0..32).collect();
    let mut free = pool;
    for (destination_register, &end) in last[..31].iter().enumerate() {
        if end > 0 {
            free &= !(1 << destination_register);
        }
    }
    let mut code = Vec::new();
    for (operation_index, (instruction_word, first_source, second_source)) in
        operations.into_iter().enumerate()
    {
        for value_index in [first_source, second_source] {
            if last[value_index] == operation_index + 1 {
                free |= pool & (1 << registers[value_index]);
            }
        }
        if free == 0 {
            return None;
        }
        let destination_register = free.trailing_zeros();
        let mut rewritten_word =
            (instruction_word & !0x3ff) | (registers[first_source] << 5) | destination_register;
        if binary(instruction_word) {
            rewritten_word = (rewritten_word & !(31 << 16)) | (registers[second_source] << 16);
        }
        code.push(rewritten_word);
        registers.push(destination_register);
        if last[32 + operation_index] != 0 {
            free &= !(1 << destination_register);
        }
    }
    while !outputs.is_empty() {
        let output_index = outputs.iter().enumerate().position(
            |(candidate_index, &(destination_register, _, _))| {
                !outputs.iter().enumerate().any(
                    |(other_index, &(_, first_source, second_source))| {
                        candidate_index != other_index
                            && (registers[first_source] == destination_register
                                || registers[second_source] == destination_register)
                    },
                )
            },
        )?;
        let (destination_register, first_source, second_source) = outputs.remove(output_index);
        code.push(
            0x9a80_0000
                | (registers[second_source] << 16)
                | (registers[first_source] << 5)
                | destination_register,
        );
    }
    code.extend(rematerialized);
    Some((fallthrough_index, code))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rewrite_preserves_immediate_and_both_rotate_sources() {
        assert_eq!(rewrite(0x93d1_ce33, 17, 4), 0x93c4_cc93);
        assert_eq!(rewrite(0xd344_1589, 4, 7), 0xd344_1589);
        assert_eq!(reads(mov(2, 5)), 1 << 5);
    }
    #[test]
    fn odd_record_transfer_has_exact_extent() {
        let fields = [9, 10, 11, 12, 13];
        for load in [true, false] {
            let bytes = transfers(load, 3, &fields).unwrap();
            assert_eq!(bytes.len(), 12);
            let last = match_single_mem_op(read_u32_le(&bytes[8..]).unwrap()).unwrap();
            assert_eq!(
                (last.rn, last.rt, last.offset, last.is_load),
                (3, 13, 32, load)
            );
        }
    }

    #[test]
    fn promoted_fields_require_exact_whole_record_loads() {
        let fields = [21, 15, 16, 17, 19];
        let loads = transfers(true, 3, &fields).unwrap();
        assert!(valid_resident(3, &fields, &loads, 1 << 5));
        assert!(!valid_resident(3, &fields, &loads[..8], 0));
        assert!(!valid_resident(4, &fields, &loads, 0));
        assert!(!valid_resident(
            3,
            &fields,
            &transfers(false, 3, &fields).unwrap(),
            0
        ));
        let mut reordered = loads;
        reordered.rotate_left(4);
        assert!(!valid_resident(3, &fields, &reordered, 0));
    }

    #[test]
    fn reject_overlapping_or_reserved_field_registers() {
        for fields in [
            [10, 11, 10],
            [10, 11, 3],
            [18, 10, 11],
            [10, 11, 29],
            [10, 11, 9],
        ] {
            let loads = transfers(true, 3, &fields).unwrap();
            assert!(!valid_resident(3, &fields, &loads, 1 << 9));
        }
    }

    #[test]
    fn diamond_rejects_self_loop_taken_arm_and_accepts_distinct_join() {
        use crate::post_alloc_opt::tests::make_row;
        use machine_code::{
            FunctionFragmentBlockSpan, FunctionFragmentConditionalBranchEvidence,
            FunctionFragmentConditionalBranchPredicate, ResolvedJumpEvidence,
        };
        use selected_instructions::{MachineEncodedEffects, SelectedBlockId};
        use semantic_vocabulary::{EdgeId, MachineId};

        let empty_effects = || MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());

        let make_fragment = |taken_target: u32| {
            // b[0] (pre): empty
            // b[1] (guard): B.EQ b[3] (fallthrough b[2])
            // b[2] (fall): 2 pure ALU ops + B taken_target
            // b[3] (taken): 2 pure ALU ops + B taken_target
            // b[4] (join): RET
            let mut next_instruction = 0u32;
            let mut row = |bytes: Vec<u8>, branch: Option<Branch>, control: Control| {
                let mut r = make_row(next_instruction, 0, bytes, control);
                r.branch = branch.map(std::sync::Arc::new);
                next_instruction += 1;
                r
            };
            let b_eq = 0x5400_0000u32.to_le_bytes().to_vec();
            let b_uncond = 0x1400_0000u32.to_le_bytes().to_vec();
            // ADD X1, X1, #1; ADD X1, X1, #2
            let add1 = 0x9100_0421u32.to_le_bytes().to_vec();
            let add2 = 0x9100_0821u32.to_le_bytes().to_vec();
            // ADD X1, X1, #3; ADD X1, X1, #4
            let add3 = 0x9100_0c21u32.to_le_bytes().to_vec();
            let add4 = 0x9100_1021u32.to_le_bytes().to_vec();
            let ret = 0xd65f_03c0u32.to_le_bytes().to_vec();

            let jump_to = |src: u32, dst: u32| {
                Some(Branch::Jump(ResolvedJumpEvidence {
                    source_block: SelectedBlockId(src),
                    target_edge: None,
                    target_block: SelectedBlockId(dst),
                    target_offset: 0,
                    byte_displacement: 0,
                    decoded_effects: std::sync::Arc::new(empty_effects()),
                }))
            };
            let cond = Some(Branch::Conditional(
                FunctionFragmentConditionalBranchEvidence {
                    predicate: FunctionFragmentConditionalBranchPredicate::ZeroV1,
                    source_block: SelectedBlockId(1),
                    when_taken_edge: None,
                    when_taken_block: SelectedBlockId(3),
                    when_taken_offset: 0,
                    when_fallthrough_edge: None,
                    when_fallthrough_block: SelectedBlockId(2),
                    when_fallthrough_offset: 0,
                    byte_displacement: 0,
                    decoded_register_reads: std::sync::Arc::from([]),
                    decoded_effects: std::sync::Arc::new(empty_effects()),
                },
            ));

            let blocks = vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count: 0,
                    instructions: vec![row(Vec::new(), jump_to(0, 1), Control::None)],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: 0,
                    byte_count: 4,
                    instructions: vec![row(b_eq, cond, Control::None)],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(2),
                    offset: 4,
                    byte_count: 12,
                    instructions: vec![
                        row(add1, None, Control::None),
                        row(add2, None, Control::None),
                        row(b_uncond.clone(), jump_to(2, taken_target), Control::None),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(3),
                    offset: 16,
                    byte_count: 12,
                    instructions: vec![
                        row(add3, None, Control::None),
                        row(add4, None, Control::None),
                        row(b_uncond, jump_to(3, taken_target), Control::None),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(4),
                    offset: 28,
                    byte_count: 4,
                    instructions: vec![row(
                        ret,
                        None,
                        Control::Return {
                            psi_return_edge: EdgeId::new(1).unwrap(),
                        },
                    )],
                },
            ];
            FunctionFragment {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                byte_count: 32,
                bytes: Vec::new(),
                blocks,
            }
        };

        let mut live = [0u32; 64];
        live[3] = 1 << 1;
        live[4] = 1 << 1;
        let volatile = (1 << 1) | (1 << 9) | (1 << 10) | (1 << 11) | (1 << 12);

        // Negative: taken == join == 3 (self-loop on taken arm) must be rejected.
        let self_loop = make_fragment(3);
        let self_loop_edges = SuccessorGraph::from_edges(&[&[1], &[3, 2], &[3], &[3], &[]]);
        assert!(diamond(&self_loop, &self_loop_edges, 1, &live, 1 << 1, volatile, 0).is_none());

        // Positive control: distinct join block 4 is still accepted.
        let true_diamond = make_fragment(4);
        let diamond_edges = SuccessorGraph::from_edges(&[&[1], &[3, 2], &[4], &[4], &[]]);
        assert!(diamond(&true_diamond, &diamond_edges, 1, &live, 1 << 1, volatile, 0).is_some());
    }
}
