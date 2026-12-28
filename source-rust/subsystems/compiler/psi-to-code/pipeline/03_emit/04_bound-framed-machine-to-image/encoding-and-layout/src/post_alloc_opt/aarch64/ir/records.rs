//! Scalar replacement of local stack records in single-entry leaf loops.
//! Track word slices of each doubleword, keeping external memory transfers
//! ordered and full-width. Decline if any value would require a new spill.
use crate::post_alloc_opt::aarch64::decode::{
    MemAccess, MemLoc, PairRegClass, REG_SP, decode_aarch64, encode_ldp_stp, read_u32_le,
};
use crate::post_alloc_opt::aarch64::ramp::registers;
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use crate::post_alloc_opt::{ForeignSiteSet, has_instruction_boundary};
use machine_code::{
    FunctionFragment, FunctionFragmentBranchEvidence as Branch, FunctionTargetFrameLayout,
};
type Id = usize;
type Location = (usize, usize);
const ZERO: Id = 31;
#[derive(Clone, Copy)]
enum Op {
    Alu(u32, Id, Option<Id>),
    Load(Id, i64),
    Store(Id, i64, Id, Id),
}
struct Graph {
    general_registers: [Id; 32],
    vector_registers: [Option<[Id; 2]>; 32],
    slots: Vec<Option<(Id, bool)>>,
    operations: Vec<(Location, Op, Id)>,
    count: usize,
    location: Location,
}
impl Graph {
    fn emit(&mut self, operation: Op, value_count: usize) -> Id {
        let id = self.count;
        self.count += value_count;
        self.operations.push((self.location, operation, id));
        id
    }
    fn alu(&mut self, instruction_word: u32, first_operand: Id, second_operand: Option<Id>) -> Id {
        // Fuse XOR with extraction of an upper word. When a packed
        // value was just constructed, reuse its high half directly.
        if instruction_word == 0xca00_0000
            && let Some(right) = second_operand
        {
            for (other, value) in [(first_operand, right), (right, first_operand)] {
                if let Some((0xd360_fc00, source, None)) = self.def(value) {
                    return self.emit(Op::Alu(0xca40_8000, other, Some(source)), 1);
                }
            }
        }
        for &(_, operation, id) in &self.operations {
            if let Op::Alu(word, left, right) = operation
                && (word, left, right) == (instruction_word, first_operand, second_operand)
            {
                return id;
            }
        }
        self.emit(Op::Alu(instruction_word, first_operand, second_operand), 1)
    }
    fn write(&mut self, index: usize, id: Id) -> Option<()> {
        *self.slots.get_mut(index)? = Some((id, false));
        *self.slots.get_mut(index + 1)? = Some((id, true));
        Some(())
    }
    fn def(&self, id: Id) -> Option<(u32, Id, Option<Id>)> {
        self.operations
            .iter()
            .find_map(|&(_, operation, out)| match operation {
                Op::Alu(instruction_word, first_operand, second_operand) if id == out => {
                    Some((instruction_word, first_operand, second_operand))
                }
                Op::Alu(..) | Op::Load(..) | Op::Store(..) => None,
            })
    }
    fn narrow(&self, id: Id, budget: u8) -> bool {
        if budget == 0 {
            return false;
        }
        match self.def(id) {
            Some((instruction_word, _, None))
                if instruction_word & 0xffc0_0000 == 0xd340_0000
                    && ((instruction_word >> 10) & 63) < 32
                    && ((instruction_word >> 16) & 63) <= ((instruction_word >> 10) & 63) =>
            {
                true
            }
            Some((0xd360_fc00, _, None)) => true,
            Some((0xca40_8000, first_operand, Some(_))) => self.narrow(first_operand, budget - 1),
            Some((0xca00_0000 | 0xaa00_0000, first_operand, Some(second_operand))) => {
                self.narrow(first_operand, budget - 1) && self.narrow(second_operand, budget - 1)
            }
            _ => false,
        }
    }
    fn read32(&mut self, index: usize) -> Option<Id> {
        let (id, high) = (*self.slots.get(index)?)?;
        if !high
            && let Some((0xca40_8000, mask, Some(base))) = self.def(id)
            && let Some(packed) =
                self.operations
                    .iter()
                    .find_map(|&(_, operation, value)| match operation {
                        Op::Alu(0xca00_0000, first_operand, Some(second_operand))
                            if (first_operand, second_operand) == (base, mask) =>
                        {
                            Some(value)
                        }
                        Op::Alu(..) | Op::Load(..) | Op::Store(..) => None,
                    })
        {
            return Some(self.alu(0xd360_fc00, packed, None));
        }
        if !high && self.narrow(id, 4) {
            return Some(id);
        }
        Some(self.alu(if high { 0xd360_fc00 } else { 0xd340_7c00 }, id, None))
    }
    fn read(&mut self, index: usize) -> Option<Id> {
        let (first_id, is_high) = (*self.slots.get(index)?)?;
        let (second_id, upper) = (*self.slots.get(index + 1)?)?;
        if first_id == second_id && !is_high && upper {
            return Some(first_id);
        }
        let low_word = self.read32(index)?;
        let high_word = if upper {
            self.read32(index + 1)?
        } else {
            second_id
        };
        // Replacing the upper word by its XOR with a mask can use a
        // shifted XOR directly on the original doubleword.
        if let Some((0xd340_7c00, source, None)) = self.def(low_word)
            && let Some((0xca40_8000, mask_id, Some(base_id))) = self.def(high_word)
            && base_id == source
        {
            return Some(self.alu(0xca00_0000, source, Some(mask_id)));
        }
        Some(self.alu(0xaa00_8000, low_word, Some(high_word)))
    }
    fn vector(
        &mut self,
        load: bool,
        vector_register: usize,
        base_register: usize,
        byte_offset: i64,
    ) -> Option<()> {
        // Register 31 is SP in addressing forms but XZR in MOV.
        if base_register != 31 && self.general_registers[base_register] == ZERO {
            return None;
        }
        let index = usize::try_from(byte_offset).ok()? / 4;
        if load {
            let lanes = if base_register == 31 {
                [self.read(index)?, self.read(index + 2)?]
            } else {
                let id = self.emit(
                    Op::Load(self.general_registers[base_register], byte_offset),
                    2,
                );
                [id, id + 1]
            };
            self.vector_registers[vector_register] = Some(lanes);
        } else {
            let [low_word, high_word] = self.vector_registers[vector_register]?;
            if base_register == 31 {
                self.write(index, low_word)?;
                self.write(index + 2, high_word)?;
            } else {
                self.emit(
                    Op::Store(
                        self.general_registers[base_register],
                        byte_offset,
                        low_word,
                        high_word,
                    ),
                    0,
                );
            }
        }
        Some(())
    }
    fn step(&mut self, instruction_word: u32) -> Option<()> {
        let destination_register = (instruction_word & 31) as usize;
        let base_register = ((instruction_word >> 5) & 31) as usize;
        let source_register = ((instruction_word >> 16) & 31) as usize;
        let second_register = ((instruction_word >> 10) & 31) as usize;
        let word_offset = i64::from((instruction_word >> 10) & 4095);
        let load = instruction_word & 0x0040_0000 != 0;
        if instruction_word & 0xff80_0000 == 0x3d80_0000 {
            return self.vector(load, destination_register, base_register, word_offset * 16);
        } else if instruction_word & 0xff80_0000 == 0xad00_0000
            && instruction_word & 0x0020_0000 == 0
            && destination_register != second_register
        {
            let base = i64::from((instruction_word >> 15) & 63) * 16;
            self.vector(load, destination_register, base_register, base)?;
            return self.vector(load, second_register, base_register, base + 16);
        }
        if base_register == 31 {
            if instruction_word & 0xffc0_0000 == 0x2900_0000 && instruction_word & 0x0020_0000 == 0
            {
                let slot_index = ((instruction_word >> 15) & 63) as usize;
                *self.slots.get_mut(slot_index)? =
                    Some((self.general_registers[destination_register], false));
                *self.slots.get_mut(slot_index + 1)? =
                    Some((self.general_registers[second_register], false));
                return Some(());
            } else if instruction_word & 0xffc0_0000 == 0xf900_0000 {
                return self.write(
                    word_offset as usize * 2,
                    self.general_registers[destination_register],
                );
            }
        }
        if instruction_word & 0xffff_fc00 == 0x9e67_0000 {
            self.vector_registers[destination_register] =
                Some([self.general_registers[base_register], ZERO]);
            return Some(());
        } else if instruction_word & 0xffff_fc00 == 0x4e18_1c00 {
            self.vector_registers[destination_register].as_mut()?[1] =
                self.general_registers[base_register];
            return Some(());
        }
        if destination_register == 31 {
            return None;
        }
        let result = if instruction_word & 0xffff_fc00 == 0x9e66_0000 {
            self.vector_registers[base_register]?[0]
        } else if instruction_word & 0xffff_fc00 == 0x4e18_3c00 {
            self.vector_registers[base_register]?[1]
        } else if instruction_word & 0xffe0_ffe0 == 0xaa00_03e0 {
            self.general_registers[source_register]
        } else if instruction_word & 0xffc0_03e0 == 0xb940_03e0 {
            self.read32(word_offset as usize)?
        } else if instruction_word & 0xffc0_03e0 == 0xf940_03e0 {
            self.read(word_offset as usize * 2)?
        } else if instruction_word & 0xffc0_0000 == 0xd340_0000
            || (instruction_word & 0xffc0_0000 == 0x9100_0000
                && base_register != 31
                && self.general_registers[base_register] != ZERO)
        {
            if base_register == destination_register {
                self.emit(
                    Op::Alu(
                        instruction_word & !1023,
                        self.general_registers[base_register],
                        None,
                    ),
                    1,
                )
            } else {
                self.alu(
                    instruction_word & !1023,
                    self.general_registers[base_register],
                    None,
                )
            }
        } else if matches!(
            instruction_word & 0xff20_0000,
            0x8b00_0000 | 0xcb00_0000 | 0xca00_0000 | 0xaa00_0000
        ) {
            let opcode = instruction_word & !0x001f_03ff;
            if opcode == 0xcb00_0000
                && let Some((add, value, None)) = self.def(self.general_registers[source_register])
                && add & 0xffc0_0000 == 0x9100_0000
                && let Some((0xd340_7c00, wide, None)) = self.def(value)
                && self.general_registers[base_register] != ZERO
            {
                let diff = self.alu(
                    0xcb20_4000,
                    self.general_registers[base_register],
                    Some(wide),
                );
                self.alu(add | 0x4000_0000, diff, None)
            } else {
                self.alu(
                    opcode,
                    self.general_registers[base_register],
                    Some(self.general_registers[source_register]),
                )
            }
        } else {
            return None;
        };
        self.general_registers[destination_register] = result;
        Some(())
    }

    fn allocate(&self, mut free: u32, live: u32) -> Option<Vec<(Location, u32)>> {
        // Pin loop-carried outputs and assign dead volatile registers to
        // temporaries. Inputs cannot be clobbered before their last use.
        let mut last = vec![None; self.count];
        let mut pinned = vec![None; self.count];
        let mut register = vec![31u32; self.count];
        for register_index in 0..31 {
            register[register_index] = register_index as u32;
            if live & (1 << register_index) != 0 {
                let id = self.general_registers[register_index];
                if id != register_index
                    && (id < 32 || pinned[id].replace(register_index as u32).is_some())
                {
                    return None;
                }
                last[id] = Some(self.operations.len());
                free &= !(1 << register_index);
            }
        }
        for (operation_index, &(_, operation, id)) in self.operations.iter().enumerate().rev() {
            let mut use_id = |value_id: usize| {
                last[value_id].get_or_insert(operation_index);
            };
            match operation {
                Op::Load(base, _) => use_id(base),
                Op::Store(base, _, first_operand, second_operand) => {
                    use_id(base);
                    use_id(first_operand);
                    use_id(second_operand)
                }
                Op::Alu(_, first_operand, second_operand) => {
                    if last[id].is_some() {
                        last[first_operand].get_or_insert(operation_index);
                        if let Some(other_id) = second_operand {
                            last[other_id].get_or_insert(operation_index);
                        }
                    }
                }
            }
        }
        let mut out = Vec::new();
        for (operation_index, &(location, operation, id)) in self.operations.iter().enumerate() {
            let mut release = |value_id: usize| {
                if value_id >= 32
                    && last[value_id] == Some(operation_index)
                    && register[value_id] < 31
                {
                    free |= 1 << register[value_id]
                }
            };
            match operation {
                Op::Load(base, _) => release(base),
                Op::Store(base, _, first_operand, second_operand) => {
                    release(base);
                    release(first_operand);
                    release(second_operand)
                }
                Op::Alu(_, first_operand, second_operand) => {
                    if last[id].is_none() {
                        continue;
                    }
                    release(first_operand);
                    if let Some(other_id) = second_operand {
                        release(other_id)
                    }
                }
            }
            let mut take = |id: usize| -> Option<u32> {
                if let Some(pinned_register) = pinned[id] {
                    if last[pinned_register as usize].is_some_and(|end| end > operation_index) {
                        return None;
                    }
                    return Some(pinned_register);
                }
                if last[id].is_none() {
                    return Some(31);
                }
                if free == 0 {
                    return None;
                }
                let allocated_register = free.trailing_zeros();
                free &= free - 1;
                Some(allocated_register)
            };
            let instruction_word = match operation {
                Op::Alu(opcode_word, first_operand, second_operand) => {
                    register[id] = take(id)?;
                    opcode_word
                        | register[id]
                        | (register[first_operand] << 5)
                        | second_operand.map_or(0, |other_id| register[other_id] << 16)
                }
                Op::Load(base, byte_offset) => {
                    register[id] = take(id)?;
                    register[id + 1] = take(id + 1)?;
                    encode_ldp_stp(
                        true,
                        PairRegClass::X,
                        register[id],
                        register[id + 1],
                        register[base],
                        byte_offset,
                    )?
                }
                Op::Store(base, byte_offset, first_operand, second_operand) => encode_ldp_stp(
                    false,
                    PairRegClass::X,
                    register[first_operand],
                    register[second_operand],
                    register[base],
                    byte_offset,
                )?,
            };
            out.push((location, instruction_word));
        }
        // Pull independent additions off the dependency chain of a
        // shifted add. Only commute through an independent instruction.
        for operation_index in 0..out.len().saturating_sub(2) {
            let instruction_word = out[operation_index].1;
            if instruction_word & 0xffc0_0000 != 0x8b40_0000 {
                continue;
            }
            let temporary_register = instruction_word & 31;
            let first_source = (instruction_word >> 5) & 31;
            let second_source = (instruction_word >> 16) & 31;
            for follow_index in operation_index + 1..=(operation_index + 2).min(out.len() - 1) {
                let add = out[follow_index].1;
                let destination_register = add & 31;
                if add
                    == 0x8b00_0000
                        | (temporary_register << 16)
                        | (destination_register << 5)
                        | destination_register
                    && destination_register != temporary_register
                    && destination_register != 31
                    && second_source != destination_register
                    && out[operation_index + 1..follow_index]
                        .iter()
                        .all(|&(_, candidate_word)| {
                            let decoded = decode_aarch64(candidate_word);
                            !decoded.is_barrier
                                && (decoded.reads | decoded.writes)
                                    & ((1 << temporary_register) | (1 << destination_register))
                                    == 0
                                && decoded.writes & (1 << second_source) == 0
                        })
                    && out[follow_index + 1..]
                        .iter()
                        .find_map(|&(_, candidate_word)| {
                            let decoded = decode_aarch64(candidate_word);
                            if decoded.is_barrier || decoded.reads & (1 << temporary_register) != 0
                            {
                                Some(false)
                            } else if decoded.writes & (1 << temporary_register) != 0 {
                                Some(true)
                            } else {
                                None
                            }
                        })
                        == Some(true)
                {
                    out[operation_index].1 = 0x8b00_0000
                        | (first_source << 16)
                        | (destination_register << 5)
                        | destination_register;
                    out[follow_index].1 = (instruction_word & !1023)
                        | (destination_register << 5)
                        | destination_register;
                    break;
                }
            }
        }
        Some(out)
    }
}

pub(in crate::post_alloc_opt) fn lower(
    fragment: &mut FunctionFragment,
    edges: &SuccessorGraph,
    frame: &FunctionTargetFrameLayout,
    gprs: u32,
    vectors: u32,
    writable_gprs: u32,
) -> Option<()> {
    if frame.machine != fragment.machine
        || frame.contains_call
        || frame.frame_size_bytes > 4096
        || frame.red_zone_resident_bytes != 0
        || !frame.stable_address_loans.is_empty()
        || !frame.callee_save_slots.is_empty()
    {
        return None;
    }
    // The only entry is a straight-line preheader. Tag copies of
    // enregistered stack values so a backedge cannot supply a stale copy.
    let mut tags: [usize; 32] = std::array::from_fn(|register_index| register_index);
    let mut next = 32;
    let sites = ForeignSiteSet::default();
    let mut seeds = Vec::new();
    let mut header_block = 0;
    while let &[to] = edges.of(header_block) {
        if to as usize != header_block + 1
            || !matches!(
                fragment.blocks[header_block]
                    .instructions
                    .last()?
                    .branch
                    .as_deref(),
                Some(Branch::Jump(_))
            )
        {
            return None;
        }
        for row in &fragment.blocks[header_block].instructions {
            if row.branch.is_some() {
                if !row.bytes.is_empty()
                    || row.internal_machine_fixup.is_some()
                    || row.normalized_foreign_call_fixup.is_some()
                    || row.image_address_fixup.is_some()
                {
                    return None;
                }
                continue;
            }
            if has_instruction_boundary(row, &sites) {
                return None;
            }
            if row.bytes.is_empty() {
                continue;
            }
            let instruction_word = read_u32_le(&row.bytes)?;
            let decoded = decode_aarch64(instruction_word);
            if decoded.is_barrier || decoded.writes & REG_SP != 0 {
                return None;
            }
            if decoded.reads & REG_SP != 0 {
                if instruction_word & 0xffc0_03e0 != 0xf900_03e0 || instruction_word & 31 == 31 {
                    return None;
                }
                seeds.push((
                    ((instruction_word >> 10) & 4095) as usize * 2,
                    tags[(instruction_word & 31) as usize],
                ));
            }
            if instruction_word & 0xffe0_ffe0 == 0xaa00_03e0 && instruction_word & 31 != 31 {
                tags[(instruction_word & 31) as usize] =
                    tags[((instruction_word >> 16) & 31) as usize]
            } else {
                for (register_index, tag) in tags.iter_mut().enumerate() {
                    if decoded.writes & (1 << register_index) != 0 {
                        *tag = next;
                        next += 1
                    }
                }
            }
        }
        header_block += 1;
    }
    let &[exit, first] = edges.of(header_block) else {
        return None;
    };
    let (cmp, cond) =
        crate::post_alloc_opt::aarch64::control::guard(&fragment.blocks[header_block])?;
    if fragment.blocks[header_block].instructions.len() != 2 || !edges.of(exit as usize).is_empty()
    {
        return None;
    }
    let mut live = decode_aarch64(cmp).reads;
    for row in &fragment.blocks[exit as usize].instructions {
        if matches!(
            row.control,
            machine_code::FunctionFragmentControlProvenance::Return { .. }
        ) {
            if read_u32_le(&row.bytes) != Some(0xd65f_03c0)
                || row.internal_machine_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || row.image_address_fixup.is_some()
            {
                return None;
            }
            continue;
        }
        if has_instruction_boundary(row, &sites) {
            return None;
        }
        if row.bytes.is_empty() {
            continue;
        }
        let (reads, writes) = registers(read_u32_le(&row.bytes)?)?;
        if (reads | writes) & REG_SP != 0 {
            return None;
        }
        live |= reads;
    }
    let protected = live as u32 | !gprs | !writable_gprs;
    let mut path = Vec::new();
    let mut block_index = first as usize;
    let mut defined = 0u128;
    let mut code = Vec::new();
    while block_index != header_block {
        if block_index < header_block || block_index == exit as usize || path.contains(&block_index)
        {
            return None;
        }
        path.push(block_index);
        let block = &fragment.blocks[block_index];
        if !matches!(
            block.instructions.last()?.branch.as_deref(),
            Some(Branch::Jump(_))
        ) {
            return None;
        }
        for (row_index, row) in block.instructions.iter().enumerate() {
            if row.branch.is_some() {
                if row_index + 1 != block.instructions.len()
                    || row.internal_machine_fixup.is_some()
                    || row.normalized_foreign_call_fixup.is_some()
                    || row.image_address_fixup.is_some()
                {
                    return None;
                }
                continue;
            }
            if has_instruction_boundary(row, &sites) || row.bytes.len() % 4 != 0 {
                return None;
            }
            for &bytes in row.bytes.as_chunks::<4>().0 {
                let instruction_word = u32::from_le_bytes(bytes);
                let (reads, writes) = registers(instruction_word)?;
                if writes & REG_SP != 0 {
                    return None;
                }
                live |= reads & !defined;
                defined |= writes;
                code.push(((block_index, row_index), instruction_word));
            }
        }
        let &[to] = edges.of(block_index) else {
            return None;
        };
        block_index = to as usize;
    }
    if code.len() > 128
        || !code
            .iter()
            .any(|&(_, instruction_word)| instruction_word & 0xffc0_03e0 == 0x3d80_03e0)
        || (defined >> 32) as u32 & (!vectors | (live >> 32) as u32) != 0
    {
        return None;
    }
    let mut live = live as u32 | !gprs;
    let mut graph = Graph {
        general_registers: std::array::from_fn(|register_index| register_index),
        vector_registers: [None; 32],
        slots: vec![None; frame.frame_size_bytes as usize / 4],
        operations: vec![],
        count: 32,
        location: (0, 0),
    };
    for (slot_index, tag) in seeds {
        let register_index =
            (0..31).find(|&register| tags[register] == tag && defined & (1 << register) == 0)?;
        // Only seed an immutable stack word.
        for &(_, instruction_word) in &code {
            if let MemAccess::Store(MemLoc::BaseOffset {
                base: 31,
                offset,
                size,
            })
            | MemAccess::ReadModifyWrite(MemLoc::BaseOffset {
                base: 31,
                offset,
                size,
            }) = decode_aarch64(instruction_word).mem
                && offset < slot_index as i64 * 4 + 8
                && offset + i64::from(size) > slot_index as i64 * 4
            {
                return None;
            }
        }
        live |= 1 << register_index;
        graph.write(slot_index, register_index)?;
    }
    for &(location, instruction_word) in &code {
        graph.location = location;
        graph.step(instruction_word)?;
    }
    // An invariant immediate add with no other use of its input may
    // occupy the input register once, before the loop guard.
    let mut setup = Vec::new();
    if header_block > 0
        && fragment.blocks[header_block - 1]
            .instructions
            .iter()
            .any(|row| row.branch.is_none() && !row.bytes.is_empty())
    {
        for register_index in 0..31 {
            if (protected | defined as u32) & (1 << register_index) != 0 {
                continue;
            }
            let mut uses = graph
                .operations
                .iter()
                .filter(|&&(_, operation, _)| match operation {
                    Op::Alu(_, first_operand, second_operand) => {
                        first_operand == register_index || second_operand == Some(register_index)
                    }
                    Op::Load(base, _) => base == register_index,
                    Op::Store(base, _, first_operand, second_operand) => {
                        [base, first_operand, second_operand].contains(&register_index)
                    }
                });
            if let Some(&(_, Op::Alu(instruction_word, _, None), id)) = uses.next()
                && instruction_word & 0xffc0_0000 == 0x9100_0000
                && uses.next().is_none()
                && !graph.general_registers.contains(&id)
            {
                setup.push(
                    instruction_word | ((register_index as u32) << 5) | register_index as u32,
                );
                for (_, operation, _) in &mut graph.operations {
                    let substitute = |value_id: &mut usize| {
                        if *value_id == id {
                            *value_id = register_index
                        }
                    };
                    match operation {
                        Op::Alu(_, first_operand, second_operand) => {
                            substitute(first_operand);
                            if let Some(other_id) = second_operand {
                                substitute(other_id)
                            }
                        }
                        Op::Load(base, _) => substitute(base),
                        Op::Store(base, _, first_operand, second_operand) => {
                            substitute(base);
                            substitute(first_operand);
                            substitute(second_operand)
                        }
                    }
                }
            }
        }
    }
    let mut result = graph.allocate(gprs & writable_gprs, live)?;
    if result.len() >= code.len() {
        return None;
    }
    if header_block > 0
        && cond.predicate
            == machine_code::FunctionFragmentConditionalBranchPredicate::U64GreaterOrEqualV1
        && let Some(slot) = fragment.blocks[header_block - 1]
            .instructions
            .iter_mut()
            .rev()
            .find(|row| row.branch.is_none() && !row.bytes.is_empty())
    {
        if let Some(init) = advance(&mut result, cmp, live, protected) {
            setup.extend(init)
        }
        slot.bytes
            .extend(setup.into_iter().flat_map(u32::to_le_bytes));
    } else if !setup.is_empty() {
        return None;
    }
    for ((block_index, row_index), _) in code {
        fragment.blocks[block_index].instructions[row_index]
            .bytes
            .clear()
    }
    for ((block_index, row_index), instruction_word) in result {
        fragment.blocks[block_index].instructions[row_index]
            .bytes
            .extend_from_slice(&instruction_word.to_le_bytes())
    }
    Some(())
}

// Recognize paired affine addresses A[i] and A[(i+1) mod N]. The loop
// guard establishes i < N even for nonzero initial indices. Maintain the
// first address by induction, selecting the base at the wrap point.
fn advance(
    out: &mut Vec<(Location, u32)>,
    cmp: u32,
    live: u32,
    protected: u32,
) -> Option<Vec<u32>> {
    if cmp & 0xffc0_001f != 0xf100_001f {
        return None;
    }
    let limit = (cmp >> 10) & 4095;
    let index = (cmp >> 5) & 31;
    if !limit.is_power_of_two() || limit < 2 || index == 31 {
        return None;
    }
    let &[
        (_, inc),
        (_, mask),
        (_, scale),
        (_, addr),
        (_, next_scale),
        (_, next_addr),
        ..,
    ] = out.as_slice()
    else {
        return None;
    };
    let base = (addr >> 5) & 31;
    let pointer = addr & 31;
    let temporary = inc & 31;
    if live & (1 << index) == 0
        || base == 31
        || base == index
        || temporary == pointer
        || live & ((1 << temporary) | (1 << pointer)) != 0
        || [pointer, temporary].contains(&base)
    {
        return None;
    }
    let mul = (scale >> 10) & 63;
    let shift = (addr >> 10) & 63;
    if mul > 11 || shift > 11 {
        return None;
    }
    let stride = (1 + (1 << mul)) << shift;
    if stride > 4095 {
        return None;
    }
    let scale_op = |register, destination| {
        0x8b00_0000u32 | (register << 16) | (mul << 10) | (register << 5) | destination
    };
    let address =
        |register| 0x8b00_0000u32 | (register << 16) | (shift << 10) | (base << 5) | register;
    if inc != 0x9100_0400 | (index << 5) | temporary
        || mask != 0xd340_0000 | ((limit.trailing_zeros() - 1) << 10) | (temporary << 5) | temporary
        || scale != scale_op(index, pointer)
        || addr != address(pointer)
        || next_scale != scale_op(temporary, temporary)
        || next_addr != address(temporary)
    {
        return None;
    }
    if out.last()?.1 != 0x9100_0400 | (index << 5) | index {
        return None;
    }
    for &(_, instruction_word) in &out[6..out.len() - 1] {
        let decoded = decode_aarch64(instruction_word);
        if instruction_word & 0xffe0_fc00 == 0xcb20_4000
            && ![pointer, base, index].contains(&(instruction_word & 31))
        {
            continue;
        }
        if decoded.is_barrier || decoded.writes & ((1 << pointer) | (1 << base) | (1 << index)) != 0
        {
            return None;
        }
    }
    out[0].1 = 0xf100_001f | ((limit - 1) << 10) | (index << 5);
    out[1].1 = 0x9100_0000 | (stride << 10) | (pointer << 5) | temporary;
    out[2].1 = 0x9a80_3000 | (base << 16) | (temporary << 5) | temporary;
    out.drain(3..6);
    out.push((
        out.last()?.0,
        0x9100_0000 | (stride << 10) | (pointer << 5) | pointer,
    ));
    let mut setup = vec![scale, addr];
    if protected & (1 << base) == 0
        && let Some(rebased) = bias(out, pointer, temporary, base, stride)
    {
        setup.push(rebased)
    }

    Some(setup)
}

// When the wrapping base is otherwise dead, bias it down one stride.
// The next record's loads can then use constant displacements directly.
fn bias(
    out: &mut Vec<(Location, u32)>,
    pointer: u32,
    temporary: u32,
    base: u32,
    stride: u32,
) -> Option<u32> {
    use crate::post_alloc_opt::aarch64::decode::match_signed_offset_pair_op;
    let mut patches = Vec::new();
    let mut active = true;
    for (instruction_index, &(_, instruction_word)) in out.iter().enumerate().skip(3) {
        if instruction_word & 0xffe0_fc00 == 0xcb20_4000 {
            if [
                instruction_word & 31,
                (instruction_word >> 5) & 31,
                (instruction_word >> 16) & 31,
            ]
            .contains(&base)
                || active
            {
                return None;
            }
            continue;
        }
        let decoded = decode_aarch64(instruction_word);
        if decoded.is_barrier || (decoded.writes | decoded.reads) & (1 << base) != 0 {
            return None;
        }
        if !active {
            continue;
        }
        if decoded.reads & (1 << temporary) != 0 {
            let memory_access = match_signed_offset_pair_op(instruction_word)?;
            if !memory_access.is_load
                || memory_access.class != PairRegClass::X
                || memory_access.rn != temporary
            {
                return None;
            }
            patches.push((
                instruction_index,
                encode_ldp_stp(
                    true,
                    PairRegClass::X,
                    memory_access.rt1,
                    memory_access.rt2,
                    temporary,
                    memory_access.offset + i64::from(stride),
                )?,
            ))
        }
        active = decoded.writes & (1 << temporary) == 0;
    }
    if active || patches.is_empty() {
        return None;
    }
    for (instruction_index, instruction_word) in patches {
        out[instruction_index].1 = instruction_word
    }
    out[2].1 = 0x9a80_3000 | (base << 16) | (pointer << 5) | temporary;
    out.remove(1);
    Some(0xd100_0000 | (stride << 10) | (base << 5) | base)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn preserve_overlapping_word_writes() {
        let mut graph = Graph {
            general_registers: std::array::from_fn(|register_index| register_index),
            vector_registers: [None; 32],
            slots: vec![None; 4],
            operations: vec![],
            count: 32,
            location: (0, 0),
        };
        assert_eq!(graph.read(0), None);
        graph.write(0, 1).unwrap();
        assert_eq!(graph.read(0), Some(1));
        graph.write(1, 2).unwrap();
        let packed = graph.read(0).unwrap();
        let (operation, low_word, high_word) = graph.def(packed).unwrap();
        assert_eq!((operation, high_word), (0xaa00_8000, Some(2)));
        assert_eq!(graph.def(low_word), Some((0xd340_7c00, 1, None)));
        assert_eq!(graph.read(1), Some(2));
        assert_eq!(graph.read(2), None);
        assert!(graph.vector(true, 0, 31, 0).is_none());
    }

    #[test]
    fn induction_requires_matching_mask_and_dead_temps() {
        let original: Vec<_> = [
            0x91000401, 0xd3401c21, 0x8b000402, 0x8b021062, 0x8b010421, 0x8b011061, 0x91000400,
        ]
        .into_iter()
        .map(|instruction_word| ((0, 0), instruction_word))
        .collect();
        let cmp = 0xf104001f;
        assert!(advance(&mut original.clone(), cmp, 1, 8).is_some());
        assert!(advance(&mut original.clone(), cmp, 3, 8).is_none());
        assert!(advance(&mut original.clone(), cmp, 5, 8).is_none());
        assert!(advance(&mut original.clone(), 0xf102001f, 1, 8).is_none());
        assert!(advance(&mut original.clone(), cmp + 1024, 1, 8).is_none());
    }

    #[test]
    fn lower_rejects_loop_body_fixup_or_misaligned_bytes_and_accepts_clean_loop() {
        use crate::post_alloc_opt::tests::make_row;
        use machine_code::{
            FrameUnwindPlan, FunctionFragmentBlockSpan, FunctionFragmentConditionalBranchEvidence,
            FunctionFragmentConditionalBranchPredicate, FunctionFragmentControlProvenance,
            FunctionFragmentImageAddressFixup, ImageAddressFields, OutgoingAbiFrameArea,
            ResolvedJumpEvidence, ReturnAddressFrameCustody, StackProbePlan,
        };
        use register_model::RegisterViewId;
        use selected_instructions::{
            MachineEncodedEffects, SelectedBlockId, SelectedImageAddressReference,
        };
        use semantic_vocabulary::{EdgeId, MachineId};

        let empty_effects = || MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());

        let build_loop = |attach_fixup: bool, add_trailing_byte: bool| {
            let mut next_inst = 0u32;
            let mut row = |bytes: Vec<u8>,
                           branch: Option<Branch>,
                           control: FunctionFragmentControlProvenance| {
                let mut r = make_row(next_inst, 0, bytes, control);
                r.branch = branch.map(std::sync::Arc::new);
                next_inst += 1;
                r
            };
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
                    predicate: FunctionFragmentConditionalBranchPredicate::U64GreaterOrEqualV1,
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
            // b[0]: preheader (elided fallthrough jump to b[1])
            // b[1]: CMP X0, #16; B.HS b[3]
            // b[2]: LDR Q0, [X1, #0]; STR Q0, [SP, #0]; LDR X2, [SP, #0];
            //       ADD X3, X2, #1; STR X3, [SP, #0]; LDR Q0, [SP, #0]; STR Q0, [X1, #0];
            //       ADD X0, X0, #1; B b[1]
            // b[3]: RET
            let cmp = 0xf100_401fu32.to_le_bytes().to_vec(); // CMP X0, #16
            let b_hs = 0x5400_0002u32.to_le_bytes().to_vec(); // B.HS
            let ldr_q0_x1 = 0x3dc0_0020u32.to_le_bytes().to_vec(); // LDR Q0, [X1, #0]
            let str_q0_sp = 0x3d80_03e0u32.to_le_bytes().to_vec(); // STR Q0, [SP, #0]
            let ldr_x2_sp = 0xf940_03e2u32.to_le_bytes().to_vec(); // LDR X2, [SP, #0]
            let mut add_x3 = 0x9100_0443u32.to_le_bytes().to_vec(); // ADD X3, X2, #1
            if add_trailing_byte {
                add_x3.push(0x00);
            }
            let str_x3_sp = 0xf900_03e3u32.to_le_bytes().to_vec(); // STR X3, [SP, #0]
            let ldr_q0_sp = 0x3dc0_03e0u32.to_le_bytes().to_vec(); // LDR Q0, [SP, #0]
            let str_q0_x1 = 0x3d80_0020u32.to_le_bytes().to_vec(); // STR Q0, [X1, #0]
            let add_x0 = 0x9100_0400u32.to_le_bytes().to_vec(); // ADD X0, X0, #1
            let b_loop = 0x1400_0000u32.to_le_bytes().to_vec();
            let ret = 0xd65f_03c0u32.to_le_bytes().to_vec();

            let mut add_x3_row = row(add_x3, None, FunctionFragmentControlProvenance::None);
            if attach_fixup {
                add_x3_row.image_address_fixup =
                    Some(std::sync::Arc::new(FunctionFragmentImageAddressFixup {
                        reference: SelectedImageAddressReference::RetainedEntryStorageStart,
                        fields: ImageAddressFields::Aarch64PageAddress {
                            page_patch_offset: 0,
                            page_offset_patch_offset: 0,
                        },
                    }));
            }

            let blocks = vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count: 0,
                    instructions: vec![row(
                        Vec::new(),
                        jump_to(0, 1),
                        FunctionFragmentControlProvenance::None,
                    )],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: 0,
                    byte_count: 8,
                    instructions: vec![
                        row(cmp, None, FunctionFragmentControlProvenance::None),
                        row(b_hs, cond, FunctionFragmentControlProvenance::None),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(2),
                    offset: 8,
                    byte_count: 36,
                    instructions: vec![
                        row(ldr_q0_x1, None, FunctionFragmentControlProvenance::None),
                        row(str_q0_sp, None, FunctionFragmentControlProvenance::None),
                        row(ldr_x2_sp, None, FunctionFragmentControlProvenance::None),
                        add_x3_row,
                        row(str_x3_sp, None, FunctionFragmentControlProvenance::None),
                        row(ldr_q0_sp, None, FunctionFragmentControlProvenance::None),
                        row(str_q0_x1, None, FunctionFragmentControlProvenance::None),
                        row(add_x0, None, FunctionFragmentControlProvenance::None),
                        row(
                            b_loop,
                            jump_to(2, 1),
                            FunctionFragmentControlProvenance::None,
                        ),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(3),
                    offset: 44,
                    byte_count: 4,
                    instructions: vec![row(
                        ret,
                        None,
                        FunctionFragmentControlProvenance::Return {
                            psi_return_edge: EdgeId::new(1).unwrap(),
                        },
                    )],
                },
            ];
            FunctionFragment {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                byte_count: 48,
                bytes: Vec::new(),
                blocks,
            }
        };

        let frame = FunctionTargetFrameLayout {
            machine: MachineId::new(1).unwrap(),
            contains_call: false,
            stack_pointer: RegisterViewId(0),
            pre_call_stack_alignment: 16,
            frame_size_bytes: 32,
            abi_stack_alignment_bytes: 16,
            red_zone_resident_bytes: 0,
            outgoing_abi_area: OutgoingAbiFrameArea {
                byte_size: 0,
                shadow_bytes: 0,
            },
            local_storage_slots: Vec::new(),
            stable_address_loans: Vec::new(),
            allocated_facts: Default::default(),
            callee_save_slots: Vec::new(),
            return_address: ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: 32,
                size_bytes: 8,
            },
            stack_probe: StackProbePlan {
                interval_bytes: 4096,
                touches: 0,
            },
            unwind: FrameUnwindPlan {
                restores: Vec::new(),
                released_bytes: 32,
                return_address: ReturnAddressFrameCustody::CallerActivationStack {
                    post_prologue_offset_bytes: 32,
                    size_bytes: 8,
                },
            },
            use_vex_xmm_saves: false,
        };
        let edges = SuccessorGraph::from_edges(&[&[1], &[3, 2], &[1], &[]]);
        let gprs = 0x0000_ffff;
        let vectors = 0x0000_00ff;

        // Positive control: clean local-record loop lowers successfully.
        let mut clean = build_loop(false, false);
        assert!(lower(&mut clean, &edges, &frame, gprs, vectors, gprs).is_some());

        // Negative: image_address_fixup on a loop-body instruction must block lowering.
        let mut with_fixup = build_loop(true, false);
        assert!(lower(&mut with_fixup, &edges, &frame, gprs, vectors, gprs).is_none());

        // Negative: non-4-byte-aligned instruction bytes must block lowering.
        let mut misaligned = build_loop(false, true);
        assert!(lower(&mut misaligned, &edges, &frame, gprs, vectors, gprs).is_none());
    }
}
