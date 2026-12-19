// Encodes bound `AlphaBootstrapV5` physical instructions into a raw byte tape
// with 64-bit little-endian absolute label fixups (see `bootstrap/alpha/SEMANTICS.md`).

use super::{AlphaRuntimeHelper, Instruction, Label, Register};
use semantic_vocabulary::{BlockId, MachineId};

// @Volatile: must match the seed loader's maximum raw tape size in
// `bootstrap/alpha/SEMANTICS.md`.
const MAX_TAPE_BYTES: usize = 16_777_212;
const FIRST_CONSTANT_POOL: u8 = 32;
const CONSTANT_POOL_COUNT: usize = 96; // R32..R127 are unused by selection, binding, and staging.

#[derive(Default)]
pub(crate) struct Tape {
    bytes: Vec<u8>,
    function_offsets: Vec<(MachineId, usize)>, // Sorted by `MachineId`; absolute byte offsets.
    block_offsets: Vec<((MachineId, BlockId), usize)>, // Sorted by `(MachineId, BlockId)`.
    local_offsets: Vec<((MachineId, usize), usize)>, // Sorted by `(MachineId, local_id)`.
    indirect_dispatch_offset: Option<usize>,   // Single shared indirect-call dispatch stub offset.
    indirect_dispatch_node_offsets: Vec<(usize, usize)>, // Sorted by binary-search node index.
    runtime_helper_offsets: Vec<(AlphaRuntimeHelper, usize)>, // Sorted by helper variant.
    runtime_helper_local_offsets: Vec<((AlphaRuntimeHelper, usize), usize)>, // Sorted by `(helper, local)`.
    fixups: Vec<(usize, Label)>, // `(byte_offset_of_u64_slot, target_label)` patched in `finish`.
}

fn insert_sorted_unique<K: Ord>(table: &mut Vec<(K, usize)>, key: K, offset: usize) -> bool {
    if let Some((last, _)) = table.last()
        && *last < key
    {
        table.push((key, offset));
        return true;
    }
    match table.binary_search_by(|(existing, _)| existing.cmp(&key)) {
        Ok(_) => false,
        Err(index) => {
            table.insert(index, (key, offset));
            true
        }
    }
}

fn lookup_sorted<K: Ord>(table: &[(K, usize)], key: &K) -> Option<usize> {
    table
        .binary_search_by(|(existing, _)| existing.cmp(key))
        .ok()
        .map(|index| table[index].1)
}

fn physical(register: Register) -> Result<u8, String> {
    match register {
        Register::Fixed(number) => Ok(number),
        Register::Value(value) => Err(format!(
            "unbound Alpha register {value:?} reached the encoder"
        )),
    }
}

impl Tape {
    fn define_label(&mut self, label: Label, offset: usize) -> bool {
        match label {
            Label::Function(machine) => {
                insert_sorted_unique(&mut self.function_offsets, machine, offset)
            }
            Label::Block(machine, block) => {
                insert_sorted_unique(&mut self.block_offsets, (machine, block), offset)
            }
            Label::Local(machine, local) => {
                insert_sorted_unique(&mut self.local_offsets, (machine, local), offset)
            }
            Label::IndirectDispatch => {
                if self.indirect_dispatch_offset.is_some() {
                    false
                } else {
                    self.indirect_dispatch_offset = Some(offset);
                    true
                }
            }
            Label::IndirectDispatchNode(node) => {
                insert_sorted_unique(&mut self.indirect_dispatch_node_offsets, node, offset)
            }
            Label::RuntimeHelper(helper) => {
                insert_sorted_unique(&mut self.runtime_helper_offsets, helper, offset)
            }
            Label::RuntimeHelperLocal(helper, local) => insert_sorted_unique(
                &mut self.runtime_helper_local_offsets,
                (helper, local),
                offset,
            ),
        }
    }

    fn resolve_label(&self, label: Label) -> Option<usize> {
        match label {
            Label::Function(machine) => lookup_sorted(&self.function_offsets, &machine),
            Label::Block(machine, block) => lookup_sorted(&self.block_offsets, &(machine, block)),
            Label::Local(machine, local) => lookup_sorted(&self.local_offsets, &(machine, local)),
            Label::IndirectDispatch => self.indirect_dispatch_offset,
            Label::IndirectDispatchNode(node) => {
                lookup_sorted(&self.indirect_dispatch_node_offsets, &node)
            }
            Label::RuntimeHelper(helper) => lookup_sorted(&self.runtime_helper_offsets, &helper),
            Label::RuntimeHelperLocal(helper, local) => {
                lookup_sorted(&self.runtime_helper_local_offsets, &(helper, local))
            }
        }
    }

    pub(crate) fn append(&mut self, instructions: &[Instruction]) -> Result<(), String> {
        for &instruction in instructions {
            match instruction {
                Instruction::Label(label) => {
                    if !self.define_label(label, self.bytes.len()) {
                        return Err(format!("duplicate Alpha label {label:?}"));
                    }
                }
                Instruction::Imm(number, bits) => {
                    self.bytes.extend([0x01, physical(number)?]);
                    self.bytes.extend(bits.to_le_bytes());
                }
                Instruction::Mov(destination, source) => {
                    self.bytes
                        .extend([0x02, physical(destination)?, physical(source)?]);
                }
                Instruction::Add(left, right) => {
                    self.bytes.extend([0x03, physical(left)?, physical(right)?])
                }
                Instruction::Sub(left, right) => {
                    self.bytes.extend([0x04, physical(left)?, physical(right)?])
                }
                Instruction::Mul(left, right) => {
                    self.bytes.extend([0x05, physical(left)?, physical(right)?])
                }
                Instruction::Div(left, right) => {
                    self.bytes.extend([0x06, physical(left)?, physical(right)?])
                }
                Instruction::Mod(left, right) => {
                    self.bytes.extend([0x07, physical(left)?, physical(right)?])
                }
                Instruction::LoadByte(left, right) => {
                    self.bytes.extend([0x08, physical(left)?, physical(right)?])
                }
                Instruction::StoreByte(left, right) => {
                    self.bytes.extend([0x09, physical(left)?, physical(right)?])
                }
                Instruction::Load(left, right) => {
                    self.bytes.extend([0x0a, physical(left)?, physical(right)?])
                }
                Instruction::Store(left, right) => {
                    self.bytes.extend([0x0b, physical(left)?, physical(right)?])
                }
                Instruction::Jump(label) => self.branch(&[0x0c], label),
                Instruction::JumpZero(condition, label) => {
                    self.branch(&[0x0d, physical(condition)?], label)
                }
                Instruction::JumpLess(left, right, label) => {
                    self.branch(&[0x0f, physical(left)?, physical(right)?], label)
                }
                Instruction::JumpEqual(left, right, label) => {
                    self.branch(&[0x10, physical(left)?, physical(right)?], label)
                }
                Instruction::Call(label) => self.branch(&[0x13], label),
                Instruction::Return => self.bytes.push(0x14),
                Instruction::Read(destination) => self.bytes.extend([0x11, physical(destination)?]),
                Instruction::Write(source) => self.bytes.extend([0x12, physical(source)?]),
                Instruction::Halt(number) => self.bytes.extend([0x00, physical(number)?]),
                Instruction::Trap => self.bytes.push(0xff),
                Instruction::EnterFrame
                | Instruction::LeaveFrame
                | Instruction::LocalAddress(_)
                | Instruction::IncomingStackAddress(_) => {
                    return Err(format!(
                        "unbound Alpha frame operation {instruction:?} reached the encoder"
                    ));
                }
            }
            if self.bytes.len() > MAX_TAPE_BYTES {
                return Err("Alpha tape exceeds the seed loader limit".into());
            }
        }
        Ok(())
    }

    fn branch(&mut self, header: &[u8], target: Label) {
        self.bytes.extend_from_slice(header);
        self.fixups.push((self.bytes.len(), target));
        self.bytes.extend([0; 8]);
    }

    /// Compact bound physical Alpha instructions using global constant-pool
    /// registers (`R2` for `WORD_BYTES = 8`, plus up to 96 hot 64-bit constants
    /// in `R32..R127`) and fallthrough jump elision. Returns `(startup_inits,
    /// compacted_code)` where `startup_inits` must execute once before entry.
    pub(crate) fn compact_code(code: Vec<Instruction>) -> (Vec<Instruction>, Vec<Instruction>) {
        // 1. Count immediate frequencies without hashing (sort + run-length count).
        let mut immediates: Vec<u64> = code
            .iter()
            .filter_map(|&instruction| match instruction {
                Instruction::Imm(_, bits) if bits != super::WORD_BYTES => Some(bits),
                _ => None,
            })
            .collect();
        immediates.sort_unstable();

        let mut ranked: Vec<(usize, u64)> = Vec::new();
        let mut scan = 0usize;
        while scan < immediates.len() {
            let bits = immediates[scan];
            let mut end = scan + 1;
            while end < immediates.len() && immediates[end] == bits {
                end += 1;
            }
            let count = end - scan;
            // Each startup `Imm` costs 10 bytes and each pooled use saves at least 7 bytes.
            if count >= 2 {
                ranked.push((count, bits));
            }
            scan = end;
        }
        // Deterministic ordering: highest frequency first, tie-break by value ascending.
        ranked.sort_unstable_by(|left, right| {
            right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1))
        });
        ranked.truncate(CONSTANT_POOL_COUNT);

        let mut startup = Vec::with_capacity(ranked.len());
        let mut pool: Vec<(u64, Register)> = Vec::with_capacity(ranked.len() + 1);
        pool.push((super::WORD_BYTES, super::STRIDE));
        for (slot, &(_, bits)) in ranked.iter().enumerate() {
            let register = Register::Fixed(FIRST_CONSTANT_POOL + slot as u8);
            startup.push(Instruction::Imm(register, bits));
            pool.push((bits, register));
        }
        pool.sort_unstable_by_key(|&(bits, _)| bits);

        let lookup_constant = |bits: u64| -> Option<Register> {
            pool.binary_search_by_key(&bits, |&(key, _)| key)
                .ok()
                .map(|index| pool[index].1)
        };

        let is_scratch =
            |register: Register| -> bool { matches!(register, Register::Fixed(3 | 4 | 5 | 8)) };

        let is_unconditionally_killed_by =
            |register: Register, next: Option<&Instruction>| -> bool {
                match next {
                    Some(&Instruction::Imm(destination, _)) => destination == register,
                    Some(&Instruction::Mov(destination, source)) => {
                        destination == register && source != register
                    }
                    Some(&Instruction::Load(destination, address))
                    | Some(&Instruction::LoadByte(destination, address)) => {
                        destination == register && address != register
                    }
                    Some(&Instruction::Return | &Instruction::Trap) => true,
                    Some(&Instruction::Halt(result)) => result != register,
                    Some(&Instruction::Call(Label::Function(_))) => true,
                    _ => false,
                }
            };

        // 2. Rewrite `Imm` via constant-pool registers (folding single-use straight-line
        //    scratch ops) and elide fallthrough jumps and self-moves.
        let mut compacted = Vec::with_capacity(code.len());
        let mut index = 0usize;
        while index < code.len() {
            let instruction = code[index];
            if let Instruction::Jump(target) = instruction {
                let mut lookahead = index + 1;
                let mut is_fallthrough = false;
                while let Some(&Instruction::Label(label)) = code.get(lookahead) {
                    if label == target {
                        is_fallthrough = true;
                        break;
                    }
                    lookahead += 1;
                }
                if is_fallthrough {
                    index += 1;
                    continue;
                }
            }
            if let Instruction::Mov(destination, source) = instruction
                && destination == source
            {
                index += 1;
                continue;
            }
            if let Instruction::Imm(destination, bits) = instruction
                && let Some(const_register) = lookup_constant(bits)
            {
                // Fold straight-line `Imm(scratch, K); Op(target, scratch)` when `scratch`
                // is immediately killed at `index + 2`. Never fold branches because the
                // taken path does not execute `index + 2`.
                if is_scratch(destination)
                    && is_unconditionally_killed_by(destination, code.get(index + 2))
                {
                    let folded = match code.get(index + 1).copied() {
                        Some(Instruction::Add(target, source))
                            if source == destination && target != destination =>
                        {
                            Some(Instruction::Add(target, const_register))
                        }
                        Some(Instruction::Sub(target, source))
                            if source == destination && target != destination =>
                        {
                            Some(Instruction::Sub(target, const_register))
                        }
                        Some(Instruction::Mul(target, source))
                            if source == destination && target != destination =>
                        {
                            Some(Instruction::Mul(target, const_register))
                        }
                        Some(Instruction::Div(target, source))
                            if source == destination && target != destination =>
                        {
                            Some(Instruction::Div(target, const_register))
                        }
                        Some(Instruction::Mod(target, source))
                            if source == destination && target != destination =>
                        {
                            Some(Instruction::Mod(target, const_register))
                        }
                        Some(Instruction::Mov(target, source))
                            if source == destination && target != destination =>
                        {
                            Some(Instruction::Mov(target, const_register))
                        }
                        Some(Instruction::Store(address, source))
                            if source == destination && address != destination =>
                        {
                            Some(Instruction::Store(address, const_register))
                        }
                        Some(Instruction::StoreByte(address, source))
                            if source == destination && address != destination =>
                        {
                            Some(Instruction::StoreByte(address, const_register))
                        }
                        _ => None,
                    };
                    if let Some(folded_instruction) = folded {
                        compacted.push(folded_instruction);
                        index += 2;
                        continue;
                    }
                }
                if destination != const_register {
                    compacted.push(Instruction::Mov(destination, const_register));
                }
                index += 1;
                continue;
            }
            compacted.push(instruction);
            index += 1;
        }
        (startup, compacted)
    }

    pub(crate) fn finish(mut self) -> Result<Vec<u8>, String> {
        for &(index, label) in &self.fixups {
            let offset = self
                .resolve_label(label)
                .ok_or_else(|| format!("unresolved Alpha label {label:?}"))?;
            self.bytes[index..index + 8].copy_from_slice(&(offset as u64).to_le_bytes());
        }
        Ok(self.bytes)
    }
}
