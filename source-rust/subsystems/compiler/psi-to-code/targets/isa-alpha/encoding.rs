// Encodes bound `AlphaBootstrapV5` physical instructions into a raw byte tape
// with 64-bit little-endian absolute label fixups (see `bootstrap/alpha/SEMANTICS.md`).

use super::{AlphaRuntimeHelper, Instruction, Label, Register};
use semantic_vocabulary::{BlockId, MachineId};

// Streaming AlphaBootstrapV6 seeds load raw tapes directly into `[0 .. sp)`
// (`sp = 0x1000_0000` = 256 MiB); reserve the upper 128 MiB for the descending
// return stack, matching Gamma's Alpha code budget.
const MAX_TAPE_BYTES: usize = 134_217_728;
const FIRST_CONSTANT_POOL: u8 = 32; // Dynamic constant pool uses any unused register in R32..=R255.

#[derive(Default)]
pub(crate) struct Tape {
    bytes: Vec<u8>,
    literals: Vec<u8>,
    literal_fixups: Vec<(usize, usize)>, // Immediate slot and byte offset in the literal suffix.
    function_offsets: Vec<(MachineId, usize)>, // Sorted by `MachineId`; absolute byte offsets.
    block_offsets: Vec<((MachineId, BlockId), usize)>, // Sorted by `(MachineId, BlockId)`.
    local_offsets: Vec<((MachineId, usize), usize)>, // Sorted by `(MachineId, local_id)`.
    indirect_dispatch_offset: Option<usize>, // Single shared indirect-call dispatch stub offset.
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
                Instruction::LiteralAddress(number) => {
                    self.bytes.extend([0x01, physical(number)?]);
                    self.literal_fixups
                        .push((self.bytes.len(), self.literals.len()));
                    self.bytes.extend([0; 8]);
                }
                Instruction::LiteralBytes { bytes, used } => {
                    self.literals.extend_from_slice(
                        bytes
                            .get(..usize::from(used))
                            .ok_or("invalid Alpha literal chunk")?,
                    );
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
            if self.bytes.len() + self.literals.len() > MAX_TAPE_BYTES {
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

    /// Compact bound physical Alpha instructions with two sound passes:
    /// 1. Pre-pooling straight-line peepholes: fallthrough jump and self-move
    ///    elision, parallel-copy staging resolution (`R128..`), frame-address
    ///    static offset folding (`Imm(r, d); Add(r, R1)` + `±8`/dead offset),
    ///    `R3`/`R8` frame-address reuse and `±STRIDE` stepping, and dead-scratch
    ///    destination forwarding.
    /// 2. Dynamic unused-register constant pooling across `R32..R255` (plus
    ///    `R2` for `WORD_BYTES = 8`) with bounded basic-block deadness folding
    ///    of `Imm(scratch, K); Op(target, scratch)`.
    ///
    /// Returns `(startup_inits, compacted_code)` where `startup_inits` must
    /// execute once before program entry.
    pub(crate) fn compact_code(code: Vec<Instruction>) -> (Vec<Instruction>, Vec<Instruction>) {
        let pass1 = Self::peephole_pass(code);

        // 1. Find every unused physical register in `R32..=R255` after Pass 1.
        let mut used_registers = [false; 256];
        for &instruction in &pass1 {
            mark_used_registers(instruction, &mut used_registers);
        }
        let mut available_pool_registers: Vec<u8> = Vec::new();
        for number in FIRST_CONSTANT_POOL..=u8::MAX {
            if !used_registers[usize::from(number)] {
                available_pool_registers.push(number);
            }
        }

        // 2. Count immediate frequencies without hashing (sort + run-length count).
        let mut immediates: Vec<u64> = Vec::new();
        for &instruction in &pass1 {
            if let Instruction::Imm(_, bits) = instruction
                && bits != super::WORD_BYTES
            {
                immediates.push(bits);
            }
        }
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
        ranked.truncate(available_pool_registers.len());

        let mut startup = Vec::with_capacity(ranked.len());
        let mut pool: Vec<(u64, Register)> = Vec::with_capacity(ranked.len() + 1);
        pool.push((super::WORD_BYTES, super::STRIDE));
        for (slot, &(_, bits)) in ranked.iter().enumerate() {
            let register = Register::Fixed(available_pool_registers[slot]);
            startup.push(Instruction::Imm(register, bits));
            pool.push((bits, register));
        }
        pool.sort_unstable_by_key(|&(bits, _)| bits);

        let lookup_constant = |bits: u64| -> Option<Register> {
            pool.binary_search_by_key(&bits, |&(key, _)| key)
                .ok()
                .map(|index| pool[index].1)
        };

        // 3. Rewrite `Imm` via constant-pool registers (folding dead straight-line
        //    scratch ops) and elide fallthrough jumps and self-moves.
        let mut compacted = Vec::with_capacity(pass1.len());
        let mut in_runtime_helper = false;
        let mut index = 0usize;
        while index < pass1.len() {
            let instruction = pass1[index];
            if let Instruction::Label(label) = instruction {
                update_helper_region(label, &mut in_runtime_helper);
                compacted.push(instruction);
                index += 1;
                continue;
            }
            if let Instruction::Jump(target) = instruction
                && is_fallthrough_jump(target, &pass1[index + 1..])
            {
                index += 1;
                continue;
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
                // is dead in the rest of the current basic block. Never fold branches
                // because the taken path skips `index + 2`.
                if is_scratch_or_staging(destination)
                    && let Some(next_instruction) = pass1.get(index + 1).copied()
                    && (matches!(next_instruction, Instruction::Halt(_))
                        || is_dead_in_block(destination, &pass1[index + 2..], in_runtime_helper))
                    && let Some(folded_instruction) =
                        fold_constant_operand(next_instruction, destination, const_register)
                {
                    compacted.push(folded_instruction);
                    index += 2;
                    continue;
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

    fn peephole_pass(code: Vec<Instruction>) -> Vec<Instruction> {
        const SCRATCH_REG: Register = Register::Fixed(3);
        const ADDRESS_REG: Register = Register::Fixed(8);

        let mut out = Vec::with_capacity(code.len());
        let mut in_runtime_helper = false;
        let mut last_r3_disp: Option<u64> = None;
        let mut last_r8_disp: Option<u64> = None;
        let mut index = 0usize;

        while index < code.len() {
            let instruction = code[index];
            if let Instruction::Label(label) = instruction {
                update_helper_region(label, &mut in_runtime_helper);
                last_r3_disp = None;
                last_r8_disp = None;
                out.push(instruction);
                index += 1;
                continue;
            }
            if let Instruction::Jump(target) = instruction
                && is_fallthrough_jump(target, &code[index + 1..])
            {
                index += 1;
                continue;
            }
            if let Instruction::Mov(destination, source) = instruction
                && destination == source
            {
                index += 1;
                continue;
            }

            // 1. Parallel-copy staging elimination:
            //    `Mov(R128+i, src_i)` for `i in 0..k` followed by `Mov(dst_i, R128+i)`.
            if !in_runtime_helper
                && let Some(consumed) = try_resolve_parallel_copy(
                    &code[index..],
                    &mut out,
                    &mut last_r3_disp,
                    &mut last_r8_disp,
                )
            {
                index += consumed;
                continue;
            }

            // 2. Frame-address calculation (`Imm(dst, disp); Add(dst, FRAME)`):
            //    fold trailing static offsets (`±STRIDE`, dead `Imm(off_reg, off); Add/Sub`),
            //    reuse or `±STRIDE`-step cached `R3`/`R8` displacements, and retarget
            //    dead-scratch trailing `Mov(target, dst)`.
            if let Instruction::Imm(initial_dst, mut disp) = instruction
                && initial_dst != super::FRAME
                && let Some(Instruction::Add(add_dst, add_src)) = code.get(index + 1).copied()
                && add_dst == initial_dst
                && add_src == super::FRAME
            {
                let mut next = index + 2;
                while let Some(candidate) = code.get(next).copied() {
                    if let Instruction::Add(op_dst, op_src) = candidate
                        && op_dst == initial_dst
                        && op_src == super::STRIDE
                    {
                        disp = disp.wrapping_add(super::WORD_BYTES);
                        next += 1;
                    } else if let Instruction::Sub(op_dst, op_src) = candidate
                        && op_dst == initial_dst
                        && op_src == super::STRIDE
                    {
                        disp = disp.wrapping_sub(super::WORD_BYTES);
                        next += 1;
                    } else if let Instruction::Imm(off_reg, off_bits) = candidate
                        && off_reg != initial_dst
                        && off_reg != super::FRAME
                        && is_scratch_or_staging(off_reg)
                        && is_dead_in_block(off_reg, &code[next + 2..], in_runtime_helper)
                    {
                        if let Some(Instruction::Add(op_dst, op_src)) = code.get(next + 1).copied()
                            && op_dst == initial_dst
                            && op_src == off_reg
                        {
                            disp = disp.wrapping_add(off_bits);
                            next += 2;
                        } else if let Some(Instruction::Sub(op_dst, op_src)) =
                            code.get(next + 1).copied()
                            && op_dst == initial_dst
                            && op_src == off_reg
                        {
                            disp = disp.wrapping_sub(off_bits);
                            next += 2;
                        } else {
                            break;
                        }
                    } else {
                        break;
                    }
                }

                // Check cached displacement reuse / `±STRIDE` stepping for `R3` and `R8`.
                let cached = if initial_dst == SCRATCH_REG {
                    last_r3_disp
                } else if initial_dst == ADDRESS_REG {
                    last_r8_disp
                } else {
                    None
                };
                if let Some(prev) = cached {
                    if disp == prev {
                        index = next;
                        continue;
                    }
                    if disp == prev.wrapping_add(super::WORD_BYTES) {
                        out.push(Instruction::Add(initial_dst, super::STRIDE));
                        if initial_dst == SCRATCH_REG {
                            last_r3_disp = Some(disp);
                        } else {
                            last_r8_disp = Some(disp);
                        }
                        index = next;
                        continue;
                    }
                    if disp == prev.wrapping_sub(super::WORD_BYTES) {
                        out.push(Instruction::Sub(initial_dst, super::STRIDE));
                        if initial_dst == SCRATCH_REG {
                            last_r3_disp = Some(disp);
                        } else {
                            last_r8_disp = Some(disp);
                        }
                        index = next;
                        continue;
                    }
                }

                // Cache miss: retarget a trailing `Mov(target, initial_dst)` when `initial_dst`
                // is dead right after the move.
                let mut final_dst = initial_dst;
                if is_scratch_or_staging(initial_dst)
                    && let Some(Instruction::Mov(move_dst, move_src)) = code.get(next).copied()
                    && move_src == initial_dst
                    && move_dst != initial_dst
                    && move_dst != super::FRAME
                    && is_dead_in_block(initial_dst, &code[next + 1..], in_runtime_helper)
                {
                    final_dst = move_dst;
                    next += 1;
                }

                if disp == 0 {
                    out.push(Instruction::Mov(final_dst, super::FRAME));
                } else {
                    out.push(Instruction::Imm(final_dst, disp));
                    out.push(Instruction::Add(final_dst, super::FRAME));
                }
                if final_dst == SCRATCH_REG {
                    last_r3_disp = Some(disp);
                } else if final_dst == ADDRESS_REG {
                    last_r8_disp = Some(disp);
                }
                index = next;
                continue;
            }

            // 2b. Constant-offset folding: `Imm(dst, v)` followed by one or more
            //     `Add/Sub(dst, STRIDE)` folds into a single `Imm(dst, v ± 8k)`.
            if let Instruction::Imm(imm_dst, mut folded_value) = instruction
                && imm_dst != super::FRAME
                && imm_dst != super::STRIDE
            {
                let mut next = index + 1;
                while let Some(candidate) = code.get(next).copied() {
                    if let Instruction::Add(op_dst, op_src) = candidate
                        && op_dst == imm_dst
                        && op_src == super::STRIDE
                    {
                        folded_value = folded_value.wrapping_add(super::WORD_BYTES);
                        next += 1;
                    } else if let Instruction::Sub(op_dst, op_src) = candidate
                        && op_dst == imm_dst
                        && op_src == super::STRIDE
                    {
                        folded_value = folded_value.wrapping_sub(super::WORD_BYTES);
                        next += 1;
                    } else {
                        break;
                    }
                }
                if next > index + 1 {
                    let folded = Instruction::Imm(imm_dst, folded_value);
                    update_frame_address_cache(folded, &mut last_r3_disp, &mut last_r8_disp);
                    out.push(folded);
                    index = next;
                    continue;
                }
            }

            // 2c. Dead-scratch algebraic identity folding:
            //     `Imm(scratch, 0); Add/Sub(target, scratch)` -> elide both
            //     `Imm(scratch, 1); Mul/Div(target, scratch)` -> elide both
            //     `Imm(scratch, 0); Mul(target, scratch)` -> `Imm(target, 0)`
            //     `Imm(scratch, 1); Mod(target, scratch)` -> `Imm(target, 0)`
            if let Instruction::Imm(scratch, bits) = instruction
                && is_scratch_or_staging(scratch)
                && let Some(next_instruction) = code.get(index + 1).copied()
                && is_dead_in_block(scratch, &code[index + 2..], in_runtime_helper)
                && let Some(folded) =
                    try_fold_dead_scratch_identity(scratch, bits, next_instruction)
            {
                if scratch == SCRATCH_REG {
                    last_r3_disp = None;
                } else if scratch == ADDRESS_REG {
                    last_r8_disp = None;
                }
                if let Some(emitted) = folded {
                    update_frame_address_cache(emitted, &mut last_r3_disp, &mut last_r8_disp);
                    out.push(emitted);
                }
                index += 2;
                continue;
            }

            // 3. Dead-scratch 3-instruction ALU forwarding:
            //    `Mov/Imm/Load/LoadByte(scratch, lhs); BinOp(scratch, rhs); Mov(target, scratch)` ->
            //    write `target` directly (1 or 2 instructions) when `scratch` is dead at `index + 3`.
            if let (Some(second), Some(third)) =
                (code.get(index + 1).copied(), code.get(index + 2).copied())
                && let Some((emitted_a, emitted_b)) = try_forward_dead_scratch_alu(
                    instruction,
                    second,
                    third,
                    &code[index + 3..],
                    in_runtime_helper,
                )
            {
                update_frame_address_cache(emitted_a, &mut last_r3_disp, &mut last_r8_disp);
                out.push(emitted_a);
                if let Some(emitted_b) = emitted_b {
                    update_frame_address_cache(emitted_b, &mut last_r3_disp, &mut last_r8_disp);
                    out.push(emitted_b);
                }
                index += 3;
                continue;
            }

            // 4. Dead-scratch destination forwarding:
            //    `Imm/Mov/Load/LoadByte(scratch, ...); Mov(target, scratch)` -> write `target`
            //    directly when `scratch` is dead at `index + 2`.
            if let Some(Instruction::Mov(move_dst, move_src)) = code.get(index + 1).copied()
                && is_scratch_or_staging(move_src)
                && move_dst != move_src
                && let Some(forwarded) = forward_dead_scratch(instruction, move_src, move_dst)
                && is_dead_in_block(move_src, &code[index + 2..], in_runtime_helper)
            {
                if !matches!(forwarded, Instruction::Mov(dst, src) if dst == src) {
                    update_frame_address_cache(forwarded, &mut last_r3_disp, &mut last_r8_disp);
                    out.push(forwarded);
                }
                index += 2;
                continue;
            }

            update_frame_address_cache(instruction, &mut last_r3_disp, &mut last_r8_disp);
            out.push(instruction);
            index += 1;
        }
        out
    }

    pub(crate) fn finish(mut self) -> Result<Vec<u8>, String> {
        for &(index, label) in &self.fixups {
            let offset = self
                .resolve_label(label)
                .ok_or_else(|| format!("unresolved Alpha label {label:?}"))?;
            self.bytes[index..index + 8].copy_from_slice(&(offset as u64).to_le_bytes());
        }
        // Absolute Alpha addresses start at tape byte zero. Only now do
        // we know the size of every compacted function and helper.
        for (slot, offset) in self.literal_fixups {
            let address = (self.bytes.len() + offset) as u64;
            self.bytes[slot..slot + 8].copy_from_slice(&address.to_le_bytes());
        }
        self.bytes.extend(self.literals);
        Ok(self.bytes)
    }
}

fn update_helper_region(label: Label, in_runtime_helper: &mut bool) {
    match label {
        Label::RuntimeHelper(_) | Label::RuntimeHelperLocal(_, _) => *in_runtime_helper = true,
        Label::Function(_) | Label::IndirectDispatch | Label::IndirectDispatchNode(_) => {
            *in_runtime_helper = false;
        }
        Label::Block(_, _) | Label::Local(_, _) => {}
    }
}

fn try_fold_dead_scratch_identity(
    scratch: Register,
    bits: u64,
    next: Instruction,
) -> Option<Option<Instruction>> {
    match next {
        Instruction::Add(target, source) | Instruction::Sub(target, source)
            if source == scratch && target != scratch && bits == 0 =>
        {
            Some(None)
        }
        Instruction::Mul(target, source) if source == scratch && target != scratch => {
            if bits == 1 {
                Some(None)
            } else if bits == 0 && target != super::FRAME && target != super::STRIDE {
                Some(Some(Instruction::Imm(target, 0)))
            } else {
                None
            }
        }
        Instruction::Div(target, source) if source == scratch && target != scratch && bits == 1 => {
            Some(None)
        }
        Instruction::Mod(target, source)
            if source == scratch
                && target != scratch
                && bits == 1
                && target != super::FRAME
                && target != super::STRIDE =>
        {
            Some(Some(Instruction::Imm(target, 0)))
        }
        Instruction::Label(_)
        | Instruction::LiteralAddress(_)
        | Instruction::LiteralBytes { .. }
        | Instruction::Imm(_, _)
        | Instruction::Mov(_, _)
        | Instruction::Add(_, _)
        | Instruction::Sub(_, _)
        | Instruction::Mul(_, _)
        | Instruction::Div(_, _)
        | Instruction::Mod(_, _)
        | Instruction::LoadByte(_, _)
        | Instruction::StoreByte(_, _)
        | Instruction::Load(_, _)
        | Instruction::Store(_, _)
        | Instruction::Jump(_)
        | Instruction::JumpZero(_, _)
        | Instruction::JumpLess(_, _, _)
        | Instruction::JumpEqual(_, _, _)
        | Instruction::Call(_)
        | Instruction::Return
        | Instruction::Read(_)
        | Instruction::Write(_)
        | Instruction::Halt(_)
        | Instruction::Trap
        | Instruction::EnterFrame
        | Instruction::LeaveFrame
        | Instruction::LocalAddress(_)
        | Instruction::IncomingStackAddress(_) => None,
    }
}

fn try_forward_dead_scratch_alu(
    first: Instruction,
    second: Instruction,
    third: Instruction,
    after: &[Instruction],
    in_runtime_helper: bool,
) -> Option<(Instruction, Option<Instruction>)> {
    let Instruction::Mov(target, scratch) = third else {
        return None;
    };
    if !is_scratch_or_staging(scratch)
        || target == scratch
        || target == super::FRAME
        || target == super::STRIDE
        || !is_dead_in_block(scratch, after, in_runtime_helper)
    {
        return None;
    }
    let (op_dst, op_src, commutative, rebuild): (
        Register,
        Register,
        bool,
        fn(Register, Register) -> Instruction,
    ) = match second {
        Instruction::Add(dst, src) => (dst, src, true, Instruction::Add),
        Instruction::Mul(dst, src) => (dst, src, true, Instruction::Mul),
        Instruction::Sub(dst, src) => (dst, src, false, Instruction::Sub),
        Instruction::Div(dst, src) => (dst, src, false, Instruction::Div),
        Instruction::Mod(dst, src) => (dst, src, false, Instruction::Mod),
        Instruction::Label(_)
        | Instruction::LiteralAddress(_)
        | Instruction::LiteralBytes { .. }
        | Instruction::Imm(_, _)
        | Instruction::Mov(_, _)
        | Instruction::LoadByte(_, _)
        | Instruction::StoreByte(_, _)
        | Instruction::Load(_, _)
        | Instruction::Store(_, _)
        | Instruction::Jump(_)
        | Instruction::JumpZero(_, _)
        | Instruction::JumpLess(_, _, _)
        | Instruction::JumpEqual(_, _, _)
        | Instruction::Call(_)
        | Instruction::Return
        | Instruction::Read(_)
        | Instruction::Write(_)
        | Instruction::Halt(_)
        | Instruction::Trap
        | Instruction::EnterFrame
        | Instruction::LeaveFrame
        | Instruction::LocalAddress(_)
        | Instruction::IncomingStackAddress(_) => return None,
    };
    if op_dst != scratch {
        return None;
    }
    match first {
        Instruction::Mov(init_dst, left) if init_dst == scratch => {
            if op_src == scratch {
                if target == left {
                    Some((rebuild(target, target), None))
                } else {
                    Some((
                        Instruction::Mov(target, left),
                        Some(rebuild(target, target)),
                    ))
                }
            } else if target == left {
                Some((rebuild(target, op_src), None))
            } else if target != op_src {
                Some((
                    Instruction::Mov(target, left),
                    Some(rebuild(target, op_src)),
                ))
            } else if commutative {
                Some((rebuild(target, left), None))
            } else {
                None
            }
        }
        Instruction::Imm(init_dst, bits)
            if init_dst == scratch && op_src != scratch && target != op_src =>
        {
            Some((
                Instruction::Imm(target, bits),
                Some(rebuild(target, op_src)),
            ))
        }
        Instruction::Load(init_dst, address)
            if init_dst == scratch && op_src != scratch && target != op_src =>
        {
            Some((
                Instruction::Load(target, address),
                Some(rebuild(target, op_src)),
            ))
        }
        Instruction::LoadByte(init_dst, address)
            if init_dst == scratch && op_src != scratch && target != op_src =>
        {
            Some((
                Instruction::LoadByte(target, address),
                Some(rebuild(target, op_src)),
            ))
        }
        Instruction::Label(_)
        | Instruction::LiteralAddress(_)
        | Instruction::LiteralBytes { .. }
        | Instruction::Imm(_, _)
        | Instruction::Mov(_, _)
        | Instruction::Add(_, _)
        | Instruction::Sub(_, _)
        | Instruction::Mul(_, _)
        | Instruction::Div(_, _)
        | Instruction::Mod(_, _)
        | Instruction::LoadByte(_, _)
        | Instruction::StoreByte(_, _)
        | Instruction::Load(_, _)
        | Instruction::Store(_, _)
        | Instruction::Jump(_)
        | Instruction::JumpZero(_, _)
        | Instruction::JumpLess(_, _, _)
        | Instruction::JumpEqual(_, _, _)
        | Instruction::Call(_)
        | Instruction::Return
        | Instruction::Read(_)
        | Instruction::Write(_)
        | Instruction::Halt(_)
        | Instruction::Trap
        | Instruction::EnterFrame
        | Instruction::LeaveFrame
        | Instruction::LocalAddress(_)
        | Instruction::IncomingStackAddress(_) => None,
    }
}

fn is_fallthrough_jump(target: Label, rest: &[Instruction]) -> bool {
    for &instruction in rest {
        if let Instruction::Label(label) = instruction {
            if label == target {
                return true;
            }
        } else {
            break;
        }
    }
    false
}

fn is_scratch_or_staging(register: Register) -> bool {
    match register {
        Register::Fixed(number) => (3..=15).contains(&number) || number >= super::FIRST_STAGING,
        Register::Value(_) => false,
    }
}

fn is_staging_register(register: Register) -> bool {
    match register {
        Register::Fixed(number) => number >= super::FIRST_STAGING,
        Register::Value(_) => false,
    }
}

/// Bounded straight-line deadness check inside the current basic block.
/// Returns `true` only when `register` (a non-callee-saved scratch/staging
/// register) is provably overwritten or discarded before any possible read.
fn is_dead_in_block(register: Register, rest: &[Instruction], in_runtime_helper: bool) -> bool {
    const MAX_DEADNESS_SCAN: usize = 32;
    if !is_scratch_or_staging(register) {
        return false;
    }
    let staging = is_staging_register(register);
    let limit = rest.len().min(MAX_DEADNESS_SCAN);
    for &instruction in &rest[..limit] {
        match instruction {
            Instruction::LiteralBytes { .. } => {}
            Instruction::LiteralAddress(destination)
            | Instruction::Imm(destination, _)
            | Instruction::Read(destination) => {
                if destination == register {
                    return true;
                }
            }
            Instruction::Mov(destination, source)
            | Instruction::Load(destination, source)
            | Instruction::LoadByte(destination, source) => {
                if source == register {
                    return false;
                }
                if destination == register {
                    return true;
                }
            }
            Instruction::Add(left, right)
            | Instruction::Sub(left, right)
            | Instruction::Mul(left, right)
            | Instruction::Div(left, right)
            | Instruction::Mod(left, right)
            | Instruction::StoreByte(left, right)
            | Instruction::Store(left, right) => {
                if left == register || right == register {
                    return false;
                }
            }
            Instruction::Write(source) => {
                if source == register {
                    return false;
                }
            }
            Instruction::Halt(result) => return result != register,
            Instruction::Trap => return true,
            Instruction::Return => return !in_runtime_helper,
            Instruction::Call(Label::Function(_)) => return !in_runtime_helper,
            Instruction::Call(Label::IndirectDispatch) => return staging && !in_runtime_helper,
            Instruction::Jump(Label::Block(_, _) | Label::Function(_))
            | Instruction::Label(Label::Block(_, _) | Label::Function(_)) => {
                return staging && !in_runtime_helper;
            }
            Instruction::Call(
                Label::RuntimeHelper(_)
                | Label::Block(_, _)
                | Label::Local(_, _)
                | Label::IndirectDispatchNode(_)
                | Label::RuntimeHelperLocal(_, _),
            )
            | Instruction::Jump(
                Label::Local(_, _)
                | Label::IndirectDispatch
                | Label::IndirectDispatchNode(_)
                | Label::RuntimeHelper(_)
                | Label::RuntimeHelperLocal(_, _),
            )
            | Instruction::Label(
                Label::Local(_, _)
                | Label::IndirectDispatch
                | Label::IndirectDispatchNode(_)
                | Label::RuntimeHelper(_)
                | Label::RuntimeHelperLocal(_, _),
            )
            | Instruction::JumpZero(_, _)
            | Instruction::JumpLess(_, _, _)
            | Instruction::JumpEqual(_, _, _)
            | Instruction::EnterFrame
            | Instruction::LeaveFrame
            | Instruction::LocalAddress(_)
            | Instruction::IncomingStackAddress(_) => return false,
        }
    }
    false
}

fn forward_dead_scratch(
    instruction: Instruction,
    scratch: Register,
    target: Register,
) -> Option<Instruction> {
    match instruction {
        Instruction::Imm(destination, bits) if destination == scratch => {
            Some(Instruction::Imm(target, bits))
        }
        Instruction::Mov(destination, source) if destination == scratch => {
            Some(Instruction::Mov(target, source))
        }
        Instruction::Load(destination, address) if destination == scratch => {
            Some(Instruction::Load(target, address))
        }
        Instruction::LoadByte(destination, address) if destination == scratch => {
            Some(Instruction::LoadByte(target, address))
        }
        Instruction::Label(_)
        | Instruction::LiteralAddress(_)
        | Instruction::LiteralBytes { .. }
        | Instruction::Imm(_, _)
        | Instruction::Mov(_, _)
        | Instruction::Add(_, _)
        | Instruction::Sub(_, _)
        | Instruction::Mul(_, _)
        | Instruction::Div(_, _)
        | Instruction::Mod(_, _)
        | Instruction::LoadByte(_, _)
        | Instruction::StoreByte(_, _)
        | Instruction::Load(_, _)
        | Instruction::Store(_, _)
        | Instruction::Jump(_)
        | Instruction::JumpZero(_, _)
        | Instruction::JumpLess(_, _, _)
        | Instruction::JumpEqual(_, _, _)
        | Instruction::Call(_)
        | Instruction::Return
        | Instruction::Read(_)
        | Instruction::Write(_)
        | Instruction::Halt(_)
        | Instruction::Trap
        | Instruction::EnterFrame
        | Instruction::LeaveFrame
        | Instruction::LocalAddress(_)
        | Instruction::IncomingStackAddress(_) => None,
    }
}

fn fold_constant_operand(
    instruction: Instruction,
    scratch: Register,
    const_register: Register,
) -> Option<Instruction> {
    match instruction {
        Instruction::Add(target, source) if source == scratch && target != scratch => {
            Some(Instruction::Add(target, const_register))
        }
        Instruction::Sub(target, source) if source == scratch && target != scratch => {
            Some(Instruction::Sub(target, const_register))
        }
        Instruction::Mul(target, source) if source == scratch && target != scratch => {
            Some(Instruction::Mul(target, const_register))
        }
        Instruction::Div(target, source) if source == scratch && target != scratch => {
            Some(Instruction::Div(target, const_register))
        }
        Instruction::Mod(target, source) if source == scratch && target != scratch => {
            Some(Instruction::Mod(target, const_register))
        }
        Instruction::Mov(target, source) if source == scratch && target != scratch => {
            Some(Instruction::Mov(target, const_register))
        }
        Instruction::Store(address, source) if source == scratch && address != scratch => {
            Some(Instruction::Store(address, const_register))
        }
        Instruction::StoreByte(address, source) if source == scratch && address != scratch => {
            Some(Instruction::StoreByte(address, const_register))
        }
        Instruction::Write(source) if source == scratch => Some(Instruction::Write(const_register)),
        Instruction::Halt(source) if source == scratch => Some(Instruction::Halt(const_register)),
        Instruction::Label(_)
        | Instruction::LiteralAddress(_)
        | Instruction::LiteralBytes { .. }
        | Instruction::Imm(_, _)
        | Instruction::Mov(_, _)
        | Instruction::Add(_, _)
        | Instruction::Sub(_, _)
        | Instruction::Mul(_, _)
        | Instruction::Div(_, _)
        | Instruction::Mod(_, _)
        | Instruction::LoadByte(_, _)
        | Instruction::StoreByte(_, _)
        | Instruction::Load(_, _)
        | Instruction::Store(_, _)
        | Instruction::Jump(_)
        | Instruction::JumpZero(_, _)
        | Instruction::JumpLess(_, _, _)
        | Instruction::JumpEqual(_, _, _)
        | Instruction::Call(_)
        | Instruction::Return
        | Instruction::Read(_)
        | Instruction::Write(_)
        | Instruction::Halt(_)
        | Instruction::Trap
        | Instruction::EnterFrame
        | Instruction::LeaveFrame
        | Instruction::LocalAddress(_)
        | Instruction::IncomingStackAddress(_) => None,
    }
}

fn update_frame_address_cache(
    instruction: Instruction,
    last_r3_disp: &mut Option<u64>,
    last_r8_disp: &mut Option<u64>,
) {
    const SCRATCH_REG: Register = Register::Fixed(3);
    const ADDRESS_REG: Register = Register::Fixed(8);
    match instruction {
        Instruction::Label(_)
        | Instruction::Jump(_)
        | Instruction::JumpZero(_, _)
        | Instruction::JumpLess(_, _, _)
        | Instruction::JumpEqual(_, _, _)
        | Instruction::Call(_)
        | Instruction::Return
        | Instruction::Trap
        | Instruction::Halt(_)
        | Instruction::EnterFrame
        | Instruction::LeaveFrame
        | Instruction::LocalAddress(_)
        | Instruction::IncomingStackAddress(_) => {
            *last_r3_disp = None;
            *last_r8_disp = None;
        }
        Instruction::LiteralBytes { .. } => {}
        Instruction::LiteralAddress(destination)
        | Instruction::Imm(destination, _)
        | Instruction::Mov(destination, _)
        | Instruction::Add(destination, _)
        | Instruction::Sub(destination, _)
        | Instruction::Mul(destination, _)
        | Instruction::Div(destination, _)
        | Instruction::Mod(destination, _)
        | Instruction::LoadByte(destination, _)
        | Instruction::Load(destination, _)
        | Instruction::Read(destination) => {
            if destination == super::FRAME {
                *last_r3_disp = None;
                *last_r8_disp = None;
            } else if destination == SCRATCH_REG {
                *last_r3_disp = None;
            } else if destination == ADDRESS_REG {
                *last_r8_disp = None;
            }
        }
        Instruction::StoreByte(_, _) | Instruction::Store(_, _) | Instruction::Write(_) => {}
    }
}

fn try_resolve_parallel_copy(
    slice: &[Instruction],
    out: &mut Vec<Instruction>,
    last_r3_disp: &mut Option<u64>,
    last_r8_disp: &mut Option<u64>,
) -> Option<usize> {
    let mut copy_count = 0usize;
    while let Some(Instruction::Mov(Register::Fixed(staging), Register::Fixed(source))) =
        slice.get(copy_count).copied()
    {
        if staging != super::FIRST_STAGING.checked_add(copy_count as u8)?
            || source >= super::FIRST_STAGING
        {
            break;
        }
        copy_count += 1;
    }
    if copy_count == 0 || slice.len() < copy_count * 2 {
        return None;
    }
    let mut pairs: Vec<(u8, u8)> = Vec::with_capacity(copy_count);
    for index in 0..copy_count {
        let Instruction::Mov(Register::Fixed(_), Register::Fixed(source)) = slice[index] else {
            return None;
        };
        let Instruction::Mov(Register::Fixed(destination), Register::Fixed(staging)) =
            slice[copy_count + index]
        else {
            return None;
        };
        if staging != super::FIRST_STAGING + index as u8 || destination >= super::FIRST_STAGING {
            return None;
        }
        if pairs
            .iter()
            .any(|&(existing_dst, _)| existing_dst == destination)
        {
            return None;
        }
        pairs.push((destination, source));
    }
    let tail = &slice[copy_count * 2..];
    for index in 0..copy_count {
        if !is_dead_in_block(
            Register::Fixed(super::FIRST_STAGING + index as u8),
            tail,
            false,
        ) {
            return None;
        }
    }

    // Resolve the parallel assignment `(dst_i <- src_i)` directly, dropping
    // identity moves and breaking any true cycle with `FIRST_STAGING` (`R128`).
    pairs.retain(|&(destination, source)| destination != source);
    while !pairs.is_empty() {
        let ready = pairs
            .iter()
            .position(|&(destination, _)| !pairs.iter().any(|&(_, source)| source == destination));
        if let Some(position) = ready {
            let (destination, source) = pairs.remove(position);
            let emitted = Instruction::Mov(Register::Fixed(destination), Register::Fixed(source));
            update_frame_address_cache(emitted, last_r3_disp, last_r8_disp);
            out.push(emitted);
        } else {
            let cycle_dst = pairs[0].0;
            let save = Instruction::Mov(
                Register::Fixed(super::FIRST_STAGING),
                Register::Fixed(cycle_dst),
            );
            update_frame_address_cache(save, last_r3_disp, last_r8_disp);
            out.push(save);
            for &mut (_, ref mut source) in &mut pairs {
                if *source == cycle_dst {
                    *source = super::FIRST_STAGING;
                }
            }
        }
    }
    Some(copy_count * 2)
}

fn mark_used_registers(instruction: Instruction, used: &mut [bool; 256]) {
    let mut mark = |register: Register| {
        if let Register::Fixed(number) = register {
            used[usize::from(number)] = true;
        }
    };
    match instruction {
        Instruction::Label(_)
        | Instruction::Jump(_)
        | Instruction::Call(_)
        | Instruction::Return
        | Instruction::Trap
        | Instruction::EnterFrame
        | Instruction::LeaveFrame
        | Instruction::LocalAddress(_)
        | Instruction::IncomingStackAddress(_) => {}
        Instruction::LiteralBytes { .. } => {}
        Instruction::LiteralAddress(register)
        | Instruction::Imm(register, _)
        | Instruction::JumpZero(register, _)
        | Instruction::Read(register)
        | Instruction::Write(register)
        | Instruction::Halt(register) => mark(register),
        Instruction::Mov(left, right)
        | Instruction::Add(left, right)
        | Instruction::Sub(left, right)
        | Instruction::Mul(left, right)
        | Instruction::Div(left, right)
        | Instruction::Mod(left, right)
        | Instruction::LoadByte(left, right)
        | Instruction::StoreByte(left, right)
        | Instruction::Load(left, right)
        | Instruction::Store(left, right)
        | Instruction::JumpLess(left, right, _)
        | Instruction::JumpEqual(left, right, _) => {
            mark(left);
            mark(right);
        }
    }
}
