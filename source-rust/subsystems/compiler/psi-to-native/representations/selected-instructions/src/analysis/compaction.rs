/*
Shared cleanup for a selected function whose instructions a rewrite removed or
cloned. Instruction selection (parameter slot sharing) and the Stage 06
structural rewrites (call inlining, vector promotion) both leave unused
registers, slots and sparse ids behind, and every later stage requires dense
ids (`SelectedFunction::ids_are_positions`). `prune_dead_metadata` drops the
registers and inlined or structural slots nothing names, then numbers the
registers densely; `renumber_function` numbers blocks and instructions densely
and rewrites every reference to them.
*/

use crate::{
    LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedCaseDispatchSource,
    SelectedCasePayloadTransport, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedMemoryAccessRole, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
    terminator_instruction_mut, terminator_successors, terminator_successors_mut,
};

pub fn prune_dead_metadata(function: &mut SelectedFunction) {
    prune_dead_metadata_inner(function, None);
}

pub fn prune_dead_metadata_with_register_flags(
    function: &mut SelectedFunction,
    register_flags: &mut Vec<bool>,
) {
    prune_dead_metadata_inner(function, Some(register_flags));
}

fn prune_dead_metadata_inner(
    function: &mut SelectedFunction,
    register_flags: Option<&mut Vec<bool>>,
) {
    let mut live_insts = DenseIdSet::with_capacity(
        function
            .instructions_and_terminators()
            .map(|inst| inst.id.0)
            .max()
            .map_or(0, |max_id| max_id as usize + 1),
    );
    let mut live_vregs = DenseIdSet::with_capacity(
        function
            .virtual_registers
            .iter()
            .map(|reg| reg.id.0)
            .max()
            .map_or(0, |max_id| max_id as usize + 1),
    );
    let is_prunable_slot = |slot: LocalStorageSlotId| {
        matches!(
            slot,
            LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::StructuralParameter { .. }
                | LocalStorageSlotId::StructuralBlockParameter { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
                | LocalStorageSlotId::Inlined { .. }
        )
    };
    let has_prunable_slots = function
        .local_storage_slots
        .iter()
        .any(|slot| is_prunable_slot(slot.id));
    let mut live_slots = Vec::new();

    for block in &function.blocks {
        for inst in block_instructions(block) {
            live_insts.insert(inst.id.0);
            for op in &inst.operands {
                live_vregs.insert(op.virtual_register.0);
            }
            if has_prunable_slots && let Some(slot) = inst.kind.local_slot() {
                live_slots.push(slot);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |_, register| {
                live_vregs.insert(register.0);
            });
            if has_prunable_slots {
                for sb in &succ.structural_bindings {
                    match sb.transport {
                        crate::SelectedStructuralTransport::Address {
                            base, destination, ..
                        }
                        | crate::SelectedStructuralTransport::ScalarReference {
                            base,
                            destination,
                            ..
                        } => {
                            live_slots.push(destination);
                            if let crate::SelectedAddressBase::Local(s) = base {
                                live_slots.push(s);
                            }
                        }
                        crate::SelectedStructuralTransport::WholeValue { destination, .. } => {
                            live_slots.push(destination);
                        }
                        crate::SelectedStructuralTransport::Unused => {}
                    }
                }
                if let Some(case) = &succ.structural_case
                    && let SelectedCaseDispatchSource::Local { slot } = case.source
                {
                    live_slots.push(slot);
                }
            }
        }
    }

    if has_prunable_slots {
        for access in &function.memory_accesses {
            if let SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot }
            | SelectedMemoryAccessRole::AddressLocal { slot } = access.role
            {
                live_slots.push(slot);
            }
        }
        if live_slots.len() > 1 && !live_slots.windows(2).all(|pair| pair[0] < pair[1]) {
            if !live_slots.is_sorted() {
                live_slots.sort_unstable();
            }
            live_slots.dedup();
        }

        function.local_storage_slots.retain(|slot| {
            !is_prunable_slot(slot.id) || live_slots.binary_search(&slot.id).is_ok()
        });
    }

    // Also retain any register referenced by a surviving SpillAddress origin.
    let mut extra_vregs = Vec::new();
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress {
            instruction,
            register,
        } = reg.origin
            && (live_vregs.contains(reg.id.0) || live_insts.contains(instruction.0))
        {
            extra_vregs.push(register.0);
        }
    }
    for register in extra_vregs {
        live_vregs.insert(register);
    }

    function.virtual_registers.retain(|reg| match reg.origin {
        VirtualRegisterOrigin::ActivationOwner => live_vregs.contains(reg.id.0),
        VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => true,
        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
            live_vregs.contains(reg.id.0) && live_insts.contains(instruction.0)
        }
    });

    if let Some(flags) = register_flags {
        let remapped: Vec<bool> = function
            .virtual_registers
            .iter()
            .map(|register| flags.get(register.id.0 as usize).copied().unwrap_or(false))
            .collect();
        *flags = remapped;
    }

    // Renumber virtual registers densely to 0..len so `ids_are_positions()` holds.
    if function
        .virtual_registers
        .iter()
        .enumerate()
        .all(|(idx, reg)| reg.id.0 as usize == idx)
    {
        return;
    }
    let mut vreg_numbers =
        DenseRenumbering::sized(function.virtual_registers.iter().map(|reg| reg.id.0));
    for (idx, reg) in function.virtual_registers.iter_mut().enumerate() {
        let new_raw = idx as u32;
        vreg_numbers.assign(reg.id.0, new_raw);
        reg.id = VirtualRegisterId(new_raw);
    }
    let remap_vreg = |old: VirtualRegisterId| VirtualRegisterId(vreg_numbers.get(old.0));
    for reg in &mut function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = &mut reg.origin {
            *register = remap_vreg(*register);
        }
    }
    for block in &mut function.blocks {
        for inst in &mut block.instructions {
            for op in &mut inst.operands {
                op.virtual_register = remap_vreg(op.virtual_register);
            }
        }
        let term = terminator_instruction_mut(&mut block.terminator);
        for op in &mut term.operands {
            op.virtual_register = remap_vreg(op.virtual_register);
        }
        for succ in terminator_successors_mut(&mut block.terminator) {
            for b in &mut succ.bindings {
                if let crate::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = &mut b.transport
                {
                    *argument = remap_vreg(*argument);
                    *parameter = remap_vreg(*parameter);
                }
            }
            for sb in &mut succ.structural_bindings {
                match &mut sb.transport {
                    crate::SelectedStructuralTransport::Address {
                        base: crate::SelectedAddressBase::Register(r),
                        ..
                    }
                    | crate::SelectedStructuralTransport::ScalarReference {
                        base: crate::SelectedAddressBase::Register(r),
                        ..
                    }
                    | crate::SelectedStructuralTransport::WholeValue { argument: r, .. } => {
                        *r = remap_vreg(*r);
                    }
                    _ => {}
                }
            }
            if let Some(case) = &mut succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = &mut case.source {
                    *pointer = remap_vreg(*pointer);
                }
                for payload in &mut case.payloads {
                    match &mut payload.transport {
                        SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                            *parameter = remap_vreg(*parameter);
                        }
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            *argument = remap_vreg(*argument);
                            *parameter = remap_vreg(*parameter);
                        }
                        SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }
}

/// A block's instructions followed by its terminator instruction.
pub fn block_instructions(block: &SelectedBlock) -> impl Iterator<Item = &SelectedInstruction> {
    block
        .instructions
        .iter()
        .chain(std::iter::once(terminator_instruction(&block.terminator)))
}

/// Where on a successor edge a register appears. A value binding reads its
/// `Argument` in this block and defines its `Parameter` in the successor.
/// `Structural` covers transport bases and whole-value arguments. `Case` covers
/// the borrowed dispatch pointer, payload arguments and unmaterialized payload
/// parameters; `CaseParameter` is a materialized payload's parameter.
#[derive(Clone, Copy)]
pub enum EdgeRegister {
    Argument,
    Parameter,
    Structural,
    Case,
    CaseParameter,
}

/// Visit every virtual register a successor edge names. Each pass filters
/// the roles it needs instead of walking the edge itself.
pub fn successor_registers(
    succ: &crate::SelectedSuccessor,
    mut visit: impl FnMut(EdgeRegister, VirtualRegisterId),
) {
    for b in &succ.bindings {
        if let crate::SelectedValueTransport::Registers {
            argument,
            parameter,
        } = b.transport
        {
            visit(EdgeRegister::Argument, argument);
            visit(EdgeRegister::Parameter, parameter);
        }
    }
    for sb in &succ.structural_bindings {
        match sb.transport {
            crate::SelectedStructuralTransport::Address {
                base: crate::SelectedAddressBase::Register(r),
                ..
            }
            | crate::SelectedStructuralTransport::ScalarReference {
                base: crate::SelectedAddressBase::Register(r),
                ..
            }
            | crate::SelectedStructuralTransport::WholeValue { argument: r, .. } => {
                visit(EdgeRegister::Structural, r)
            }
            _ => {}
        }
    }
    if let Some(case) = &succ.structural_case {
        if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
            visit(EdgeRegister::Case, pointer);
        }
        for payload in &case.payloads {
            match payload.transport {
                SelectedCasePayloadTransport::Registers {
                    argument,
                    parameter,
                } => {
                    visit(EdgeRegister::Case, argument);
                    visit(EdgeRegister::CaseParameter, parameter);
                }
                SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                    visit(EdgeRegister::Case, parameter)
                }
                SelectedCasePayloadTransport::Unused => {}
            }
        }
    }
}

pub fn renumber_function(function: &mut SelectedFunction) {
    let blocks_dense = function
        .blocks
        .iter()
        .enumerate()
        .all(|(idx, block)| block.id.0 as usize == idx);
    let insts_dense = function
        .instructions_and_terminators()
        .enumerate()
        .all(|(idx, instruction)| instruction.id.0 as usize == idx);
    if blocks_dense && insts_dense {
        debug_assert!(function.ids_are_positions());
        return;
    }

    let block_numbers = (!blocks_dense).then(|| {
        let mut numbers = DenseRenumbering::sized(function.blocks.iter().map(|block| block.id.0));
        for (idx, block) in function.blocks.iter().enumerate() {
            numbers.assign(block.id.0, idx as u32);
        }
        numbers
    });
    if let Some(ref numbers) = block_numbers {
        function.entry_block = SelectedBlockId(numbers.get(function.entry_block.0));
    }

    let mut instruction_numbers = (!insts_dense).then(|| {
        DenseRenumbering::sized(
            function
                .instructions_and_terminators()
                .map(|instruction| instruction.id.0),
        )
    });
    let mut next_inst_id = 0u32;

    for (idx, block) in function.blocks.iter_mut().enumerate() {
        if let Some(ref numbers) = block_numbers {
            block.id = SelectedBlockId(idx as u32);
            for succ in terminator_successors_mut(&mut block.terminator) {
                succ.block = SelectedBlockId(numbers.get(succ.block.0));
            }
        }
        if let Some(ref mut numbers) = instruction_numbers {
            for inst in &mut block.instructions {
                numbers.assign(inst.id.0, next_inst_id);
                inst.id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
            }
            let term_inst = terminator_instruction_mut(&mut block.terminator);
            numbers.assign(term_inst.id.0, next_inst_id);
            term_inst.id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
        }
    }

    for reg in &mut function.virtual_registers {
        match &mut reg.origin {
            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
            | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
            | VirtualRegisterOrigin::SpillAddress { instruction, .. }
            | VirtualRegisterOrigin::AbiTransport { instruction, .. }
            | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                if let Some(ref numbers) = instruction_numbers {
                    *instruction = SelectedInstructionId(numbers.get(instruction.0));
                }
            }
            VirtualRegisterOrigin::BlockParameter { block, .. } => {
                if let Some(ref numbers) = block_numbers {
                    *block = SelectedBlockId(numbers.get(block.0));
                }
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => {}
        }
    }

    if let Some(ref numbers) = instruction_numbers {
        for call in &mut function.calls {
            call.instruction = SelectedInstructionId(numbers.get(call.instruction.0));
        }
        for foreign in &mut function.normalized_foreign_calls {
            foreign.instruction = SelectedInstructionId(numbers.get(foreign.instruction.0));
        }
        for access in &mut function.memory_accesses {
            access.instruction = SelectedInstructionId(numbers.get(access.instruction.0));
        }
    }
    if let Some(ref numbers) = block_numbers {
        for settlement in &mut function.boundary_settlements {
            settlement.block = SelectedBlockId(numbers.get(settlement.block.0));
        }
    }

    debug_assert!(function.ids_are_positions());
}

/// Compact bitset for dense `u32` instruction and virtual-register ids.
struct DenseIdSet(Vec<u64>);

impl DenseIdSet {
    fn with_capacity(id_limit: usize) -> Self {
        Self(vec![0; id_limit.div_ceil(64)])
    }

    fn insert(&mut self, id: u32) {
        let index = id as usize;
        let word = index / 64;
        if word >= self.0.len() {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= 1u64 << (index % 64);
    }

    fn contains(&self, id: u32) -> bool {
        let index = id as usize;
        let word = index / 64;
        self.0
            .get(word)
            .is_some_and(|bits| (bits & (1u64 << (index % 64))) != 0)
    }
}

/// New numbers for old block, instruction, or virtual-register ids, indexed by
/// the old id. A reference to an id the function no longer defines is a broken
/// function, so `get` panics on it as the map lookup it replaces did.
struct DenseRenumbering(Vec<u32>);

impl DenseRenumbering {
    const ABSENT: u32 = u32::MAX;

    fn sized(old_ids: impl Iterator<Item = u32>) -> Self {
        let length = old_ids.max().map_or(0, |largest| largest as usize + 1);
        Self(vec![Self::ABSENT; length])
    }

    fn assign(&mut self, old: u32, new: u32) {
        debug_assert_ne!(new, Self::ABSENT);
        self.0[old as usize] = new;
    }

    fn get(&self, old: u32) -> u32 {
        let mapped = self.0.get(old as usize).copied().unwrap_or(Self::ABSENT);
        assert_ne!(
            mapped,
            Self::ABSENT,
            "renumbering reaches an id the function defines"
        );
        mapped
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedOperand, SelectedTerminator, VirtualRegister,
    };
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use semantic_vocabulary::{BlockId, EdgeId, MachineId};
    use std::sync::Arc;
    use target_vocabulary::TerminalPsiProvenance;

    fn sample_instruction(id: u32, vreg: Option<VirtualRegisterId>) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: if vreg.is_some() {
                SelectedInstructionKind::CopyI64
            } else {
                SelectedInstructionKind::ReturnUnit
            },
            constraint: RegisterConstraintKey::instruction(1),
            operands: vreg
                .map(|virtual_register| SelectedOperand {
                    operand: 0,
                    virtual_register,
                    access: RegisterOperandAccess::Use,
                    class: RegisterClassId(0),
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                })
                .into_iter()
                .collect(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn sample_function(block_id: u32, inst_id: u32, term_id: u32) -> SelectedFunction {
        let block = SelectedBlock {
            id: SelectedBlockId(block_id),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![sample_instruction(inst_id, Some(VirtualRegisterId(0)))],
            terminator: SelectedTerminator::Return {
                instruction: sample_instruction(term_id, None),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };
        let contracts = SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: semantic_vocabulary::ScalarType::Boolean,
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(inst_id),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            }],
        };
        SelectedFunction {
            contracts: Arc::new(contracts),
            entry_block: SelectedBlockId(block_id),
            blocks: SelectedBlocks::from(vec![block]),
        }
    }

    #[test]
    fn renumber_function_handles_all_four_block_and_instruction_density_regimes() {
        // 1. Both dense -> zero-work no-op preserving Arc storage
        let mut both_dense = sample_function(0, 0, 1);
        let before = both_dense.clone();
        renumber_function(&mut both_dense);
        assert!(both_dense.blocks.shares_block_storage(&before.blocks, 0));
        assert!(Arc::ptr_eq(&both_dense.contracts, &before.contracts));

        // 2. Blocks dense, instructions sparse
        let mut sparse_insts = sample_function(0, 10, 20);
        renumber_function(&mut sparse_insts);
        assert_eq!(sparse_insts.entry_block, SelectedBlockId(0));
        assert_eq!(
            sparse_insts.blocks[0].instructions[0].id,
            SelectedInstructionId(0)
        );
        assert_eq!(
            terminator_instruction(&sparse_insts.blocks[0].terminator).id,
            SelectedInstructionId(1)
        );
        assert_eq!(
            sparse_insts.virtual_registers[0].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            }
        );

        // 3. Blocks sparse, instructions dense
        let mut sparse_blocks = sample_function(7, 0, 1);
        renumber_function(&mut sparse_blocks);
        assert_eq!(sparse_blocks.entry_block, SelectedBlockId(0));
        assert_eq!(sparse_blocks.blocks[0].id, SelectedBlockId(0));
        assert_eq!(
            sparse_blocks.blocks[0].instructions[0].id,
            SelectedInstructionId(0)
        );

        // 4. Both sparse + prune_dead_metadata dense fast path
        let mut both_sparse = sample_function(5, 11, 22);
        renumber_function(&mut both_sparse);
        prune_dead_metadata(&mut both_sparse);
        assert!(both_sparse.ids_are_positions());
        assert_eq!(both_sparse.virtual_registers.len(), 1);
    }

    #[test]
    fn dense_id_set_and_renumbering_handle_growth_and_lookups() {
        let mut set = DenseIdSet::with_capacity(8);
        set.insert(0);
        set.insert(130);
        assert!(set.contains(0));
        assert!(set.contains(130));
        assert!(!set.contains(64));
        assert!(!set.contains(500));

        let mut renum = DenseRenumbering::sized([5u32, 12].into_iter());
        renum.assign(5, 0);
        renum.assign(12, 1);
        assert_eq!(renum.get(5), 0);
        assert_eq!(renum.get(12), 1);
    }

    #[test]
    fn prune_dead_metadata_with_register_flags_remaps_surviving_flags() {
        let mut function = sample_function(0, 0, 1);
        let scalar_type = function.virtual_registers[0].scalar_type;
        let class = function.virtual_registers[0].class;
        let contracts = std::sync::Arc::make_mut(&mut function.contracts);
        // Add a dead intermediate register at index 0 and move the live register to index 1.
        contracts.virtual_registers[0].id = VirtualRegisterId(1);
        contracts.virtual_registers.insert(
            0,
            crate::VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type,
                class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(99),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        );
        function.blocks[0].instructions[0].operands[0].virtual_register = VirtualRegisterId(1);

        let mut flags = vec![false, true];
        prune_dead_metadata_with_register_flags(&mut function, &mut flags);
        assert_eq!(function.virtual_registers.len(), 1);
        assert_eq!(function.virtual_registers[0].id, VirtualRegisterId(0));
        assert_eq!(flags, vec![true]);
    }
}
