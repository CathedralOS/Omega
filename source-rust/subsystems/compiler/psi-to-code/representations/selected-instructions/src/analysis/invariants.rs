#![deny(clippy::wildcard_enum_match_arm)]

// Linear-time structural invariant verifier for `SelectedFunction` and `SelectedInstructionPlan`.

use semantic_vocabulary::MachineId;

use crate::analysis::scratch::{SortedScratchSet, StampSet};

use crate::{
    FrameSlotAccess, FrameStorageSlotId, InstructionSlotRef, LocalStorageSlotId,
    OutgoingArgumentSlotId, SelectedAddressBase, SelectedBlockId, SelectedCaseDispatchSource,
    SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionId, SelectedInstructionPlan,
    SelectedStructuralTransport, SelectedValueTransport, VirtualRegisterId, terminator_instruction,
    terminator_successors,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedFunctionInvariantError {
    UnmappedLocalSlot {
        machine: MachineId,
        instruction: SelectedInstructionId,
        slot: LocalStorageSlotId,
    },
    UnmappedOutgoingSlot {
        machine: MachineId,
        instruction: SelectedInstructionId,
        slot: OutgoingArgumentSlotId,
    },
    UnmappedSuccessorLocalSlot {
        machine: MachineId,
        block: SelectedBlockId,
        slot: LocalStorageSlotId,
    },
    DanglingVirtualRegisterOrigin {
        machine: MachineId,
        register: VirtualRegisterId,
        origin_instruction: SelectedInstructionId,
    },
    DanglingBlockParameterOrigin {
        machine: MachineId,
        register: VirtualRegisterId,
        origin_block: SelectedBlockId,
    },
    UndeclaredVirtualRegister {
        machine: MachineId,
        instruction: SelectedInstructionId,
        register: VirtualRegisterId,
    },
    UndefinedVirtualRegisterUse {
        machine: MachineId,
        instruction: SelectedInstructionId,
        register: VirtualRegisterId,
    },
    UndeclaredEdgeVirtualRegister {
        machine: MachineId,
        block: SelectedBlockId,
        register: VirtualRegisterId,
    },
    UndefinedEdgeVirtualRegisterUse {
        machine: MachineId,
        block: SelectedBlockId,
        register: VirtualRegisterId,
    },
    InvalidSelectedValueRanges {
        machine: MachineId,
        reason: &'static str,
    },
}

impl std::fmt::Display for SelectedFunctionInvariantError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "selected function invariant violated: {self:?}")
    }
}

impl std::error::Error for SelectedFunctionInvariantError {}

/// Reusable scratch storage for `verify_selected_plan_invariants_with_scratch`
/// and `verify_selected_function_invariants_with_scratch`.
///
/// Allocate once per plan (or per Rayon worker) and pass across functions to
/// avoid per-function heap allocations and hashing.
#[derive(Debug, Default)]
pub struct SelectedInvariantScratch {
    local_slots: SortedScratchSet<LocalStorageSlotId>, // Populated only when a function has > 8 local slots; smaller lists scan linearly.
    outgoing_slots: SortedScratchSet<OutgoingArgumentSlotId>, // Populated only when a function has > 8 outgoing slots.
    live_blocks: StampSet, // Populated only when `!function.ids_are_positions()`.
    live_insts: StampSet,  // Populated lazily if instruction IDs stop being contiguous `0..N`.
    declared_vregs: StampSet, // Populated only when `!function.ids_are_positions()`.
    defined_vregs: StampSet, // Entry-defined registers plus every instruction/edge def seen in Pass 1.
    referenced_vregs: StampSet, // Registers named by any instruction operand or edge transport.
    deferred_reads: Vec<u32>, // Registers read in Pass 1 before a def was seen (e.g. non-RPO block order); rechecked after Pass 2 so valid functions skip cold Pass 3.
}

impl SelectedInvariantScratch {
    pub fn new() -> Self {
        Self::default()
    }

    fn reset(&mut self) {
        self.local_slots.clear();
        self.outgoing_slots.clear();
        self.live_blocks.clear();
        self.live_insts.clear();
        self.declared_vregs.clear();
        self.defined_vregs.clear();
        self.referenced_vregs.clear();
        self.deferred_reads.clear();
    }
}

/// Verifies structural invariants for every function in a `SelectedInstructionPlan`
/// in O(N) linear time, reusing a single scratch workspace across functions.
pub fn verify_selected_plan_invariants(
    plan: &SelectedInstructionPlan,
) -> Result<(), SelectedFunctionInvariantError> {
    let mut scratch = SelectedInvariantScratch::new();
    verify_selected_plan_invariants_with_scratch(plan, &mut scratch)
}

/// Verifies structural invariants for every function in a `SelectedInstructionPlan`
/// using caller-owned reusable scratch storage.
pub fn verify_selected_plan_invariants_with_scratch(
    plan: &SelectedInstructionPlan,
    scratch: &mut SelectedInvariantScratch,
) -> Result<(), SelectedFunctionInvariantError> {
    for function in &plan.functions {
        verify_selected_function_invariants_with_scratch(function, scratch)?;
    }
    verify_selected_plan_value_ranges(plan)
}

fn verify_selected_plan_value_ranges(
    plan: &SelectedInstructionPlan,
) -> Result<(), SelectedFunctionInvariantError> {
    let range_entries = plan.contracts.all_selected_value_ranges();
    if let Some(pair) = range_entries
        .windows(2)
        .find(|window| window[0].0 >= window[1].0)
    {
        return Err(SelectedFunctionInvariantError::InvalidSelectedValueRanges {
            machine: pair[1].0,
            reason: "selected value range entries are unordered or duplicated by machine",
        });
    }
    for (machine, ranges) in range_entries {
        ranges.verify_invariants().map_err(|reason| {
            SelectedFunctionInvariantError::InvalidSelectedValueRanges {
                machine: *machine,
                reason,
            }
        })?;
    }
    for function in &plan.functions {
        if let Some(ranges) = plan.contracts.selected_value_ranges(function.machine) {
            verify_selected_function_value_ranges(function, ranges)?;
        }
    }
    Ok(())
}

/// Verifies Stage-05 `SelectedValueRanges` structural invariants and exact
/// register/block bounds against `function`.
pub fn verify_selected_function_value_ranges(
    function: &SelectedFunction,
    ranges: &crate::SelectedValueRanges,
) -> Result<(), SelectedFunctionInvariantError> {
    ranges.verify_for_function(function).map_err(|reason| {
        SelectedFunctionInvariantError::InvalidSelectedValueRanges {
            machine: function.machine,
            reason,
        }
    })
}

/// Verifies structural invariants only for functions in `plan` whose
/// `Arc<SelectedFunction>` storage changed relative to an already-verified
/// `baseline` plan, skipping unchanged pages and functions in O(1).
pub fn verify_selected_plan_invariants_delta(
    plan: &SelectedInstructionPlan,
    baseline: &SelectedInstructionPlan,
) -> Result<(), SelectedFunctionInvariantError> {
    let mut scratch = SelectedInvariantScratch::new();
    plan.functions
        .try_for_each_changed_since(&baseline.functions, |function| {
            verify_selected_function_invariants_with_scratch(function, &mut scratch)?;
            if let Some(ranges) = plan.contracts.selected_value_ranges(function.machine) {
                verify_selected_function_value_ranges(function, ranges)?;
            }
            Ok(())
        })?;
    if !std::sync::Arc::ptr_eq(&plan.contracts, &baseline.contracts) {
        verify_selected_plan_value_ranges(plan)?;
    }
    Ok(())
}

/// Verifies structural invariants for a single `SelectedFunction` in O(N) linear time.
pub fn verify_selected_function_invariants(
    function: &SelectedFunction,
) -> Result<(), SelectedFunctionInvariantError> {
    let mut scratch = SelectedInvariantScratch::new();
    verify_selected_function_invariants_with_scratch(function, &mut scratch)
}

/// Verifies structural invariants for a single `SelectedFunction` in O(N) linear
/// time using reusable scratch storage (zero per-function allocations once warmed).
pub fn verify_selected_function_invariants_with_scratch(
    function: &SelectedFunction,
    scratch: &mut SelectedInvariantScratch,
) -> Result<(), SelectedFunctionInvariantError> {
    scratch.reset();
    let machine = function.machine;

    let use_local_scratch = function.local_storage_slots.len() > 8;
    if use_local_scratch {
        scratch
            .local_slots
            .reset_from(function.local_storage_slots.iter().map(|slot| slot.id));
    }
    let use_outgoing_scratch = function.outgoing_arguments.len() > 8;
    if use_outgoing_scratch {
        scratch
            .outgoing_slots
            .reset_from(function.outgoing_arguments.iter().map(|slot| slot.id));
    }

    let dense = function.ids_are_positions();
    let block_count = function.blocks.len();
    let vreg_count = function.virtual_registers.len();

    if !dense {
        for block in &function.blocks {
            scratch.live_blocks.insert(block.id.0);
        }
        for virtual_register in &function.virtual_registers {
            scratch.declared_vregs.insert(virtual_register.id.0);
        }
    }

    scratch.defined_vregs.prepare_len(vreg_count);
    scratch.referenced_vregs.prepare_len(vreg_count);

    let mut instruction_ids_contiguous = true;
    let mut seen_insts = 0usize;

    // Indirect-return ABI pointers carry `entry_fixed_view: Some(...)` with an
    // `AbiTransport` or `InstructionScratch` origin, so any register with an
    // entry fixed view is live-in at function entry alongside entry origins.
    for virtual_register in &function.virtual_registers {
        if virtual_register.origin.is_entry_defined() || virtual_register.entry_fixed_view.is_some()
        {
            scratch.defined_vregs.insert(virtual_register.id.0);
        }
    }

    let has_local_slot = |slot: LocalStorageSlotId, scratch: &SelectedInvariantScratch| -> bool {
        if use_local_scratch {
            scratch.local_slots.contains(&slot)
        } else {
            function
                .local_storage_slots
                .iter()
                .any(|declared| declared.id == slot)
        }
    };
    let has_outgoing_slot =
        |slot: OutgoingArgumentSlotId, scratch: &SelectedInvariantScratch| -> bool {
            if use_outgoing_scratch {
                scratch.outgoing_slots.contains(&slot)
            } else {
                function
                    .outgoing_arguments
                    .iter()
                    .any(|declared| declared.id == slot)
            }
        };

    let is_declared = |reg: VirtualRegisterId, scratch: &SelectedInvariantScratch| -> bool {
        if dense {
            (reg.0 as usize) < vreg_count
        } else {
            scratch.declared_vregs.contains(reg.0)
        }
    };
    let mut any_undeclared = false;

    // Pass 1: check all frame/local slots via exhaustive `slot_ref()`, record
    // live instruction IDs, mark all vreg definitions and references, and track
    // whether any vreg is undeclared or read before its definition so valid
    // functions can skip the cold Pass 3 walk completely.
    for block in &function.blocks {
        let term = terminator_instruction(&block.terminator);
        for instruction in block.instructions.iter().chain(std::iter::once(term)) {
            if instruction_ids_contiguous {
                if instruction.id.0 as usize != seen_insts {
                    instruction_ids_contiguous = false;
                    scratch.live_insts.prepare_len(seen_insts + 1);
                    for previous_index in 0..seen_insts {
                        scratch.live_insts.insert(previous_index as u32);
                    }
                    scratch.live_insts.insert(instruction.id.0);
                }
            } else {
                scratch.live_insts.insert(instruction.id.0);
            }
            seen_insts += 1;
            if let Some(slot_ref) = instruction.kind.slot_ref() {
                match slot_ref {
                    InstructionSlotRef::Frame(FrameSlotAccess { slot, .. }) => match slot {
                        FrameStorageSlotId::Local(local) => {
                            if !has_local_slot(local, scratch) {
                                return Err(SelectedFunctionInvariantError::UnmappedLocalSlot {
                                    machine,
                                    instruction: instruction.id,
                                    slot: local,
                                });
                            }
                        }
                        FrameStorageSlotId::Outgoing(outgoing) => {
                            if !has_outgoing_slot(outgoing, scratch) {
                                return Err(SelectedFunctionInvariantError::UnmappedOutgoingSlot {
                                    machine,
                                    instruction: instruction.id,
                                    slot: outgoing,
                                });
                            }
                        }
                        FrameStorageSlotId::Incoming { .. }
                        | FrameStorageSlotId::ActivationBase => {}
                    },
                    InstructionSlotRef::DedicatedLocal { slot, .. } => {
                        if !has_local_slot(slot, scratch) {
                            return Err(SelectedFunctionInvariantError::UnmappedLocalSlot {
                                machine,
                                instruction: instruction.id,
                                slot,
                            });
                        }
                    }
                }
            }
            for operand in &instruction.operands {
                let reg = operand.virtual_register;
                scratch.referenced_vregs.insert(reg.0);
                if !is_declared(reg, scratch) {
                    any_undeclared = true;
                }
                if operand.access.writes() {
                    scratch.defined_vregs.insert(reg.0);
                }
                if operand.access.reads() && !scratch.defined_vregs.contains(reg.0) {
                    scratch.deferred_reads.push(reg.0);
                }
            }
        }

        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    scratch.referenced_vregs.insert(argument.0);
                    scratch.referenced_vregs.insert(parameter.0);
                    if !is_declared(argument, scratch) || !is_declared(parameter, scratch) {
                        any_undeclared = true;
                    }
                    scratch.defined_vregs.insert(parameter.0);
                    if !scratch.defined_vregs.contains(argument.0) {
                        scratch.deferred_reads.push(argument.0);
                    }
                }
            }
            for sb in &succ.structural_bindings {
                match sb.transport {
                    SelectedStructuralTransport::Address {
                        base, destination, ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base, destination, ..
                    } => {
                        if !has_local_slot(destination, scratch) {
                            return Err(
                                SelectedFunctionInvariantError::UnmappedSuccessorLocalSlot {
                                    machine,
                                    block: block.id,
                                    slot: destination,
                                },
                            );
                        }
                        match base {
                            SelectedAddressBase::Local(slot) => {
                                if !has_local_slot(slot, scratch) {
                                    return Err(
                                        SelectedFunctionInvariantError::UnmappedSuccessorLocalSlot {
                                            machine,
                                            block: block.id,
                                            slot,
                                        },
                                    );
                                }
                            }
                            SelectedAddressBase::Register(reg) => {
                                scratch.referenced_vregs.insert(reg.0);
                                if !is_declared(reg, scratch) {
                                    any_undeclared = true;
                                }
                                if !scratch.defined_vregs.contains(reg.0) {
                                    scratch.deferred_reads.push(reg.0);
                                }
                            }
                        }
                    }
                    SelectedStructuralTransport::WholeValue {
                        argument,
                        destination,
                        ..
                    } => {
                        scratch.referenced_vregs.insert(argument.0);
                        if !is_declared(argument, scratch) {
                            any_undeclared = true;
                        }
                        if !scratch.defined_vregs.contains(argument.0) {
                            scratch.deferred_reads.push(argument.0);
                        }
                        if !has_local_slot(destination, scratch) {
                            return Err(
                                SelectedFunctionInvariantError::UnmappedSuccessorLocalSlot {
                                    machine,
                                    block: block.id,
                                    slot: destination,
                                },
                            );
                        }
                    }
                    SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                match case.source {
                    SelectedCaseDispatchSource::Local { slot } => {
                        if !has_local_slot(slot, scratch) {
                            return Err(
                                SelectedFunctionInvariantError::UnmappedSuccessorLocalSlot {
                                    machine,
                                    block: block.id,
                                    slot,
                                },
                            );
                        }
                    }
                    SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                        scratch.referenced_vregs.insert(pointer.0);
                        if !is_declared(pointer, scratch) {
                            any_undeclared = true;
                        }
                        if !scratch.defined_vregs.contains(pointer.0) {
                            scratch.deferred_reads.push(pointer.0);
                        }
                    }
                }
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            scratch.referenced_vregs.insert(argument.0);
                            scratch.referenced_vregs.insert(parameter.0);
                            if !is_declared(argument, scratch) || !is_declared(parameter, scratch) {
                                any_undeclared = true;
                            }
                            scratch.defined_vregs.insert(parameter.0);
                            if !scratch.defined_vregs.contains(argument.0) {
                                scratch.deferred_reads.push(argument.0);
                            }
                        }
                        SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                            scratch.referenced_vregs.insert(parameter.0);
                            if !is_declared(parameter, scratch) {
                                any_undeclared = true;
                            }
                            scratch.defined_vregs.insert(parameter.0);
                        }
                        SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }

    // Pass 2: verify every referenced VirtualRegisterOrigin points to a live
    // instruction or block. Unreferenced tombstone entries left in
    // `virtual_registers` after spill/elision keep dense vreg indices stable
    // and cannot affect allocation or code emission.
    for virtual_register in &function.virtual_registers {
        if !scratch.referenced_vregs.contains(virtual_register.id.0) {
            continue;
        }
        if let Some(inst_id) = virtual_register.origin.origin_instruction() {
            let exists = if instruction_ids_contiguous {
                (inst_id.0 as usize) < seen_insts
            } else {
                scratch.live_insts.contains(inst_id.0)
            };
            if !exists {
                return Err(
                    SelectedFunctionInvariantError::DanglingVirtualRegisterOrigin {
                        machine,
                        register: virtual_register.id,
                        origin_instruction: inst_id,
                    },
                );
            }
        }
        if let Some(block_id) = virtual_register.origin.origin_block() {
            let exists = if dense {
                (block_id.0 as usize) < block_count
            } else {
                scratch.live_blocks.contains(block_id.0)
            };
            if !exists {
                return Err(
                    SelectedFunctionInvariantError::DanglingBlockParameterOrigin {
                        machine,
                        register: virtual_register.id,
                        origin_block: block_id,
                    },
                );
            }
        }
    }

    if !any_undeclared
        && scratch
            .deferred_reads
            .iter()
            .all(|&reg| scratch.defined_vregs.contains(reg))
    {
        return Ok(());
    }

    find_vreg_invariant_error(function, scratch, dense, vreg_count)
}

#[cold]
fn find_vreg_invariant_error(
    function: &SelectedFunction,
    scratch: &SelectedInvariantScratch,
    dense: bool,
    vreg_count: usize,
) -> Result<(), SelectedFunctionInvariantError> {
    let machine = function.machine;
    let is_declared = |reg: VirtualRegisterId| -> bool {
        if dense {
            (reg.0 as usize) < vreg_count
        } else {
            scratch.declared_vregs.contains(reg.0)
        }
    };
    let is_defined = |reg: VirtualRegisterId| -> bool { scratch.defined_vregs.contains(reg.0) };

    // Cold Pass 3: locate the first undeclared or undefined virtual register
    // with exact instruction/block attribution.
    for block in &function.blocks {
        let term = terminator_instruction(&block.terminator);
        for instruction in block.instructions.iter().chain(std::iter::once(term)) {
            for operand in &instruction.operands {
                if !is_declared(operand.virtual_register) {
                    return Err(SelectedFunctionInvariantError::UndeclaredVirtualRegister {
                        machine,
                        instruction: instruction.id,
                        register: operand.virtual_register,
                    });
                }
                if operand.access.reads() && !is_defined(operand.virtual_register) {
                    return Err(
                        SelectedFunctionInvariantError::UndefinedVirtualRegisterUse {
                            machine,
                            instruction: instruction.id,
                            register: operand.virtual_register,
                        },
                    );
                }
            }
        }

        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if !is_declared(argument) {
                        return Err(
                            SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                machine,
                                block: block.id,
                                register: argument,
                            },
                        );
                    }
                    if !is_declared(parameter) {
                        return Err(
                            SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                machine,
                                block: block.id,
                                register: parameter,
                            },
                        );
                    }
                    if !is_defined(argument) {
                        return Err(
                            SelectedFunctionInvariantError::UndefinedEdgeVirtualRegisterUse {
                                machine,
                                block: block.id,
                                register: argument,
                            },
                        );
                    }
                }
            }
            for sb in &succ.structural_bindings {
                let used = match sb.transport {
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::WholeValue { argument: reg, .. } => Some(reg),
                    SelectedStructuralTransport::Address { .. }
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::Unused => None,
                };
                if let Some(reg) = used {
                    if !is_declared(reg) {
                        return Err(
                            SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                machine,
                                block: block.id,
                                register: reg,
                            },
                        );
                    }
                    if !is_defined(reg) {
                        return Err(
                            SelectedFunctionInvariantError::UndefinedEdgeVirtualRegisterUse {
                                machine,
                                block: block.id,
                                register: reg,
                            },
                        );
                    }
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    if !is_declared(pointer) {
                        return Err(
                            SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                machine,
                                block: block.id,
                                register: pointer,
                            },
                        );
                    }
                    if !is_defined(pointer) {
                        return Err(
                            SelectedFunctionInvariantError::UndefinedEdgeVirtualRegisterUse {
                                machine,
                                block: block.id,
                                register: pointer,
                            },
                        );
                    }
                }
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if !is_declared(argument) {
                                return Err(
                                    SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                        machine,
                                        block: block.id,
                                        register: argument,
                                    },
                                );
                            }
                            if !is_declared(parameter) {
                                return Err(
                                    SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                        machine,
                                        block: block.id,
                                        register: parameter,
                                    },
                                );
                            }
                            if !is_defined(argument) {
                                return Err(
                                    SelectedFunctionInvariantError::UndefinedEdgeVirtualRegisterUse {
                                        machine,
                                        block: block.id,
                                        register: argument,
                                    },
                                );
                            }
                        }
                        SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                            if !is_declared(parameter) {
                                return Err(
                                    SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                        machine,
                                        block: block.id,
                                        register: parameter,
                                    },
                                );
                            }
                        }
                        SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ScalarType, ValueId};

    use super::*;
    use crate::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionKind, SelectedInstructionProvenance,
        SelectedLocalStorageSlot, SelectedOperand, SelectedTerminator, VirtualRegister,
        VirtualRegisterOrigin,
    };

    fn test_machine() -> MachineId {
        MachineId::new(1).expect("nonzero machine")
    }

    fn test_constraint() -> RegisterConstraintKey {
        RegisterConstraintKey::instruction(1)
    }

    fn minimal_function() -> SelectedFunction {
        let machine = test_machine();
        let entry_block = SelectedBlockId(0);
        let slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        };
        let v0 = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).expect("nonzero value"),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let load = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            },
            constraint: test_constraint(),
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Def,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let ret = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ReturnScalar,
            constraint: test_constraint(),
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Use,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: crate::StackSlotReason::for_test_slot(slot),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![v0],
            }),
            entry_block,
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: entry_block,
                origin: SelectedBlockOrigin::Source(BlockId::new(1).expect("nonzero block")),
                instructions: vec![load],
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(1).expect("nonzero edge"),
                },
            }]),
        }
    }

    #[test]
    fn valid_function_passes_invariants() {
        let function = minimal_function();
        assert_eq!(verify_selected_function_invariants(&function), Ok(()));
    }

    #[test]
    fn catches_unmapped_frame_storage_slot() {
        let mut function = minimal_function();
        let bogus_slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(99),
        };
        function.blocks[0].instructions[0].kind = SelectedInstructionKind::Load64Frame {
            slot: FrameStorageSlotId::Local(bogus_slot).into(),
            byte_offset: 0,
        };
        assert_eq!(
            verify_selected_function_invariants(&function),
            Err(SelectedFunctionInvariantError::UnmappedLocalSlot {
                machine: test_machine(),
                instruction: SelectedInstructionId(0),
                slot: bogus_slot,
            })
        );
    }

    #[test]
    fn catches_dangling_vreg_origin() {
        let mut function = minimal_function();
        Arc::make_mut(&mut function.contracts).virtual_registers[0].origin =
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(42),
                source_value: ValueId::new(1).expect("nonzero value"),
            };
        assert_eq!(
            verify_selected_function_invariants(&function),
            Err(
                SelectedFunctionInvariantError::DanglingVirtualRegisterOrigin {
                    machine: test_machine(),
                    register: VirtualRegisterId(0),
                    origin_instruction: SelectedInstructionId(42),
                }
            )
        );
    }

    #[test]
    fn catches_undefined_vreg_use() {
        let mut function = minimal_function();
        // Replace the defining load with an instruction that does not define v0.
        function.blocks[0].instructions[0] = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CopyI64,
            constraint: test_constraint(),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        assert_eq!(
            verify_selected_function_invariants(&function),
            Err(
                SelectedFunctionInvariantError::UndefinedVirtualRegisterUse {
                    machine: test_machine(),
                    instruction: SelectedInstructionId(1),
                    register: VirtualRegisterId(0),
                }
            )
        );
    }

    #[test]
    fn accepts_entry_fixed_view_abi_transport_as_entry_defined() {
        let mut function = minimal_function();
        // Indirect aggregate-return pointers arrive live-in at entry with
        // `AbiTransport` origin and `entry_fixed_view: Some(...)`, with no
        // defining instruction inside the function body.
        function.blocks[0].instructions[0] = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CopyI64,
            constraint: test_constraint(),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.virtual_registers[0].origin = VirtualRegisterOrigin::AbiTransport {
            instruction: SelectedInstructionId(0),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            byte_offset: 0,
        };
        contracts.virtual_registers[0].entry_fixed_view = Some(register_model::RegisterViewId(8));
        assert_eq!(verify_selected_function_invariants(&function), Ok(()));

        // Negative control: clearing `entry_fixed_view` must reject the same
        // undefined `AbiTransport` use.
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.virtual_registers[0].entry_fixed_view = None;
        assert_eq!(
            verify_selected_function_invariants(&function),
            Err(
                SelectedFunctionInvariantError::UndefinedVirtualRegisterUse {
                    machine: test_machine(),
                    instruction: SelectedInstructionId(1),
                    register: VirtualRegisterId(0),
                }
            )
        );
    }

    #[test]
    fn handles_non_contiguous_instruction_ids_when_blocks_and_vregs_are_dense() {
        let mut function = minimal_function();
        // Blocks and vregs remain dense (`ids_are_positions() == true`), while
        // instruction IDs have a gap (for example after spill/reload insertion).
        function.blocks[0].instructions[0].id = SelectedInstructionId(10);
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.virtual_registers[0].origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(10),
            source_value: ValueId::new(1).unwrap(),
        };
        assert!(function.ids_are_positions());
        assert_eq!(verify_selected_function_invariants(&function), Ok(()));

        // Negative control: an origin ID inside the gap (`0 < total_insts`) is
        // not a live instruction and must still be rejected.
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.virtual_registers[0].origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(0),
            source_value: ValueId::new(1).unwrap(),
        };
        assert_eq!(
            verify_selected_function_invariants(&function),
            Err(
                SelectedFunctionInvariantError::DanglingVirtualRegisterOrigin {
                    machine: test_machine(),
                    register: VirtualRegisterId(0),
                    origin_instruction: SelectedInstructionId(0),
                }
            )
        );
    }

    #[test]
    fn skips_unreferenced_tombstone_vreg_origins_from_elided_instructions() {
        let mut function = minimal_function();
        let contracts = Arc::make_mut(&mut function.contracts);
        let scalar_type = contracts.virtual_registers[0].scalar_type;
        let dead_id = VirtualRegisterId(contracts.virtual_registers.len() as u32);
        contracts.virtual_registers.push(VirtualRegister {
            id: dead_id,
            scalar_type,
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(99),
                source_value: ValueId::new(2).expect("nonzero value"),
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        assert_eq!(verify_selected_function_invariants(&function), Ok(()));
    }

    #[test]
    fn is_entry_register_recognizes_reanchored_indirect_return_abi_transport() {
        let mut function = minimal_function();
        let result_place = semantic_vocabulary::PlaceId::new(1).expect("nonzero place");
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.structural = Some(target_vocabulary::LegalizedStructuralContract {
            result: Some(terminal_psi::StructuralResultDeclaration {
                place: result_place,
                structural_type: semantic_vocabulary::StructuralTypeId::new(1)
                    .expect("nonzero structural type"),
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                reference_sources: Vec::new().into(),
            }),
            structural_types: Vec::new().into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        });
        // Re-anchored to instruction 1 (e.g. after aegraph folds instruction 0).
        let reanchored = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: contracts.virtual_registers[0].scalar_type,
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(1),
                place: result_place,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: Some(register_model::RegisterViewId(16)),
        };
        assert!(function.is_entry_register(&reanchored));

        // Negative control: without `entry_fixed_view`, it is not an entry register.
        let mut non_entry = reanchored.clone();
        non_entry.entry_fixed_view = None;
        assert!(!function.is_entry_register(&non_entry));

        // Negative control: a different place is not the function's indirect return.
        let mut wrong_place = reanchored;
        wrong_place.origin = VirtualRegisterOrigin::AbiTransport {
            instruction: SelectedInstructionId(1),
            place: semantic_vocabulary::PlaceId::new(2).expect("nonzero place"),
            byte_offset: 0,
        };
        assert!(!function.is_entry_register(&wrong_place));
    }

    #[test]
    fn deferred_reads_and_error_precedence_match_full_pass3() {
        let mut scratch = SelectedInvariantScratch::new();

        // Block 0 reads v0 (ReturnScalar) before Block 1 defines v0 (Load64Frame),
        // exercising `deferred_reads` resolution without falling into Pass 3.
        let mut reordered = minimal_function();
        let def_instruction = reordered.blocks[0].instructions.remove(0);
        let second_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).expect("nonzero block")),
            instructions: vec![def_instruction],
            terminator: reordered.blocks[0].terminator.clone(),
        };
        reordered.blocks.push(second_block);
        assert_eq!(
            verify_selected_function_invariants_with_scratch(&reordered, &mut scratch),
            Ok(())
        );
        assert!(!scratch.deferred_reads.is_empty());

        // Reusing the same scratch on a normal forward-SSA function resets
        // `deferred_reads` cleanly.
        let valid = minimal_function();
        assert_eq!(
            verify_selected_function_invariants_with_scratch(&valid, &mut scratch),
            Ok(())
        );
        assert!(scratch.deferred_reads.is_empty());

        // Negative twin 1: drop the later def -> cold Pass 3 reports exact undefined use.
        let mut undefined = reordered.clone();
        undefined.blocks[1].instructions.clear();
        let contracts = Arc::make_mut(&mut undefined.contracts);
        // Use a live non-entry origin (`AbiTransport` without `entry_fixed_view`) so
        // Pass 2 succeeds and Pass 3 reports the undefined read on instruction 1.
        contracts.virtual_registers[0].origin = VirtualRegisterOrigin::AbiTransport {
            instruction: SelectedInstructionId(1),
            place: semantic_vocabulary::PlaceId::new(1).expect("nonzero place"),
            byte_offset: 0,
        };
        assert_eq!(
            verify_selected_function_invariants_with_scratch(&undefined, &mut scratch),
            Err(
                SelectedFunctionInvariantError::UndefinedVirtualRegisterUse {
                    machine: test_machine(),
                    instruction: SelectedInstructionId(1),
                    register: VirtualRegisterId(0),
                }
            )
        );

        // Negative twin 2: both a Pass 2 dangling origin AND a Pass 3 undeclared vreg
        // exist -> Pass 2 error still takes precedence over Pass 3.
        let mut both_errors = minimal_function();
        {
            let contracts = Arc::make_mut(&mut both_errors.contracts);
            contracts.virtual_registers[0].origin = VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(99),
                source_value: ValueId::new(1).expect("nonzero value"),
            };
        }
        both_errors.blocks[0].instructions[0]
            .operands
            .push(SelectedOperand {
                operand: 1,
                virtual_register: VirtualRegisterId(77),
                access: RegisterOperandAccess::Use,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            });
        assert_eq!(
            verify_selected_function_invariants_with_scratch(&both_errors, &mut scratch),
            Err(
                SelectedFunctionInvariantError::DanglingVirtualRegisterOrigin {
                    machine: test_machine(),
                    register: VirtualRegisterId(0),
                    origin_instruction: SelectedInstructionId(99),
                }
            )
        );
    }
}
