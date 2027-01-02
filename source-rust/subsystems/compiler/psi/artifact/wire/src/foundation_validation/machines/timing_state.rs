//! Independent Terminal Psi timing-state verifier (`wiki/spec/terminal-psi/product.md#secret-data`,
//! `wiki/spec/language/assembly.md#checked-timing-state`,
//! `wiki/spec/resources/suspension.md#processor-timing-state`).
//!
//! Runs during canonical module foundation validation (`validate_module_foundations`)
//! whenever a machine contains explicit AArch64 `PSTATE.DIT` or `sb` operations
//! (`RegisterAccessEvent::{Aarch64ReadDit, Aarch64EnableDit, Aarch64RestoreDit,
//! Aarch64SpeculationBarrier}`). Rejects tampered or malformed saved `.psi`
//! artifacts fail-closed without relying on source compilation:
//! - `Aarch64ReadDit` creates a unique save identity bound to its `u64` result `ValueId`;
//!   a read alone opens no restoration obligation.
//! - `Aarch64EnableDit` requires a live, unconsumed, non-active save `ValueId` and opens
//!   a LIFO interval (`synchronized = false`).
//! - `Aarch64SpeculationBarrier` completes synchronization on all open intervals.
//! - `Aarch64RestoreDit { value }` must consume the live, unconsumed save of the innermost
//!   open interval exactly once; arbitrary scalar `u64` values or copies of already-consumed
//!   saves cannot forge restoration rights.
//! - Secret-touching or computational/memory operations inside an open interval require
//!   prior `Aarch64SpeculationBarrier` synchronization.
//! - Opaque `BoundaryCall` and suspending calls (`may_suspend`) are forbidden while an
//!   owned DIT interval is open.
//! - Non-terminal exits (`Return`, `ReturnUnit`, `ReturnStructural`) require all owned
//!   intervals restored; CFG joins require identical open interval stacks with intersected
//!   synchronization and live-save provenance.

use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::{BlockId, ValueId};
use std::collections::VecDeque;
use terminal_psi::{
    OperationKind, OperationResult, RegisterAccessEvent, TerminalMachine, TerminalModule,
    Terminator,
};

const MAX_OPEN_INTERVALS: usize = 16;
const MAX_LIVE_SAVES: usize = 64;
const MAX_CONSUMED_SAVES: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
struct OpenInterval {
    save_id: u32,
    synchronized: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct BlockTimingState {
    active_stack: [OpenInterval; MAX_OPEN_INTERVALS],
    active_len: usize,
    live_saves: [(u64, u32); MAX_LIVE_SAVES],
    live_len: usize,
    consumed_saves: [u32; MAX_CONSUMED_SAVES],
    consumed_len: usize,
}

impl BlockTimingState {
    fn new() -> Self {
        Self {
            active_stack: [OpenInterval {
                save_id: 0,
                synchronized: false,
            }; MAX_OPEN_INTERVALS],
            active_len: 0,
            live_saves: [(0, 0); MAX_LIVE_SAVES],
            live_len: 0,
            consumed_saves: [0; MAX_CONSUMED_SAVES],
            consumed_len: 0,
        }
    }

    fn active_slice(&self) -> &[OpenInterval] {
        &self.active_stack[..self.active_len]
    }

    fn push_interval(&mut self, entry: OpenInterval) -> Result<(), CodecError> {
        if self.active_len >= MAX_OPEN_INTERVALS {
            return malformed("nested AArch64 DIT timing intervals exceed static capacity");
        }
        self.active_stack[self.active_len] = entry;
        self.active_len += 1;
        Ok(())
    }

    fn pop_interval(&mut self) -> Option<OpenInterval> {
        if self.active_len == 0 {
            return None;
        }
        self.active_len -= 1;
        Some(self.active_stack[self.active_len])
    }

    fn live_save_of(&self, value: ValueId) -> Option<u32> {
        let raw = value.get();
        self.live_saves[..self.live_len]
            .iter()
            .find_map(|&(id, save_id)| (id == raw).then_some(save_id))
    }

    fn bind_live_save(&mut self, value: ValueId, save_id: u32) -> Result<(), CodecError> {
        let raw = value.get();
        for entry in &mut self.live_saves[..self.live_len] {
            if entry.0 == raw {
                entry.1 = save_id;
                return Ok(());
            }
        }
        if self.live_len >= MAX_LIVE_SAVES {
            return malformed("simultaneous live AArch64 DIT saves exceed static capacity");
        }
        self.live_saves[self.live_len] = (raw, save_id);
        self.live_len += 1;
        Ok(())
    }

    fn remove_live_save_value(&mut self, value: ValueId) {
        let raw = value.get();
        let mut write = 0usize;
        for read in 0..self.live_len {
            if self.live_saves[read].0 != raw {
                self.live_saves[write] = self.live_saves[read];
                write += 1;
            }
        }
        self.live_len = write;
    }

    fn is_consumed(&self, save_id: u32) -> bool {
        self.consumed_saves[..self.consumed_len].contains(&save_id)
    }

    fn mark_consumed(&mut self, save_id: u32) -> Result<(), CodecError> {
        if !self.is_consumed(save_id) {
            if self.consumed_len >= MAX_CONSUMED_SAVES {
                return malformed("consumed AArch64 DIT saves exceed static capacity");
            }
            self.consumed_saves[self.consumed_len] = save_id;
            self.consumed_len += 1;
        }
        let mut write = 0usize;
        for read in 0..self.live_len {
            if self.live_saves[read].1 != save_id {
                self.live_saves[write] = self.live_saves[read];
                write += 1;
            }
        }
        self.live_len = write;
        Ok(())
    }

    fn latest_enable_candidate(&self) -> Option<u32> {
        self.live_saves[..self.live_len]
            .iter()
            .map(|&(_, id)| id)
            .filter(|id| {
                !self.is_consumed(*id)
                    && !self.active_slice().iter().any(|entry| entry.save_id == *id)
            })
            .max()
    }

    fn is_unsynchronized_open(&self) -> bool {
        self.active_slice()
            .last()
            .is_some_and(|top| !top.synchronized)
    }

    fn join_from(&mut self, incoming: &Self) -> Result<bool, CodecError> {
        if self.active_len != incoming.active_len
            || self
                .active_slice()
                .iter()
                .zip(incoming.active_slice())
                .any(|(left, right)| left.save_id != right.save_id)
        {
            return malformed(
                "timing-state join merges mismatched owned AArch64 DIT obligation stacks",
            );
        }
        let mut changed = false;
        for (existing, other) in self.active_stack[..self.active_len]
            .iter_mut()
            .zip(incoming.active_slice())
        {
            let merged_sync = existing.synchronized && other.synchronized;
            if existing.synchronized != merged_sync {
                existing.synchronized = merged_sync;
                changed = true;
            }
        }
        let before_saves = self.live_len;
        let mut write = 0usize;
        for read in 0..self.live_len {
            let (raw_val, id) = self.live_saves[read];
            let incoming_matches = incoming.live_saves[..incoming.live_len]
                .iter()
                .any(|&(inc_val, inc_id)| inc_val == raw_val && inc_id == id);
            if incoming_matches {
                self.live_saves[write] = (raw_val, id);
                write += 1;
            }
        }
        self.live_len = write;
        if self.live_len != before_saves {
            changed = true;
        }
        for &consumed in &incoming.consumed_saves[..incoming.consumed_len] {
            if !self.is_consumed(consumed) {
                if self.consumed_len >= MAX_CONSUMED_SAVES {
                    return malformed("consumed AArch64 DIT saves exceed static capacity");
                }
                self.consumed_saves[self.consumed_len] = consumed;
                self.consumed_len += 1;
                changed = true;
            }
        }
        Ok(changed)
    }
}

fn operation_has_aarch64_timing_event(kind: &OperationKind) -> bool {
    matches!(
        kind,
        OperationKind::RegisterAccess {
            event: RegisterAccessEvent::Aarch64ReadDit
                | RegisterAccessEvent::Aarch64EnableDit
                | RegisterAccessEvent::Aarch64RestoreDit { .. }
                | RegisterAccessEvent::Aarch64SpeculationBarrier,
            ..
        }
    )
}

fn is_computational_or_memory_op(kind: &OperationKind) -> bool {
    !matches!(
        kind,
        OperationKind::RegisterAccess {
            event: RegisterAccessEvent::Aarch64ReadDit
                | RegisterAccessEvent::Aarch64EnableDit
                | RegisterAccessEvent::Aarch64RestoreDit { .. }
                | RegisterAccessEvent::Aarch64SpeculationBarrier
                | RegisterAccessEvent::CpuNop
                | RegisterAccessEvent::CpuPause,
            ..
        } | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::CpuSupports { .. }
            | OperationKind::EstablishZeroedStructural {}
            | OperationKind::EstablishStructuralLocal {}
    )
}

fn collect_secret_values(machine: &TerminalMachine) -> Vec<ValueId> {
    let mut secret_values = Vec::new();
    for param in &machine.contract.parameters {
        if param.secrecy.is_secret() {
            secret_values.push(param.id);
        }
    }
    for block in &machine.blocks {
        for param in &block.parameters {
            if param.secrecy.is_secret() {
                secret_values.push(param.id);
            }
        }
        for op in &block.operations {
            if let Some(res) = op.result.scalar()
                && res.secrecy.is_secret()
            {
                secret_values.push(res.id);
            }
        }
    }
    secret_values.sort_unstable();
    secret_values.dedup();
    secret_values
}

fn operation_touches_secret(op: &terminal_psi::Operation, secret_values: &[ValueId]) -> bool {
    if secret_values.is_empty() {
        return false;
    }
    let has_secret = |value: ValueId| secret_values.binary_search(&value).is_ok();
    if let Some(res) = op.result.scalar()
        && has_secret(res.id)
    {
        return true;
    }
    if let OperationKind::Call { arguments, .. }
    | OperationKind::CallUnit { arguments, .. }
    | OperationKind::CallStructuralScalar { arguments, .. }
    | OperationKind::CallStructuralWithScalarArguments { arguments, .. }
    | OperationKind::CallMachine { arguments, .. }
    | OperationKind::BoundaryCall { arguments, .. } = &op.kind
    {
        return arguments.iter().copied().any(has_secret);
    }
    if let OperationKind::ScalarDeclassify { value, .. } = &op.kind {
        return has_secret(*value);
    }
    if let OperationKind::ScalarSelect {
        condition,
        when_true,
        when_false,
    } = &op.kind
    {
        return has_secret(*condition) || has_secret(*when_true) || has_secret(*when_false);
    }
    false
}

fn callee_may_suspend(module: &TerminalModule, callee: semantic_vocabulary::MachineId) -> bool {
    module
        .execution
        .callables
        .machine_envelope(callee)
        .is_some_and(|envelope| envelope.suspends)
}

/// Independently validates checked AArch64 timing-state operations in `machine`.
///
/// Fast-path returns `Ok(())` in O(ops) with zero allocations when `machine`
/// contains no `Aarch64ReadDit` / `Aarch64EnableDit` / `Aarch64RestoreDit` /
/// `Aarch64SpeculationBarrier` operations.
pub(crate) fn validate_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<(), CodecError> {
    let has_timing = machine.blocks.iter().any(|block| {
        block
            .operations
            .iter()
            .any(|op| operation_has_aarch64_timing_event(&op.kind))
    });
    if !has_timing || machine.blocks.is_empty() {
        return Ok(());
    }

    let secret_values = collect_secret_values(machine);

    let mut block_index_by_id: Vec<(BlockId, usize)> = machine
        .blocks
        .iter()
        .enumerate()
        .map(|(index, block)| (block.id, index))
        .collect();
    block_index_by_id.sort_unstable_by_key(|&(id, _)| id);

    let resolve_block = |id: BlockId| -> Option<usize> {
        block_index_by_id
            .binary_search_by_key(&id, |&(candidate, _)| candidate)
            .ok()
            .map(|pos| block_index_by_id[pos].1)
    };

    let mut entry_states: Vec<Option<BlockTimingState>> = vec![None; machine.blocks.len()];
    entry_states[0] = Some(BlockTimingState::new());
    let mut worklist = VecDeque::new();
    worklist.push_back(0usize);

    // Deterministic per-operation save IDs keyed by `OperationId` (or block/op ordinal)
    // so revisiting a block in a loop fixpoint assigns the exact same `save_id` rather
    // than minting an unbounded sequence of fresh IDs.
    let save_id_for = |block_index: usize, op_index: usize| -> u32 {
        let combined = ((block_index as u32) << 16) ^ (op_index as u32);
        combined.saturating_add(1)
    };

    while let Some(block_index) = worklist.pop_front() {
        let Some(mut state) = entry_states[block_index] else {
            continue;
        };
        let block = &machine.blocks[block_index];
        let mut cpu_probe_values = [0u64; 8];
        let mut cpu_probe_len = 0usize;

        for (op_index, op) in block.operations.iter().enumerate() {
            if let OperationKind::RegisterAccess { event, .. } = &op.kind {
                match event {
                    RegisterAccessEvent::Aarch64ReadDit => {
                        let Some(res) = op.result.scalar() else {
                            return malformed("Aarch64ReadDit must produce a u64 scalar result");
                        };
                        let save_id = save_id_for(block_index, op_index);
                        state.bind_live_save(res.id, save_id)?;
                        continue;
                    }
                    RegisterAccessEvent::Aarch64EnableDit => {
                        let Some(save_id) = state.latest_enable_candidate() else {
                            return malformed(
                                "Aarch64EnableDit requires a live, unconsumed saved DIT state from Aarch64ReadDit",
                            );
                        };
                        state.push_interval(OpenInterval {
                            save_id,
                            synchronized: false,
                        })?;
                        continue;
                    }
                    RegisterAccessEvent::Aarch64SpeculationBarrier => {
                        for entry in &mut state.active_stack[..state.active_len] {
                            entry.synchronized = true;
                        }
                        continue;
                    }
                    RegisterAccessEvent::Aarch64RestoreDit { value } => {
                        let Some(top) = state.pop_interval() else {
                            return malformed(
                                "Aarch64RestoreDit restores DIT without an open owned DIT interval",
                            );
                        };
                        let Some(save_id) = state.live_save_of(*value) else {
                            return malformed(
                                "Aarch64RestoreDit operand does not carry a live saved DIT provenance (matching scalar values cannot forge a save)",
                            );
                        };
                        if state.is_consumed(save_id) {
                            return malformed(
                                "Aarch64RestoreDit attempted to reuse an already-consumed DIT save",
                            );
                        }
                        if top.save_id != save_id {
                            return malformed(
                                "Aarch64RestoreDit must restore the innermost owned DIT interval in LIFO order",
                            );
                        }
                        state.mark_consumed(save_id)?;
                        continue;
                    }
                    RegisterAccessEvent::CpuFeatureProbe(_) => {
                        if let Some(res) = op.result.scalar()
                            && cpu_probe_len < cpu_probe_values.len()
                        {
                            cpu_probe_values[cpu_probe_len] = res.id.get();
                            cpu_probe_len += 1;
                        }
                        continue;
                    }
                    RegisterAccessEvent::CpuNop
                    | RegisterAccessEvent::CpuPause
                    | RegisterAccessEvent::Read { .. }
                    | RegisterAccessEvent::Write { .. }
                    | RegisterAccessEvent::PortRead { .. }
                    | RegisterAccessEvent::PortRead16 { .. }
                    | RegisterAccessEvent::PortRead32 { .. }
                    | RegisterAccessEvent::PortWrite { .. }
                    | RegisterAccessEvent::PortWrite16 { .. }
                    | RegisterAccessEvent::PortWrite32 { .. }
                    | RegisterAccessEvent::ModelSpecificRead { .. }
                    | RegisterAccessEvent::ModelSpecificWrite { .. }
                    | RegisterAccessEvent::ModelSpecificEntryWrite { .. }
                    | RegisterAccessEvent::ProcessorHalt
                    | RegisterAccessEvent::SwapGsBase
                    | RegisterAccessEvent::SoftwareInterrupt { .. }
                    | RegisterAccessEvent::InterruptControl { .. }
                    | RegisterAccessEvent::PrefetchRead { .. }
                    | RegisterAccessEvent::MemoryFence { .. }
                    | RegisterAccessEvent::TimeStampCounterRead => {}
                }
            } else if matches!(&op.kind, OperationKind::BoundaryCall { .. }) {
                if state.active_len != 0 {
                    return malformed(
                        "opaque BoundaryCall cannot execute while an owned AArch64 DIT interval is open",
                    );
                }
                continue;
            } else if let OperationKind::Call { callee, .. }
            | OperationKind::CallUnit { callee, .. }
            | OperationKind::CallStructural { callee, .. }
            | OperationKind::CallStructuralScalar { callee, .. }
            | OperationKind::CallStructuralWithScalarArguments { callee, .. } = &op.kind
            {
                if state.active_len != 0 && callee_may_suspend(module, *callee) {
                    return malformed(
                        "suspending call cannot execute while an owned AArch64 DIT interval is open",
                    );
                }
                if state.is_unsynchronized_open() && operation_touches_secret(op, &secret_values) {
                    return malformed(
                        "secret-dependent call executed after Aarch64EnableDit before Aarch64SpeculationBarrier",
                    );
                }
                continue;
            } else if let OperationKind::CallMachine { contract, .. } = &op.kind {
                let contract_may_suspend = module
                    .execution
                    .callables
                    .contract(*contract)
                    .is_none_or(|row| row.envelope.suspends);
                if state.active_len != 0 && contract_may_suspend {
                    return malformed(
                        "suspending or unknown indirect machine call cannot execute while an owned AArch64 DIT interval is open",
                    );
                }
                if state.is_unsynchronized_open() && operation_touches_secret(op, &secret_values) {
                    return malformed(
                        "secret-dependent call executed after Aarch64EnableDit before Aarch64SpeculationBarrier",
                    );
                }
                continue;
            }

            let is_probe_guard = if matches!(&op.kind, OperationKind::CpuSupports { .. }) {
                true
            } else if let OperationKind::BooleanNot { operand } = &op.kind {
                cpu_probe_values[..cpu_probe_len].contains(&operand.get())
            } else {
                false
            };
            if is_probe_guard
                && let Some(res) = op.result.scalar()
                && cpu_probe_len < cpu_probe_values.len()
            {
                cpu_probe_values[cpu_probe_len] = res.id.get();
                cpu_probe_len += 1;
            }
            if state.is_unsynchronized_open()
                && !is_probe_guard
                && (operation_touches_secret(op, &secret_values)
                    || is_computational_or_memory_op(&op.kind))
            {
                return malformed(
                    "protected or computational operation executed after Aarch64EnableDit before Aarch64SpeculationBarrier",
                );
            }
            if let OperationResult::Scalar(res) = &op.result {
                state.remove_live_save_value(res.id);
            }
        }

        let mut push_edge =
            |target_block: BlockId, arguments: &[ValueId]| -> Result<(), CodecError> {
                let Some(succ_index) = resolve_block(target_block) else {
                    return Ok(());
                };
                let succ_block = &machine.blocks[succ_index];
                let mut edge_state = state;
                for (param, &arg) in succ_block.parameters.iter().zip(arguments.iter()) {
                    if let Some(save_id) = state.live_save_of(arg) {
                        edge_state.bind_live_save(param.id, save_id)?;
                    } else {
                        edge_state.remove_live_save_value(param.id);
                    }
                }
                if let Some(existing) = &mut entry_states[succ_index] {
                    if existing.join_from(&edge_state)? {
                        worklist.push_back(succ_index);
                    }
                } else {
                    entry_states[succ_index] = Some(edge_state);
                    worklist.push_back(succ_index);
                }
                Ok(())
            };

        match &block.terminator {
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. } => {
                if state.active_len != 0 {
                    return malformed(
                        "machine exits with an unrestored AArch64 DIT timing interval",
                    );
                }
            }
            Terminator::Crash { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::PrivilegeExit { .. } => {
                // Terminal exits destroy or hand off the entire context without returning
                // to a subsequent user of the same interval.
            }
            Terminator::Jump {
                target, arguments, ..
            } => {
                push_edge(*target, arguments)?;
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                push_edge(when_true.target, &when_true.arguments)?;
                push_edge(when_false.target, &when_false.arguments)?;
            }
            Terminator::StructuralCase { cases, .. } => {
                for case_edge in cases {
                    push_edge(case_edge.target, &[])?;
                }
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, OperationId, ScalarSecrecy,
        ScalarType,
    };
    use terminal_psi::{Block, Operation, TerminalMachine, TerminalModule, ValueDeclaration};

    fn u64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn val_decl(id: u64, secrecy: ScalarSecrecy) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: u64_type(),
            qualifications: Default::default(),
            secrecy,
        }
    }

    fn make_op(id: u64, kind: OperationKind, result: OperationResult) -> Operation {
        Operation::unsuspended(OperationId::new(id).unwrap(), result, kind)
    }

    fn make_single_block_machine(
        params: Vec<ValueDeclaration>,
        operations: Vec<Operation>,
        terminator: Terminator,
    ) -> TerminalMachine {
        let mut machine =
            crate::semantic_module::entry_tests::unit_machine(MachineId::new(1).unwrap());
        machine.contract.parameters = params;
        machine.blocks = vec![Block {
            assembly_exit: None,
            id: BlockId::new(1).unwrap(),
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: operations.into(),
            terminator,
        }]
        .into();
        machine
    }

    fn ret_unit() -> Terminator {
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Default::default(),
        }
    }

    #[test]
    fn valid_dit_sequence_and_nested_lifo_pass_independent_psi_validation() {
        let module = TerminalModule::declarations();
        let save1 = ValueId::new(10).unwrap();
        let save2 = ValueId::new(11).unwrap();
        let sec_a = ValueId::new(1).unwrap();
        let sec_b = ValueId::new(2).unwrap();
        let sec_out = ValueId::new(12).unwrap();

        let machine = make_single_block_machine(
            vec![
                val_decl(1, ScalarSecrecy::Secret),
                val_decl(2, ScalarSecrecy::Secret),
            ],
            vec![
                make_op(
                    1,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(10, ScalarSecrecy::Public)),
                ),
                make_op(
                    2,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    3,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(11, ScalarSecrecy::Public)),
                ),
                make_op(
                    4,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    5,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64SpeculationBarrier,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    6,
                    OperationKind::IntegerBitwiseXor {
                        left: sec_a,
                        right: sec_b,
                    },
                    OperationResult::Scalar(val_decl(sec_out.get(), ScalarSecrecy::Secret)),
                ),
                make_op(
                    7,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64RestoreDit { value: save2 },
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    8,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64RestoreDit { value: save1 },
                    },
                    OperationResult::Unit,
                ),
            ],
            ret_unit(),
        );
        validate_machine(&module, &machine).expect("valid nested DIT + SB sequence must pass");
    }

    #[test]
    fn tampered_psi_timing_sequences_are_rejected_fail_closed() {
        let module = TerminalModule::declarations();
        let forged = ValueId::new(99).unwrap();
        let save1 = ValueId::new(10).unwrap();
        let save2 = ValueId::new(11).unwrap();
        let sec_a = ValueId::new(1).unwrap();
        let sec_b = ValueId::new(2).unwrap();

        // 1. Forged scalar constant cannot stand in for Aarch64ReadDit save.
        let forged_restore = make_single_block_machine(
            vec![],
            vec![
                make_op(
                    1,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(10, ScalarSecrecy::Public)),
                ),
                make_op(
                    2,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(1u128 << 24),
                    },
                    OperationResult::Scalar(val_decl(99, ScalarSecrecy::Public)),
                ),
                make_op(
                    3,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    4,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64SpeculationBarrier,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    5,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64RestoreDit { value: forged },
                    },
                    OperationResult::Unit,
                ),
            ],
            ret_unit(),
        );
        assert!(
            validate_machine(&module, &forged_restore).is_err(),
            "forged scalar constant restore must fail closed"
        );

        // 2. Missing Aarch64SpeculationBarrier before secret XOR must fail closed.
        let missing_sb = make_single_block_machine(
            vec![
                val_decl(1, ScalarSecrecy::Secret),
                val_decl(2, ScalarSecrecy::Secret),
            ],
            vec![
                make_op(
                    1,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(10, ScalarSecrecy::Public)),
                ),
                make_op(
                    2,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    3,
                    OperationKind::IntegerBitwiseXor {
                        left: sec_a,
                        right: sec_b,
                    },
                    OperationResult::Scalar(val_decl(12, ScalarSecrecy::Secret)),
                ),
                make_op(
                    4,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64RestoreDit { value: save1 },
                    },
                    OperationResult::Unit,
                ),
            ],
            ret_unit(),
        );
        assert!(
            validate_machine(&module, &missing_sb).is_err(),
            "unsynchronized secret op before sb must fail closed"
        );

        // 3. Missing restore before Return must fail closed.
        let missing_restore = make_single_block_machine(
            vec![],
            vec![
                make_op(
                    1,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(10, ScalarSecrecy::Public)),
                ),
                make_op(
                    2,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    3,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64SpeculationBarrier,
                    },
                    OperationResult::Unit,
                ),
            ],
            ret_unit(),
        );
        assert!(
            validate_machine(&module, &missing_restore).is_err(),
            "unrestored DIT interval at Return must fail closed"
        );

        // 4. Non-LIFO nested restore order must fail closed.
        let non_lifo = make_single_block_machine(
            vec![],
            vec![
                make_op(
                    1,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(10, ScalarSecrecy::Public)),
                ),
                make_op(
                    2,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    3,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(11, ScalarSecrecy::Public)),
                ),
                make_op(
                    4,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    5,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64RestoreDit { value: save1 },
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    6,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64RestoreDit { value: save2 },
                    },
                    OperationResult::Unit,
                ),
            ],
            ret_unit(),
        );
        assert!(
            validate_machine(&module, &non_lifo).is_err(),
            "non-LIFO nested restore order must fail closed"
        );

        // 5. Enable without prior ReadDit must fail closed.
        let enable_no_read = make_single_block_machine(
            vec![],
            vec![make_op(
                1,
                OperationKind::RegisterAccess {
                    service: None,
                    event: RegisterAccessEvent::Aarch64EnableDit,
                },
                OperationResult::Unit,
            )],
            ret_unit(),
        );
        assert!(
            validate_machine(&module, &enable_no_read).is_err(),
            "Aarch64EnableDit without live ReadDit must fail closed"
        );

        // 6. Suspending CallStructuralWithScalarArguments inside open DIT must fail closed.
        let mut suspending_module = TerminalModule::declarations();
        let suspending_callee = MachineId::new(9).unwrap();
        suspending_module.execution.callables.machine_envelopes = vec![None; 9];
        suspending_module.execution.callables.machine_envelopes[8] =
            Some(terminal_psi::TerminalMachineEnvelope {
                machine: suspending_callee,
                envelope: terminal_psi::TerminalCallableEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: true,
                    blocks: false,
                    termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
                },
            });
        let suspending_struct_call = make_single_block_machine(
            vec![],
            vec![
                make_op(
                    1,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(10, ScalarSecrecy::Public)),
                ),
                make_op(
                    2,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    3,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64SpeculationBarrier,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    4,
                    OperationKind::CallStructuralWithScalarArguments {
                        callee: suspending_callee,
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        claim_transfers: Default::default(),
                        requirement_obligations: Default::default(),
                        selected_evidence: Default::default(),
                        crash_continuations: Default::default(),
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    5,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64RestoreDit { value: save1 },
                    },
                    OperationResult::Unit,
                ),
            ],
            ret_unit(),
        );
        assert!(
            validate_machine(&suspending_module, &suspending_struct_call).is_err(),
            "suspending CallStructuralWithScalarArguments inside open DIT must fail closed"
        );

        // 7. Indirect CallMachine with unknown/absent contract inside open DIT must fail closed.
        let indirect_call = make_single_block_machine(
            vec![],
            vec![
                make_op(
                    1,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64ReadDit,
                    },
                    OperationResult::Scalar(val_decl(10, ScalarSecrecy::Public)),
                ),
                make_op(
                    2,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64EnableDit,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    3,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64SpeculationBarrier,
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    4,
                    OperationKind::CallMachine {
                        callee: save1,
                        contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        claim_transfers: Default::default(),
                        requirement_obligations: Default::default(),
                        crash_continuations: Default::default(),
                    },
                    OperationResult::Unit,
                ),
                make_op(
                    5,
                    OperationKind::RegisterAccess {
                        service: None,
                        event: RegisterAccessEvent::Aarch64RestoreDit { value: save1 },
                    },
                    OperationResult::Unit,
                ),
            ],
            ret_unit(),
        );
        assert!(
            validate_machine(&module, &indirect_call).is_err(),
            "indirect CallMachine with missing/suspending contract inside open DIT must fail closed"
        );
    }
}
