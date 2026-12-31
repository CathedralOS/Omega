// Resolves verified `(TerminalMachine, CompiledMachine, block_index)` pairs for
// the single compiled bytecode loop, validates pending wait sites, and provides
// the `#[cfg(test)]` `DispatchBlock` helper for uncompiled fixture tests.

use super::{BlockId, MachineId, TerminalExecution, TerminalInterpretError, malformed};
use crate::embedding::program::AdmittedTerminalProgram;
use crate::instructions::vm::CompiledMachine;
use terminal_psi::{Operation, OperationKind, TerminalMachine};

/// Resolves and cross-checks `(machine, body, compiled_machine, block_index)`
/// against the admitted program. Fails closed on any identity or operation-count drift.
#[inline]
pub(super) fn resolve_compiled_block<'program>(
    program: &'program AdmittedTerminalProgram<'_>,
    machine_id: MachineId,
    block_id: BlockId,
) -> Result<
    (
        &'program TerminalMachine,
        crate::embedding::program::body_view::MachineBodyView<'program>,
        &'program CompiledMachine,
        usize,
    ),
    TerminalInterpretError,
> {
    let compiled = program.compiled().ok_or(malformed())?;
    let index = compiled.machine_index(machine_id).ok_or(malformed())?;
    let machine = program.catalogs.machines.get(index).ok_or(malformed())?;
    if machine.id != machine_id {
        return Err(malformed());
    }
    let body = program.machine_body_by_slot(index).ok_or(malformed())?;
    let translation = program.compiled_machine(index)?;
    let block_index = translation.block_index(body, block_id).ok_or(malformed())?;
    let compiled_block = translation.blocks.get(block_index).ok_or(malformed())?;
    if translation.id != machine.id
        || body.block_id_at(block_index) != Some(block_id)
        || compiled_block.ops.len as usize != body.block_operation_count(block_index)
    {
        return Err(malformed());
    }
    Ok((machine, body, translation, block_index))
}

#[cold]
#[inline(never)]
pub(super) fn validate_wait(
    execution: &TerminalExecution<'_>,
    operation: &Operation,
    site: &crate::TerminalEffectWait,
) -> Result<(), TerminalInterpretError> {
    if site.program != execution.program.identity
        || site.machine != execution.current_machine
        || site.block != execution.current
        || site.operation != operation.id
        || !matches!(&operation.kind, OperationKind::BoundaryCall { boundary, .. } if site.boundary == *boundary)
    {
        return Err(malformed());
    }
    Ok(())
}

#[cfg(test)]
pub(super) struct DispatchBlock<'program> {
    machine: &'program TerminalMachine,
    body: crate::embedding::program::body_view::MachineBodyView<'program>,
    block_id: BlockId,
    block_slot: usize,
}

#[cfg(test)]
impl<'program> DispatchBlock<'program> {
    pub(super) fn resolve(
        program: &'program AdmittedTerminalProgram<'_>,
        machine_id: MachineId,
        block_id: BlockId,
    ) -> Result<Self, TerminalInterpretError> {
        let (machine, body) = program.verified_machine_with_body(machine_id)?;
        let block_slot = body
            .block_slot(block_id)
            .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
        Ok(Self {
            machine,
            body,
            block_id,
            block_slot,
        })
    }

    pub(super) fn operation(
        &self,
        execution: &TerminalExecution<'_>,
    ) -> Result<Option<std::borrow::Cow<'program, Operation>>, TerminalInterpretError> {
        let index = match super::cursor::position(
            execution.current_machine.get(),
            execution.current.get(),
            execution.next_operation,
            self.machine.id.get(),
            self.block_id.get(),
            self.body.block_operation_count(self.block_slot),
        ) {
            super::cursor::Position::Invalid => return Err(malformed()),
            super::cursor::Position::Terminator => {
                if execution.awaiting_effect.is_some()
                    || execution
                        .owned_step
                        .as_ref()
                        .and_then(|control| control.stopped_at())
                        .is_some()
                {
                    return Err(malformed());
                }
                return Ok(None);
            }
            super::cursor::Position::Operation(index) => index,
        };
        let Some(original) = self.body.operation_at(self.block_slot, index) else {
            return Err(malformed());
        };
        if let Some(effect) = &execution.awaiting_effect {
            validate_wait(execution, original.as_ref(), effect.site()?)?;
        }
        if let Some(site) = execution
            .owned_step
            .as_ref()
            .and_then(|control| control.stopped_at())
        {
            validate_wait(execution, original.as_ref(), site)?;
        }
        Ok(Some(original))
    }

    pub(super) fn terminator(
        &self,
    ) -> Result<std::borrow::Cow<'program, terminal_psi::Terminator>, TerminalInterpretError> {
        self.body
            .terminator_at(self.block_slot)
            .ok_or(TerminalInterpretError::VerifiedBlockMissing)
    }
}
