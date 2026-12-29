// Pairs each source `Block` with its optional `CompiledBlock` translation and validates cursor and pending-wait sites on every step.

use super::{BlockId, MachineId, TerminalExecution, TerminalInterpretError, cursor, malformed};
use crate::embedding::program::AdmittedTerminalProgram;
use crate::instructions::vm::{
    CompiledBlock, CompiledMachine, CompiledMachinePools, CompiledOp, CompiledTerminator, FastEdge,
};
use terminal_psi::{Block, Operation, OperationKind, TerminalMachine, Terminator};

// The source and its translation are selected together. Only the test
// fixture representation has no compiled program.
pub(super) struct DispatchBlock<'program> {
    machine: &'program TerminalMachine, // Source machine whose `id` must match `execution.current_machine`.
    block: &'program Block,             // Source block whose `id` must match `execution.current`.
    block_index: usize, // Verified index of `block` within `machine.blocks` and `CompiledMachine::blocks`.
    translation: Option<(&'program CompiledMachine, &'program CompiledBlock)>, // Parallel compiled table; `ops.len()` is checked against `block.operations.len()`.
}

pub(super) struct DispatchOperation<'program> {
    pub(super) original: &'program Operation, // Always present; used for metering, error sites, and generic fallback.
    pub(super) compiled: Option<(&'program CompiledMachinePools, &'program CompiledOp)>, // Present on published programs for the fast dispatch path.
}

impl<'program> DispatchBlock<'program> {
    pub(super) fn resolve(
        program: &'program AdmittedTerminalProgram<'_>,
        machine_id: MachineId,
        block_id: BlockId,
    ) -> Result<Self, TerminalInterpretError> {
        let Some(compiled) = program.compiled() else {
            #[cfg(test)]
            return Ok(Self {
                machine: program.verified_machine(machine_id)?,
                block: program.verified_block(machine_id, block_id)?,
                block_index: 0,
                translation: None,
            });
            #[cfg(not(test))]
            return Err(malformed());
        };
        let index = compiled.machine_index(machine_id).ok_or(malformed())?;
        let machine = program.catalogs.machines.get(index).ok_or(malformed())?;
        if machine.id != machine_id {
            return Err(malformed());
        }
        let translation = program.compiled_machine(index)?;
        let block_index = translation
            .block_index(machine, block_id)
            .ok_or(malformed())?;
        Self::indexed(machine, translation, block_index, block_id)
    }

    #[inline]
    fn indexed(
        machine: &'program TerminalMachine,
        translation: &'program CompiledMachine,
        index: usize,
        expected: BlockId,
    ) -> Result<Self, TerminalInterpretError> {
        let block = machine.blocks.get(index).ok_or(malformed())?;
        let compiled = translation.blocks.get(index).ok_or(malformed())?;
        if translation.id != machine.id
            || block.id != expected
            || compiled.ops.len as usize != block.operations.len()
        {
            return Err(malformed());
        }
        Ok(Self {
            machine,
            block,
            block_index: index,
            translation: Some((translation, compiled)),
        })
    }

    #[inline]
    pub(super) fn from_compiled_index(
        machine: &'program TerminalMachine,
        translation: &'program CompiledMachine,
        index: usize,
    ) -> Result<Self, TerminalInterpretError> {
        let block = machine.blocks.get(index).ok_or(malformed())?;
        let compiled = translation.blocks.get(index).ok_or(malformed())?;
        Ok(Self {
            machine,
            block,
            block_index: index,
            translation: Some((translation, compiled)),
        })
    }

    // Validate both parts of a precomputed edge before charging it. Carry
    // this exact pair across the transfer instead of indexing again.
    #[inline]
    pub(super) fn successor(&self, edge: &FastEdge) -> Result<Self, TerminalInterpretError> {
        let (translation, _) = self.translation.ok_or(malformed())?;
        Self::indexed(
            self.machine,
            translation,
            edge.target_block_idx,
            edge.target_id,
        )
    }

    #[inline]
    pub(super) fn operation(
        &self,
        execution: &TerminalExecution<'_>,
    ) -> Result<Option<DispatchOperation<'program>>, TerminalInterpretError> {
        let index = match cursor::position(
            execution.current_machine.get(),
            execution.current.get(),
            execution.next_operation,
            self.machine.id.get(),
            self.block.id.get(),
            self.block.operations.len(),
        ) {
            cursor::Position::Invalid => return Err(malformed()),
            cursor::Position::Terminator => {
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
            cursor::Position::Operation(index) => index,
        };
        let Some(original) = self.block.operations.get(index) else {
            return Err(malformed());
        };
        let compiled = if let Some((machine, block)) = self.translation {
            let Some(operation) = block.ops.slice(&machine.pools.ops).get(index) else {
                return Err(malformed());
            };
            Some((&machine.pools, operation))
        } else {
            None
        };
        if let Some(effect) = &execution.awaiting_effect {
            validate_wait(execution, original, effect.site()?)?;
        }
        if let Some(site) = execution
            .owned_step
            .as_ref()
            .and_then(|control| control.stopped_at())
        {
            validate_wait(execution, original, site)?;
        }
        Ok(Some(DispatchOperation { original, compiled }))
    }

    pub(super) fn terminator(
        &self,
    ) -> (
        &'program Terminator,
        Option<(&'program CompiledMachinePools, &'program CompiledTerminator)>,
    ) {
        (
            &self.block.terminator,
            self.translation
                .map(|(machine, block)| (&machine.pools, &block.terminator)),
        )
    }

    #[inline]
    pub(super) fn compiled_parts(
        &self,
    ) -> Option<(&'program CompiledMachine, &'program CompiledBlock)> {
        self.translation
    }

    #[inline]
    pub(super) fn machine(&self) -> &'program TerminalMachine {
        self.machine
    }

    #[inline]
    pub(super) fn block_index(&self) -> usize {
        self.block_index
    }

    #[inline]
    pub(super) fn machine_id(&self) -> MachineId {
        self.machine.id
    }

    #[inline]
    pub(super) fn block_id(&self) -> BlockId {
        self.block.id
    }

    #[inline]
    pub(super) fn operation_count(&self) -> usize {
        self.block.operations.len()
    }

    #[inline]
    pub(super) fn primitive_local_places(&self) -> &'program [semantic_vocabulary::PlaceId] {
        self.translation.map_or(&[], |(machine, _)| {
            machine.primitive_local_places.slice(&machine.pools.places)
        })
    }
}

#[cold]
#[inline(never)]
fn validate_wait(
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
