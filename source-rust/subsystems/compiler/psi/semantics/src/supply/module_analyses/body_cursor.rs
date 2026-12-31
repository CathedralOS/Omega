//! Unified zero-copy body view over either `TerminalMachine::blocks` or
//! `(&WaveBodySlab, MachineBodySpan)` for `terminal-semantics` passes.
//!
//! Passes prefer `WaveBodySlab` whenever `TerminalModule::wave_bodies` is
//! populated and fall back to `&[Block]` only during transition when
//! `wave_bodies.is_empty()`.

use semantic_vocabulary::{BlockId, MachineId, OperationId};
use std::borrow::Cow;
use terminal_psi::machines::body_slab::{
    MachineBodySpan, OpRow, OpTag, ResultFields, TermRow, TermTag, WaveBodySlab,
};
use terminal_psi::{
    Block, ErasedProofFormal, Operation, StructuralParameterDeclaration, TerminalMachine,
    TerminalModule, Terminator, ValueDeclaration,
};

#[derive(Clone, Copy)]
pub(crate) enum MachineBodyRef<'a> {
    Blocks(&'a [Block]),
    Slab {
        slab: &'a WaveBodySlab,
        span: MachineBodySpan,
    },
}

impl<'a> MachineBodyRef<'a> {
    /// Resolve `module.machines[slot]` to its slab body when `module.wave_bodies`
    /// is populated, or `&module.machines[slot].blocks` otherwise.
    #[inline]
    pub(crate) fn from_module(module: &'a TerminalModule, slot: usize) -> Self {
        if let Some((slab, span)) = module.machine_body(slot) {
            Self::Slab { slab, span }
        } else {
            Self::Blocks(
                module
                    .machines
                    .get(slot)
                    .map_or(&[], |machine| machine.blocks.as_slice()),
            )
        }
    }

    /// Resolve `machine` inside `module` (O(1) dense-ID fast path, falling back
    /// to `module.machine_position`).
    #[inline]
    pub(crate) fn from_machine_in(
        module: &'a TerminalModule,
        machine: &'a TerminalMachine,
    ) -> Self {
        if !module.wave_bodies.is_empty() {
            let dense_slot = usize::try_from(machine.id.get() - 1).ok();
            let slot = dense_slot
                .filter(|&slot| {
                    module
                        .machines
                        .get(slot)
                        .is_some_and(|candidate| candidate.id == machine.id)
                })
                .or_else(|| module.machine_position(machine.id));
            if let Some(slot) = slot
                && let Some((slab, span)) = module.machine_body(slot)
            {
                return Self::Slab { slab, span };
            }
        }
        Self::Blocks(machine.blocks.as_slice())
    }

    #[inline]
    pub(crate) fn from_blocks(blocks: &'a [Block]) -> Self {
        Self::Blocks(blocks)
    }

    #[inline]
    pub(crate) fn len(self) -> usize {
        match self {
            Self::Blocks(blocks) => blocks.len(),
            Self::Slab { span, .. } => span.blocks_len as usize,
        }
    }

    #[inline]
    pub(crate) fn is_empty(self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub(crate) fn block_id(self, block_slot: usize) -> BlockId {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].id,
            Self::Slab { slab, span } => slab.block_fields(span, block_slot).id,
        }
    }

    #[inline]
    pub(crate) fn block_slot(self, id: BlockId) -> Option<usize> {
        let dense = usize::try_from(id.get() - 1).ok();
        if let Some(slot) = dense
            && slot < self.len()
            && self.block_id(slot) == id
        {
            return Some(slot);
        }
        (0..self.len()).find(|&slot| self.block_id(slot) == id)
    }

    #[inline]
    pub(crate) fn block_op_count(self, block_slot: usize) -> usize {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].operations.len(),
            Self::Slab { slab, span } => slab.blocks(span)[block_slot].ops_len as usize,
        }
    }

    #[inline]
    pub(crate) fn block_parameters(self, block_slot: usize) -> &'a [ValueDeclaration] {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].parameters.as_slice(),
            Self::Slab { slab, span } => slab.block_fields(span, block_slot).parameters,
        }
    }

    #[inline]
    pub(crate) fn block_structural_parameters(
        self,
        block_slot: usize,
    ) -> &'a [StructuralParameterDeclaration] {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].structural_parameters.as_slice(),
            Self::Slab { slab, span } => slab.block_fields(span, block_slot).structural_parameters,
        }
    }

    #[inline]
    pub(crate) fn block_erased_scalar_formals(self, block_slot: usize) -> &'a [ValueDeclaration] {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].erased_scalar_formals.as_slice(),
            Self::Slab { slab, span } => slab.block_fields(span, block_slot).erased_scalar_formals,
        }
    }

    #[inline]
    pub(crate) fn block_erased_proof_formals(self, block_slot: usize) -> &'a [ErasedProofFormal] {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].erased_proof_formals.as_slice(),
            Self::Slab { slab, span } => slab.block_fields(span, block_slot).erased_proof_formals,
        }
    }

    #[inline]
    pub(crate) fn slab_op_row(
        self,
        block_slot: usize,
        op_index: usize,
    ) -> Option<(&'a WaveBodySlab, &'a OpRow)> {
        match self {
            Self::Blocks(_) => None,
            Self::Slab { slab, span } => {
                let row = &slab.blocks(span)[block_slot];
                Some((slab, &slab.block_ops(row)[op_index]))
            }
        }
    }

    #[inline]
    pub(crate) fn slab_term_row(
        self,
        block_slot: usize,
    ) -> Option<(&'a WaveBodySlab, &'a TermRow)> {
        match self {
            Self::Blocks(_) => None,
            Self::Slab { slab, span } => {
                Some((slab, slab.terminator(&slab.blocks(span)[block_slot])))
            }
        }
    }

    #[inline]
    pub(crate) fn op_id_at(self, block_slot: usize, op_index: usize) -> OperationId {
        match self {
            Self::Blocks(blocks) => blocks[block_slot].operations[op_index].id,
            Self::Slab { slab, span } => {
                let row = &slab.blocks(span)[block_slot];
                slab.block_ops(row)[op_index].header(slab).id
            }
        }
    }

    #[inline]
    pub(crate) fn op_at(self, block_slot: usize, op_index: usize) -> Cow<'a, Operation> {
        match self {
            Self::Blocks(blocks) => Cow::Borrowed(&blocks[block_slot].operations[op_index]),
            Self::Slab { slab, span } => {
                let row = &slab.blocks(span)[block_slot];
                Cow::Owned(slab.block_ops(row)[op_index].decode_operation(slab))
            }
        }
    }

    #[inline]
    pub(crate) fn terminator_at(self, block_slot: usize) -> Cow<'a, Terminator> {
        match self {
            Self::Blocks(blocks) => Cow::Borrowed(&blocks[block_slot].terminator),
            Self::Slab { slab, span } => {
                let row = &slab.blocks(span)[block_slot];
                Cow::Owned(slab.terminator(row).decode_terminator(slab))
            }
        }
    }

    /// Borrow one block or decode just that single block on demand.
    pub(crate) fn block_at(self, block_slot: usize) -> Cow<'a, Block> {
        match self {
            Self::Blocks(blocks) => Cow::Borrowed(&blocks[block_slot]),
            Self::Slab { slab, span } => {
                let row = &slab.blocks(span)[block_slot];
                let fields = slab.block_fields(span, block_slot);
                Cow::Owned(Block {
                    id: fields.id,
                    parameters: fields.parameters.to_vec().into(),
                    structural_parameters: fields.structural_parameters.to_vec().into(),
                    erased_scalar_formals: fields.erased_scalar_formals.to_vec().into(),
                    erased_proof_formals: fields.erased_proof_formals.to_vec().into(),
                    assembly_exit: fields.assembly_exit.cloned(),
                    terminator: slab.terminator(row).decode_terminator(slab),
                    operations: slab
                        .block_ops(row)
                        .iter()
                        .map(|op_row| op_row.decode_operation(slab))
                        .collect(),
                })
            }
        }
    }

    #[inline]
    pub(crate) fn visit_successor_targets(self, block_slot: usize, mut visit: impl FnMut(BlockId)) {
        match self {
            Self::Blocks(blocks) => {
                for target in blocks[block_slot].terminator.successor_target_iter() {
                    visit(target);
                }
            }
            Self::Slab { slab, span } => {
                let row = &slab.blocks(span)[block_slot];
                slab.terminator(row).visit_successor_targets(slab, visit);
            }
        }
    }

    /// Zero-decode check for `OperationKind::CallMachine` in this body.
    pub(crate) fn has_dynamic_call(self) -> bool {
        match self {
            Self::Blocks(blocks) => blocks.iter().any(|block| {
                block
                    .operations
                    .iter()
                    .any(|op| matches!(op.kind, terminal_psi::OperationKind::CallMachine { .. }))
            }),
            Self::Slab { slab, span } => slab
                .ops(span)
                .iter()
                .any(|row| row.op_tag() == Some(OpTag::CallMachine)),
        }
    }

    /// Zero-decode check for any direct module invocation (op or `InvokeNoNormal` terminator).
    pub(crate) fn has_module_invocation(self) -> bool {
        match self {
            Self::Blocks(blocks) => blocks.iter().any(|block| {
                block
                    .operations
                    .iter()
                    .any(|op| op.module_invocation().is_some())
                    || block.terminator.module_invocation().is_some()
            }),
            Self::Slab { slab, span } => {
                slab.ops(span).iter().any(|row| {
                    matches!(
                        row.op_tag(),
                        Some(
                            OpTag::Call
                                | OpTag::CallUnit
                                | OpTag::CallStructuralScalar
                                | OpTag::CallStructural
                                | OpTag::CallStructuralWithScalarArguments
                        )
                    )
                }) || slab
                    .blocks(span)
                    .iter()
                    .any(|block| slab.terminator(block).term_tag() == Some(TermTag::InvokeNoNormal))
            }
        }
    }

    /// Visit every direct module invocation callee in this body without decoding unrelated ops.
    pub(crate) fn visit_module_invocation_callees(self, mut visit: impl FnMut(MachineId)) {
        match self {
            Self::Blocks(blocks) => {
                for block in blocks {
                    for op in &block.operations {
                        if let Some(inputs) = op.module_invocation() {
                            visit(inputs.callee);
                        }
                    }
                    if let Some(inputs) = block.terminator.module_invocation() {
                        visit(inputs.callee);
                    }
                }
            }
            Self::Slab { slab, span } => {
                for row in slab.ops(span) {
                    if matches!(
                        row.op_tag(),
                        Some(
                            OpTag::Call
                                | OpTag::CallUnit
                                | OpTag::CallStructuralScalar
                                | OpTag::CallStructural
                                | OpTag::CallStructuralWithScalarArguments
                        )
                    ) {
                        let op = row.decode_operation(slab);
                        if let Some(inputs) = op.module_invocation() {
                            visit(inputs.callee);
                        }
                    }
                }
                for block in slab.blocks(span) {
                    let term = slab.terminator(block);
                    if term.term_tag() == Some(TermTag::InvokeNoNormal)
                        && let Some(callee) = term.direct_callee(slab)
                    {
                        visit(callee);
                    }
                }
            }
        }
    }

    /// Check whether any structural block parameter or structural operation result
    /// in this body satisfies `predicate`.
    pub(crate) fn any_body_structural_type(
        self,
        mut predicate: impl FnMut(semantic_vocabulary::StructuralTypeId) -> bool,
    ) -> bool {
        match self {
            Self::Blocks(blocks) => blocks.iter().any(|block| {
                block
                    .structural_parameters
                    .iter()
                    .any(|param| predicate(param.structural_type))
                    || block.operations.iter().any(|op| {
                        op.result
                            .as_structural()
                            .is_some_and(|result| predicate(result.structural_type))
                    })
            }),
            Self::Slab { slab, span } => {
                for block_slot in 0..span.blocks_len as usize {
                    if slab
                        .block_fields(span, block_slot)
                        .structural_parameters
                        .iter()
                        .any(|param| predicate(param.structural_type))
                    {
                        return true;
                    }
                }
                for op_row in slab.ops(span) {
                    if op_row.result_kind == 2
                        && let ResultFields::Structural(result) = op_row.header(slab).result
                        && predicate(result.structural_type)
                    {
                        return true;
                    }
                }
                false
            }
        }
    }
}

/// Zero-decode module-wide `BorrowAt` check over `module.wave_bodies` when populated,
/// falling back to `native_borrows::tracks_native_addresses(module)` otherwise.
pub(crate) fn module_tracks_native_addresses(module: &TerminalModule) -> bool {
    if !module.wave_bodies.is_empty() {
        return module.wave_bodies.slabs().iter().any(|slab| {
            module
                .wave_bodies
                .spans()
                .iter()
                .filter(|span| !span.is_empty() && span.slab == slab.index())
                .any(|&span| {
                    slab.ops(span)
                        .iter()
                        .any(|row| row.op_tag() == Some(OpTag::BorrowAt))
                })
        });
    }
    crate::storage::native_borrows::tracks_native_addresses(module)
}
