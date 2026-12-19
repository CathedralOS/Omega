// Intra-operation block splitting (`when_nonzero`, `while_nonzero`, `require_nonzero`, and `RefusalRegion`).

use super::super::{
    Builder, SelectedBlock, SelectedBlockId, SelectedInstructionKind, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use legalized_operations::LegalizedScalarInstruction;
use selected_instructions::{
    SelectedBlockOrigin, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
};
use semantic_vocabulary::{BlockId, OperationId};

#[derive(Clone, Copy)]
pub(crate) struct OpenBlock {
    pub(crate) id: SelectedBlockId,
    pub(crate) origin: SelectedBlockOrigin,
    pub(crate) start: usize, // Start index in `builder.instructions` for this open block's body.
}

fn failure() -> SelectedInstructionError {
    SelectedInstructionError::custody_because(
        "operation control lost its physical block or source anchor",
    )
}

pub(crate) fn close(
    builder: &mut Builder<'_>,
    terminator: SelectedTerminator,
    body_end: usize,
) -> Result<SelectedBlock, SelectedInstructionError> {
    let open = builder.open_block.take().ok_or_else(failure)?;
    let instructions = builder
        .instructions
        .get(open.start..body_end)
        .ok_or_else(failure)?
        .to_vec();
    Ok(SelectedBlock {
        id: open.id,
        origin: open.origin,
        instructions,
        terminator,
    })
}

fn allocate(builder: &mut Builder<'_>) -> Result<SelectedBlockId, SelectedInstructionError> {
    let id = SelectedBlockId(builder.next_block);
    builder.next_block = builder.next_block.checked_add(1).ok_or_else(failure)?;
    Ok(id)
}

fn open_source_block(builder: &mut Builder<'_>) -> Result<BlockId, SelectedInstructionError> {
    let open = builder.open_block.ok_or_else(failure)?;
    let source = match open.origin {
        SelectedBlockOrigin::Source(source) | SelectedBlockOrigin::Operation { source, .. } => {
            source
        }
        SelectedBlockOrigin::CaseDispatch { .. } | SelectedBlockOrigin::EdgeTransfer { .. } => {
            return Err(failure());
        }
    };
    if builder.block_body_end.is_some() {
        return Err(failure());
    }
    settle_preceding_operations(builder)?;
    Ok(source)
}

fn settle_preceding_operations(builder: &mut Builder<'_>) -> Result<(), SelectedInstructionError> {
    if builder.pending_provenance.operations.is_empty() {
        return Ok(());
    }
    let instruction = super::super::SelectedInstructionId(
        builder
            .instructions
            .len()
            .try_into()
            .map_err(|_| failure())?,
    );
    let register = super::super::push_scratch(
        &mut builder.registers,
        builder.class,
        semantic_vocabulary::IntegerSign::Unsigned,
        instruction,
        0,
    )
    .ok_or_else(failure)?;
    builder.emit_materialize_i64(
        semantic_vocabulary::IntegerValue::Unsigned(0),
        register,
        Default::default(),
    )
}

fn successor(source: BlockId, operation: OperationId, block: SelectedBlockId) -> SelectedSuccessor {
    SelectedSuccessor {
        role: SelectedSuccessorRole::OperationContinuation { operation },
        psi_edge: None,
        block,
        source_target: source,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    }
}

fn finish(
    builder: &mut Builder<'_>,
    terminator: SelectedTerminator,
) -> Result<(), SelectedInstructionError> {
    let body_end = builder
        .instructions
        .len()
        .checked_sub(1)
        .ok_or_else(failure)?;
    let block = close(builder, terminator, body_end)?;
    builder.implementation_blocks.push(block);
    Ok(())
}

fn jump(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    source: BlockId,
    destination: SelectedBlockId,
) -> Result<(), SelectedInstructionError> {
    builder.emit(
        SelectedInstructionKind::Jump,
        builder.constraints.keys.jump,
        &[],
        super::super::structural::provenance(row),
    )?;
    let instruction = builder.instructions.last().cloned().ok_or_else(failure)?;
    finish(
        builder,
        SelectedTerminator::Jump {
            instruction,
            successor: successor(source, row.operation, destination),
        },
    )
}

fn branch_on_nonzero(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    source: BlockId,
    predicate: VirtualRegisterId,
    when_nonzero: SelectedBlockId,
    when_zero: SelectedBlockId,
) -> Result<(), SelectedInstructionError> {
    builder.emit(
        SelectedInstructionKind::CompareI64Zero,
        builder.constraints.keys.compare_i64_zero,
        &[predicate],
        super::super::structural::provenance(row),
    )?;
    builder.emit(
        SelectedInstructionKind::ConditionalBranchNonZero,
        builder.constraints.keys.conditional_branch,
        &[],
        super::super::structural::provenance(row),
    )?;
    let instruction = builder.instructions.last().cloned().ok_or_else(failure)?;
    finish(
        builder,
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero: successor(source, row.operation, when_nonzero),
            when_zero: successor(source, row.operation, when_zero),
        },
    )
}

pub(crate) fn when_nonzero(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    predicate: VirtualRegisterId,
    body: impl FnOnce(&mut Builder<'_>) -> Result<(), SelectedInstructionError>,
) -> Result<(), SelectedInstructionError> {
    conditional_body(builder, row, predicate, true, body)
}

pub(crate) fn require_nonzero(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    predicate: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    conditional_body(builder, row, predicate, false, |builder| {
        let (kind, key) = builder.crash_form()?;
        builder.emit(kind, key, &[], super::super::structural::provenance(row))?;
        let instruction = builder.instructions.last().cloned().ok_or_else(failure)?;
        finish(
            builder,
            SelectedTerminator::OperationTrap {
                instruction,
                operation: row.operation,
            },
        )
    })
}

fn conditional_body(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    predicate: VirtualRegisterId,
    on_nonzero: bool,
    body: impl FnOnce(&mut Builder<'_>) -> Result<(), SelectedInstructionError>,
) -> Result<(), SelectedInstructionError> {
    let source = open_source_block(builder)?;
    let selected = allocate(builder)?;
    let continuation = allocate(builder)?;
    branch_on_nonzero(
        builder,
        row,
        source,
        predicate,
        if on_nonzero { selected } else { continuation },
        if on_nonzero { continuation } else { selected },
    )?;
    let origin = SelectedBlockOrigin::Operation {
        source,
        operation: row.operation,
    };
    builder.open_block = Some(OpenBlock {
        id: selected,
        origin,
        start: builder.instructions.len(),
    });
    body(builder)?;
    if builder.open_block.is_some() {
        jump(builder, row, source, continuation)?;
    }
    builder.open_block = Some(OpenBlock {
        id: continuation,
        origin,
        start: builder.instructions.len(),
    });
    Ok(())
}

pub(crate) fn while_nonzero(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    condition: impl FnOnce(&mut Builder<'_>) -> Result<VirtualRegisterId, SelectedInstructionError>,
    body: impl FnOnce(&mut Builder<'_>) -> Result<(), SelectedInstructionError>,
) -> Result<(), SelectedInstructionError> {
    let source = open_source_block(builder)?;
    let test = allocate(builder)?;
    let repeated = allocate(builder)?;
    let continuation = allocate(builder)?;
    let origin = SelectedBlockOrigin::Operation {
        source,
        operation: row.operation,
    };
    jump(builder, row, source, test)?;
    builder.open_block = Some(OpenBlock {
        id: test,
        origin,
        start: builder.instructions.len(),
    });
    let predicate = condition(builder)?;
    branch_on_nonzero(builder, row, source, predicate, repeated, continuation)?;
    builder.open_block = Some(OpenBlock {
        id: repeated,
        origin,
        start: builder.instructions.len(),
    });
    body(builder)?;
    jump(builder, row, source, test)?;
    builder.open_block = Some(OpenBlock {
        id: continuation,
        origin,
        start: builder.instructions.len(),
    });
    Ok(())
}

pub(crate) fn finish_installation_work(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<(), SelectedInstructionError> {
    let instruction = builder.instructions.last().cloned().ok_or_else(failure)?;
    if !matches!(
        instruction.kind,
        SelectedInstructionKind::InvokeNoNormal { .. }
    ) {
        return Err(failure());
    }
    finish(
        builder,
        SelectedTerminator::OperationInvokeNoNormal {
            instruction,
            operation: row.operation,
        },
    )
}

pub(crate) struct RefusalRegion {
    source: BlockId,
    operation: OperationId,
    continuation: SelectedBlockId,
}

pub(crate) fn begin_refusal_region(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
) -> Result<RefusalRegion, SelectedInstructionError> {
    Ok(RefusalRegion {
        source: open_source_block(builder)?,
        operation: row.operation,
        continuation: allocate(builder)?,
    })
}

pub(crate) fn refuse_unless(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    region: &RefusalRegion,
    predicate: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    if row.operation != region.operation || open_source_block(builder)? != region.source {
        return Err(failure());
    }
    let accepted = allocate(builder)?;
    branch_on_nonzero(
        builder,
        row,
        region.source,
        predicate,
        accepted,
        region.continuation,
    )?;
    builder.open_block = Some(OpenBlock {
        id: accepted,
        origin: SelectedBlockOrigin::Operation {
            source: region.source,
            operation: row.operation,
        },
        start: builder.instructions.len(),
    });
    Ok(())
}

pub(crate) fn finish_refusal_region(
    builder: &mut Builder<'_>,
    region: RefusalRegion,
) -> Result<(), SelectedInstructionError> {
    if builder.open_block.is_some() {
        return Err(failure());
    }
    builder.open_block = Some(OpenBlock {
        id: region.continuation,
        origin: SelectedBlockOrigin::Operation {
            source: region.source,
            operation: region.operation,
        },
        start: builder.instructions.len(),
    });
    Ok(())
}
