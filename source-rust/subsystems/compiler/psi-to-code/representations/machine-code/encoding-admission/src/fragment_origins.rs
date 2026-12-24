// Support module projecting source-correspondence and control-flow provenance (`FragmentOrigins`) before the instruction graph is retired.
use machine_code::fragment_origins::*;
use machine_code::{
    FunctionFragmentConditionalBranchPredicate, FunctionFragmentControlProvenance,
    FunctionFragmentSuccessorProvenance,
};
use selected_instructions::{
    SelectedBlock, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    SelectedSuccessor, SelectedTerminator, terminator_instruction,
};

pub fn prepare_fragment_origins(
    program: &post_allocation_machine::PostAllocationMachineProgram,
) -> FragmentOrigins {
    FragmentOrigins {
        psi: program.psi,
        work_schedule: program.work_schedule,
        selected: selected_instructions::SelectedInstructionPlanHandle::of(
            &program.machine.selected,
        ),
        target: program.target,
        entry: program.entry,
        functions: program
            .functions
            .iter()
            .map(prepare_function_origin)
            .collect(),
    }
}
#[derive(Clone, Copy)]
enum CallsOrder {
    StrictlySorted,
    SortedWithDuplicates,
    Unsorted,
}

#[derive(Clone, Copy)]
pub struct FunctionOriginCursor {
    calls_order: CallsOrder,
    call_cursor: usize,
}

impl FunctionOriginCursor {
    pub fn new(function: &SelectedFunction) -> Self {
        Self {
            calls_order: classify_calls_order(function),
            call_cursor: 0,
        }
    }

    pub fn control_for(
        &mut self,
        function: &selected_instructions::SelectedFunctionContracts,
        block: &SelectedBlock,
        terminal_id: selected_instructions::SelectedInstructionId,
        instruction: &SelectedInstruction,
    ) -> Result<FunctionFragmentControlProvenance, ResolvedFragmentEmissionError> {
        control_provenance(
            function,
            self.calls_order,
            &mut self.call_cursor,
            block,
            terminal_id,
            instruction,
        )
    }

    pub fn import_free_for(
        function: &selected_instructions::SelectedFunctionContracts,
        instruction: &SelectedInstruction,
    ) -> Result<bool, ResolvedFragmentEmissionError> {
        if let SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } =
            instruction.kind
        {
            function
                .normalized_foreign_calls
                .get(ordinal as usize)
                .filter(|call| call.instruction == instruction.id && call.call.boundary == boundary)
                .map(|call| {
                    call.call.binding.import_locator().is_none()
                        && call.call.binding.fixed_activation().is_none()
                })
                .ok_or(ResolvedFragmentEmissionError::RootMismatch)
        } else {
            Ok(false)
        }
    }
}

fn classify_calls_order(function: &selected_instructions::SelectedFunctionContracts) -> CallsOrder {
    if function.calls.len() <= 1 {
        return CallsOrder::StrictlySorted;
    }
    let mut strictly_sorted = true;
    for pair in function.calls.windows(2) {
        if pair[0].instruction > pair[1].instruction {
            return CallsOrder::Unsorted;
        }
        if pair[0].instruction == pair[1].instruction {
            strictly_sorted = false;
        }
    }
    if strictly_sorted {
        CallsOrder::StrictlySorted
    } else {
        CallsOrder::SortedWithDuplicates
    }
}

pub fn prepare_function_origin(function: &SelectedFunction) -> FragmentFunctionOrigin {
    let calls_order = classify_calls_order(function);
    let mut call_cursor = 0usize;
    FragmentFunctionOrigin {
        entry_block: function.entry_block,
        machine: function.machine,
        attachment: function.attachment,
        provenance: function.provenance.clone(),
        blocks: function
            .blocks
            .iter()
            .map(|block| {
                let terminal_id = terminator_instruction(&block.terminator).id;
                FragmentBlockOrigin {
                    id: block.id,
                    instructions: block
                        .instructions
                        .iter()
                        .chain(std::iter::once(terminator_instruction(&block.terminator)))
                        .map(|instruction| {
                            let control = control_provenance(
                                function,
                                calls_order,
                                &mut call_cursor,
                                block,
                                terminal_id,
                                instruction,
                            );
                            let import_free =
                                if let SelectedInstructionKind::NormalizedForeignCall {
                                    boundary,
                                    ordinal,
                                } = instruction.kind
                                {
                                    function
                                        .normalized_foreign_calls
                                        .get(ordinal as usize)
                                        .filter(|call| {
                                            call.instruction == instruction.id
                                                && call.call.boundary == boundary
                                        })
                                        .map(|call| {
                                            call.call.binding.import_locator().is_none()
                                                && call.call.binding.fixed_activation().is_none()
                                        })
                                        .ok_or(ResolvedFragmentEmissionError::RootMismatch)
                                } else {
                                    Ok(false)
                                };
                            prepare_instruction_origin(instruction, control, import_free)
                        })
                        .collect(),
                }
            })
            .collect(),
    }
}
pub fn prepare_fixup_origin(instruction: &SelectedInstruction) -> FragmentInstructionOrigin {
    prepare_instruction_origin(
        instruction,
        Ok(FunctionFragmentControlProvenance::None),
        Ok(false),
    )
}
fn prepare_instruction_origin(
    instruction: &SelectedInstruction,
    control: Result<FunctionFragmentControlProvenance, ResolvedFragmentEmissionError>,
    import_free: Result<bool, ResolvedFragmentEmissionError>,
) -> FragmentInstructionOrigin {
    FragmentInstructionOrigin::from_parts(
        instruction.id,
        instruction.provenance.clone(),
        control,
        instruction.kind.machine_callee(),
        if let SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } =
            instruction.kind
        {
            Some((boundary, ordinal))
        } else {
            None
        },
        if let SelectedInstructionKind::ImageAddress { reference } = instruction.kind {
            Some(reference)
        } else {
            None
        },
        import_free,
    )
}
fn require(condition: bool) -> Result<(), ResolvedFragmentEmissionError> {
    if condition {
        Ok(())
    } else {
        Err(ResolvedFragmentEmissionError::ArtifactMismatch)
    }
}

fn control_provenance(
    function: &selected_instructions::SelectedFunctionContracts,
    calls_order: CallsOrder,
    call_cursor: &mut usize,
    block: &SelectedBlock,
    terminal_id: selected_instructions::SelectedInstructionId,
    instruction: &SelectedInstruction,
) -> Result<FunctionFragmentControlProvenance, ResolvedFragmentEmissionError> {
    if let selected_instructions::selected_call_pattern!(target, ..) = instruction.kind {
        let row = match calls_order {
            CallsOrder::StrictlySorted => {
                if let Some(row) = function.calls.get(*call_cursor)
                    && row.instruction == instruction.id
                {
                    *call_cursor += 1;
                    row
                } else {
                    let pos = function
                        .calls
                        .binary_search_by_key(&instruction.id, |row| row.instruction)
                        .map_err(|_| ResolvedFragmentEmissionError::ArtifactMismatch)?;
                    *call_cursor = pos + 1;
                    &function.calls[pos]
                }
            }
            CallsOrder::SortedWithDuplicates => {
                let pos = function
                    .calls
                    .binary_search_by_key(&instruction.id, |row| row.instruction)
                    .map_err(|_| ResolvedFragmentEmissionError::ArtifactMismatch)?;
                let has_dup = (pos > 0 && function.calls[pos - 1].instruction == instruction.id)
                    || (pos + 1 < function.calls.len()
                        && function.calls[pos + 1].instruction == instruction.id);
                if has_dup {
                    return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
                }
                &function.calls[pos]
            }
            CallsOrder::Unsorted => {
                let mut rows = function
                    .calls
                    .iter()
                    .filter(|row| row.instruction == instruction.id);
                let row = rows
                    .next()
                    .ok_or(ResolvedFragmentEmissionError::ArtifactMismatch)?;
                if rows.next().is_some() {
                    return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
                }
                row
            }
        };
        if selected_instructions::SelectedCallTarget::from_native(row.call.target) != target {
            return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
        }
        if matches!(instruction.kind, SelectedInstructionKind::TailCall { .. }) {
            let SelectedTerminator::TailCall {
                instruction: terminal,
                psi_return_edge,
            } = &block.terminator
            else {
                return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
            };
            if terminal.id != instruction.id
                || !matches!(row.owner, target_vocabulary::CallSiteOwner::Operation(_))
            {
                return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
            }
            return Ok(FunctionFragmentControlProvenance::TailCall {
                target,
                owner: row.owner,
                psi_return_edge: *psi_return_edge,
            });
        }
        if matches!(
            instruction.kind,
            SelectedInstructionKind::InvokeNoNormal { .. }
        ) {
            let (terminal, owner) = match &block.terminator {
                SelectedTerminator::InvokeNoNormal {
                    instruction,
                    psi_edge,
                } => (
                    instruction,
                    target_vocabulary::CallSiteOwner::InvokeNoNormal(*psi_edge),
                ),
                SelectedTerminator::OperationInvokeNoNormal {
                    instruction,
                    operation,
                } => (
                    instruction,
                    target_vocabulary::CallSiteOwner::Installation {
                        operation: *operation,
                        role: target_vocabulary::InstallationCallRole::Work,
                    },
                ),
                SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::OperationTrap { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::PrivilegeExit { .. }
                | SelectedTerminator::HostedExitProcess { .. }
                | SelectedTerminator::Jump { .. }
                | SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                | SelectedTerminator::Return { .. }
                | SelectedTerminator::TailCall { .. } => {
                    return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
                }
            };
            if terminal.id != instruction.id || row.owner != owner {
                return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
            }
        } else if matches!(
            row.owner,
            target_vocabulary::CallSiteOwner::InvokeNoNormal(_)
                | target_vocabulary::CallSiteOwner::Installation {
                    role: target_vocabulary::InstallationCallRole::Work,
                    ..
                }
        ) {
            return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
        }
        return Ok(FunctionFragmentControlProvenance::InternalCall {
            target,
            owner: row.owner,
        });
    }
    if let SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } = instruction.kind {
        let row = function
            .normalized_foreign_calls
            .get(ordinal as usize)
            .ok_or(ResolvedFragmentEmissionError::ArtifactMismatch)?;
        if row.instruction != instruction.id || row.call.boundary != boundary {
            return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
        }
        return Ok(FunctionFragmentControlProvenance::NormalizedForeignCall {
            invocation_site: row.invocation_site,
            boundary,
            ordinal,
        });
    }
    if terminal_id != instruction.id {
        return Ok(FunctionFragmentControlProvenance::None);
    }
    Ok(match &block.terminator {
        SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::TailCall { .. } => {
            return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
        }
        SelectedTerminator::EliminateEmpty { psi_edge, .. } => {
            FunctionFragmentControlProvenance::EliminateEmpty {
                psi_edge: *psi_edge,
            }
        }
        SelectedTerminator::OperationTrap { operation, .. } => {
            FunctionFragmentControlProvenance::OperationTrap {
                operation: *operation,
            }
        }
        SelectedTerminator::Crash {
            psi_edge, cause, ..
        } => FunctionFragmentControlProvenance::Crash {
            psi_edge: *psi_edge,
            cause: *cause,
        },
        SelectedTerminator::PrivilegeExit { psi_edge, .. } => {
            FunctionFragmentControlProvenance::PrivilegeExit {
                psi_edge: *psi_edge,
            }
        }
        SelectedTerminator::Jump { successor, .. } => FunctionFragmentControlProvenance::Jump {
            successor: Box::new(successor_provenance(successor)?),
        },
        SelectedTerminator::ConditionalBranch {
            instruction: branch,
            when_nonzero,
            when_zero,
        } => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: if branch.kind
                == selected_instructions::SelectedInstructionKind::BranchIfNonZeroI64
            {
                FunctionFragmentConditionalBranchPredicate::BranchIfNonZeroI64V1
            } else {
                FunctionFragmentConditionalBranchPredicate::NonZeroV1
            },
            when_taken: Box::new(successor_provenance(when_nonzero)?),
            when_fallthrough: Box::new(successor_provenance(when_zero)?),
        },
        SelectedTerminator::ConditionalBranchZero {
            instruction: branch,
            when_zero,
            when_nonzero,
        } => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: if branch.kind
                == selected_instructions::SelectedInstructionKind::BranchIfZeroI64
            {
                FunctionFragmentConditionalBranchPredicate::BranchIfZeroI64V1
            } else {
                FunctionFragmentConditionalBranchPredicate::ZeroV1
            },
            when_taken: Box::new(successor_provenance(when_zero)?),
            when_fallthrough: Box::new(successor_provenance(when_nonzero)?),
        },
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        } => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::U64LessThanV1,
            when_taken: Box::new(successor_provenance(when_less)?),
            when_fallthrough: Box::new(successor_provenance(when_not_less)?),
        },
        SelectedTerminator::ConditionalBranchI64LessThan {
            when_less,
            when_not_less,
            ..
        } => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::I64LessThanV1,
            when_taken: Box::new(successor_provenance(when_less)?),
            when_fallthrough: Box::new(successor_provenance(when_not_less)?),
        },
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::U64GreaterOrEqualV1,
            when_taken: Box::new(successor_provenance(when_not_less)?),
            when_fallthrough: Box::new(successor_provenance(when_less)?),
        },
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::I64GreaterOrEqualV1,
            when_taken: Box::new(successor_provenance(when_not_less)?),
            when_fallthrough: Box::new(successor_provenance(when_less)?),
        },
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal,
            when_greater,
            ..
        } => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::U64LessOrEqualV1,
            when_taken: Box::new(successor_provenance(when_less_or_equal)?),
            when_fallthrough: Box::new(successor_provenance(when_greater)?),
        },
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::U64GreaterThanV1,
            when_taken: Box::new(successor_provenance(when_greater)?),
            when_fallthrough: Box::new(successor_provenance(when_less_or_equal)?),
        },
        SelectedTerminator::HostedExitProcess {
            completion_edge, ..
        } => FunctionFragmentControlProvenance::HostedExitProcess {
            completion_edge: *completion_edge,
        },
        SelectedTerminator::Return {
            psi_return_edge, ..
        } => FunctionFragmentControlProvenance::Return {
            psi_return_edge: *psi_return_edge,
        },
    })
}

fn successor_provenance(
    successor: &SelectedSuccessor,
) -> Result<FunctionFragmentSuccessorProvenance, ResolvedFragmentEmissionError> {
    require(
        successor.role == selected_instructions::SelectedSuccessorRole::Semantic
            || successor.work.is_empty(),
    )?;
    Ok(FunctionFragmentSuccessorProvenance {
        role: successor.role,
        psi_edge: successor.psi_edge,
        block: successor.block,
        source_target: successor.source_target,
        bindings: successor
            .bindings
            .iter()
            .map(|binding| binding.semantic)
            .collect(),
        work: successor.work.clone(),
    })
}

pub fn check_successor_provenance(
    source: &SelectedSuccessor,
    actual: &FunctionFragmentSuccessorProvenance,
) -> Result<(), ResolvedFragmentEmissionError> {
    require(
        actual.role == source.role
            && actual.psi_edge == source.psi_edge
            && (actual.role == selected_instructions::SelectedSuccessorRole::Semantic
                || actual.work.is_empty())
            && actual.block == source.block
            && actual.source_target == source.source_target
            && actual
                .bindings
                .iter()
                .copied()
                .eq(source.bindings.iter().map(|binding| binding.semantic))
            && actual.work == source.work,
    )
}
