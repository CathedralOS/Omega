//! Source correspondence is checked before the instruction graph is retired.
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
pub fn prepare_function_origin(function: &SelectedFunction) -> FragmentFunctionOrigin {
    let calls_sorted = function.calls.is_sorted_by_key(|row| row.instruction);
    FragmentFunctionOrigin {
        entry_block: function.entry_block,
        machine: function.machine,
        attachment: function.attachment,
        provenance: function.provenance.clone(),
        blocks: function
            .blocks
            .iter()
            .map(|block| FragmentBlockOrigin {
                id: block.id,
                instructions: block
                    .instructions
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&block.terminator)))
                    .map(|instruction| {
                        let control =
                            control_provenance(function, calls_sorted, block, instruction);
                        let import_free = if let SelectedInstructionKind::NormalizedForeignCall {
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
    calls_sorted: bool,
    block: &SelectedBlock,
    instruction: &SelectedInstruction,
) -> Result<FunctionFragmentControlProvenance, ResolvedFragmentEmissionError> {
    if let selected_instructions::selected_call_pattern!(target, ..) = instruction.kind {
        let row = if calls_sorted {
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
        } else {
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
                _ => return Err(ResolvedFragmentEmissionError::ArtifactMismatch),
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
    Ok(match &block.terminator {
        SelectedTerminator::InvokeNoNormal {
            instruction: terminal,
            ..
        }
        | SelectedTerminator::OperationInvokeNoNormal {
            instruction: terminal,
            ..
        }
        | SelectedTerminator::TailCall {
            instruction: terminal,
            ..
        } if terminal.id == instruction.id => {
            return Err(ResolvedFragmentEmissionError::ArtifactMismatch);
        }
        SelectedTerminator::EliminateEmpty {
            instruction: terminal,
            psi_edge,
        } if terminal.id == instruction.id => FunctionFragmentControlProvenance::EliminateEmpty {
            psi_edge: *psi_edge,
        },
        SelectedTerminator::OperationTrap {
            instruction: terminal,
            operation,
        } if terminal.id == instruction.id => FunctionFragmentControlProvenance::OperationTrap {
            operation: *operation,
        },
        SelectedTerminator::Crash {
            instruction: terminal,
            psi_edge,
            cause,
            ..
        } if terminal.id == instruction.id => FunctionFragmentControlProvenance::Crash {
            psi_edge: *psi_edge,
            cause: *cause,
        },
        SelectedTerminator::PrivilegeExit {
            instruction: terminal,
            psi_edge,
            ..
        } if terminal.id == instruction.id => FunctionFragmentControlProvenance::PrivilegeExit {
            psi_edge: *psi_edge,
        },
        SelectedTerminator::Jump {
            instruction: jump,
            successor,
        } if jump.id == instruction.id => FunctionFragmentControlProvenance::Jump {
            successor: Box::new(successor_provenance(successor)?),
        },
        SelectedTerminator::ConditionalBranch {
            instruction: branch,
            when_nonzero,
            when_zero,
        } if branch.id == instruction.id => FunctionFragmentControlProvenance::ConditionalBranch {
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
        } if branch.id == instruction.id => FunctionFragmentControlProvenance::ConditionalBranch {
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
            instruction: branch,
            when_less,
            when_not_less,
        } if branch.id == instruction.id => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::U64LessThanV1,
            when_taken: Box::new(successor_provenance(when_less)?),
            when_fallthrough: Box::new(successor_provenance(when_not_less)?),
        },
        SelectedTerminator::ConditionalBranchI64LessThan {
            instruction: branch,
            when_less,
            when_not_less,
        } if branch.id == instruction.id => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::I64LessThanV1,
            when_taken: Box::new(successor_provenance(when_less)?),
            when_fallthrough: Box::new(successor_provenance(when_not_less)?),
        },
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction: branch,
            when_not_less,
            when_less,
        } if branch.id == instruction.id => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::U64GreaterOrEqualV1,
            when_taken: Box::new(successor_provenance(when_not_less)?),
            when_fallthrough: Box::new(successor_provenance(when_less)?),
        },
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction: branch,
            when_not_less,
            when_less,
        } if branch.id == instruction.id => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::I64GreaterOrEqualV1,
            when_taken: Box::new(successor_provenance(when_not_less)?),
            when_fallthrough: Box::new(successor_provenance(when_less)?),
        },
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            instruction: branch,
            when_less_or_equal,
            when_greater,
        } if branch.id == instruction.id => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::U64LessOrEqualV1,
            when_taken: Box::new(successor_provenance(when_less_or_equal)?),
            when_fallthrough: Box::new(successor_provenance(when_greater)?),
        },
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            instruction: branch,
            when_greater,
            when_less_or_equal,
        } if branch.id == instruction.id => FunctionFragmentControlProvenance::ConditionalBranch {
            predicate: FunctionFragmentConditionalBranchPredicate::U64GreaterThanV1,
            when_taken: Box::new(successor_provenance(when_greater)?),
            when_fallthrough: Box::new(successor_provenance(when_less_or_equal)?),
        },
        SelectedTerminator::HostedExitProcess {
            instruction: exited,
            completion_edge,
        } if exited.id == instruction.id => FunctionFragmentControlProvenance::HostedExitProcess {
            completion_edge: *completion_edge,
        },
        SelectedTerminator::Return {
            instruction: returned,
            psi_return_edge,
        } if returned.id == instruction.id => FunctionFragmentControlProvenance::Return {
            psi_return_edge: *psi_return_edge,
        },
        _ => FunctionFragmentControlProvenance::None,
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
