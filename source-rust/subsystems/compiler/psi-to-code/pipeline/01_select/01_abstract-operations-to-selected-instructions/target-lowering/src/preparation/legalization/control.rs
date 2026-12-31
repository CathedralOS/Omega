// Projects retained target control terminators and trailing cleanup calls into
// `LegalizedScalarTerminator` using only storage declarations and admitted
// obligation facts, leaving source correspondence to the independent audit.

use crate::preparation::LegalizationError;
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarReturn,
    LegalizedScalarReturnValue, LegalizedScalarSuccessor, LegalizedScalarTerminator,
    LegalizedStructuralCaseSource,
};
use optimization_unit::PsiProvenance;
use semantic_vocabulary::{EdgeId, MachineId};
use target_operations::{
    TargetControlBlock, TargetControlTerminator, TargetStructuralHomeOrigin,
    TargetStructuralReturnSource, TargetUnitOperation,
};

fn empty_cleanup_calls() -> std::sync::Arc<[(target_vocabulary::CallSiteOwner, LegalizedScalarCall)]>
{
    thread_local! {
        static EMPTY: std::sync::Arc<[(target_vocabulary::CallSiteOwner, LegalizedScalarCall)]> =
            std::sync::Arc::from([]);
    }
    EMPTY.with(std::sync::Arc::clone)
}

fn empty_runtime_indices() -> std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> {
    thread_local! {
        static EMPTY: std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> =
            std::sync::Arc::from([]);
    }
    EMPTY.with(std::sync::Arc::clone)
}

fn home_source(origin: &TargetStructuralHomeOrigin) -> LegalizedStructuralCaseSource {
    match origin {
        TargetStructuralHomeOrigin::OperationResult { operation, result } => {
            LegalizedStructuralCaseSource::OperationResult {
                operation: *operation,
                result: result.clone(),
            }
        }
        TargetStructuralHomeOrigin::BlockParameter { block, declaration } => {
            LegalizedStructuralCaseSource::BlockParameter {
                block: *block,
                declaration: declaration.clone(),
            }
        }
    }
}

fn bindings<'facts>(
    machine: MachineId,
    edge: EdgeId,
    semantic: &[abstract_operations::AbstractStructuralBinding],
    indices: &[std::sync::Arc<[target_operations::TargetStructuralRuntimeIndex]>],
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
) -> Result<Vec<legalized_operations::LegalizedStructuralBinding>, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    if semantic.len() != indices.len() {
        return Err(LegalizationError::custody());
    }
    if semantic.is_empty() {
        return Ok(Vec::new());
    }
    semantic
        .iter()
        .zip(indices)
        .map(|(semantic, indices)| {
            let resolved = if indices.is_empty() {
                empty_runtime_indices()
            } else {
                crate::preparation::legalization::runtime_indices::retained_operands(
                    facts,
                    machine,
                    PsiProvenance::Edge(edge),
                    indices,
                )?
                .into()
            };
            Ok(legalized_operations::LegalizedStructuralBinding {
                semantic: semantic.clone(),
                indices: resolved,
            })
        })
        .collect()
}

fn successor<'facts>(
    machine: MachineId,
    edge: &target_operations::TargetControlSuccessor,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
) -> Result<LegalizedScalarSuccessor, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    Ok(LegalizedScalarSuccessor {
        edge: edge.psi_edge,
        target: edge.target,
        bindings: edge.bindings.to_vec(),
        structural_bindings: bindings(
            machine,
            edge.psi_edge,
            &edge.structural_bindings,
            &edge.structural_indices,
            facts,
        )?,
        work: std::sync::Arc::clone(&edge.work),
        cleanup_calls: empty_cleanup_calls(),
    })
}

fn structural_arguments<'facts>(
    machine: MachineId,
    edge: EdgeId,
    arguments: &[target_operations::TargetStructuralArgument],
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
) -> Result<Vec<LegalizedScalarArgument>, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    arguments
        .iter()
        .map(|target| {
            Ok(LegalizedScalarArgument::Structural {
                semantic: terminal_psi::StructuralArgument {
                    place: target.place,
                    path: (target.path.to_vec()).into(),
                    access: target.access,
                },
                target: target.clone(),
                indices: crate::preparation::legalization::runtime_indices::retained_operands(
                    facts,
                    machine,
                    PsiProvenance::Edge(edge),
                    &target.indices,
                )?
                .into(),
            })
        })
        .collect()
}

pub(crate) fn project<'facts>(
    machine: MachineId,
    block: &TargetControlBlock,
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<LegalizedScalarTerminator, LegalizationError> {
    project_parts(
        machine,
        block.block,
        &block.terminator,
        &block.terminator_metadata,
        &block.operations,
        parameters,
        facts,
        types,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn project_parts<'facts>(
    machine: MachineId,
    block_id: semantic_vocabulary::BlockId,
    terminator: &TargetControlTerminator,
    metadata: &target_operations::TargetOperationMetadata,
    operations: &[target_operations::TargetInstruction],
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    types: &crate::preparation::native_geometry::ModuleTypes,
) -> Result<LegalizedScalarTerminator, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let returned = |edge, value| {
        LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge,
            value,
            work: std::sync::Arc::clone(&metadata.work),
            effect: metadata.effect,
            ownership: std::sync::Arc::clone(&metadata.ownership),
        })
    };
    let mut result = match terminator {
        TargetControlTerminator::Return { psi_edge, .. } => {
            returned(*psi_edge, LegalizedScalarReturnValue::Unit)
        }
        TargetControlTerminator::ReturnScalar {
            psi_edge,
            source_value,
            expression,
            ..
        } => returned(
            *psi_edge,
            LegalizedScalarReturnValue::Value {
                value: *source_value,
                scalar_type: types
                    .scalar(expression.scalar_type())
                    .ok_or_else(LegalizationError::custody)?,
            },
        ),
        TargetControlTerminator::ReturnStructural {
            psi_edge, source, ..
        } => {
            let value = match source {
                TargetStructuralReturnSource::SharedDescriptor { place } => {
                    LegalizedScalarReturnValue::SharedDescriptor { place: *place }
                }
                TargetStructuralReturnSource::Parameter(parameter) => {
                    LegalizedScalarReturnValue::StructuralParameter {
                        place: parameter.place,
                    }
                }
                TargetStructuralReturnSource::Home(home) => {
                    LegalizedScalarReturnValue::Structural {
                        source: home_source(&home.origin),
                    }
                }
            };
            returned(*psi_edge, value)
        }
        TargetControlTerminator::Jump { successor: edge } => LegalizedScalarTerminator::Jump {
            successor: successor(machine, edge, facts)?,
            effect: metadata.effect,
            ownership: std::sync::Arc::clone(&metadata.ownership),
        },
        TargetControlTerminator::Conditional {
            condition_source,
            when_true,
            when_false,
            ..
        } => LegalizedScalarTerminator::Conditional {
            condition: *condition_source,
            when_true: successor(machine, when_true, facts)?,
            when_false: successor(machine, when_false, facts)?,
            effect: metadata.effect,
            ownership: std::sync::Arc::clone(&metadata.ownership),
        },
        TargetControlTerminator::EliminateEmpty {
            psi_edge,
            source,
            path,
        } => LegalizedScalarTerminator::EliminateEmpty {
            psi_edge: *psi_edge,
            source: *source,
            path: std::sync::Arc::clone(path),
            work: std::sync::Arc::clone(&metadata.work),
            effect: metadata.effect,
            ownership: std::sync::Arc::clone(&metadata.ownership),
        },
        TargetControlTerminator::Crash {
            psi_edge,
            cause,
            site_guard,
            frontier_lower_bound,
        } => LegalizedScalarTerminator::Crash {
            psi_edge: *psi_edge,
            cause: *cause,
            site_guard: std::sync::Arc::clone(site_guard),
            frontier_lower_bound: std::sync::Arc::clone(frontier_lower_bound),
            work: std::sync::Arc::clone(&metadata.work),
            effect: metadata.effect,
            ownership: std::sync::Arc::clone(&metadata.ownership),
        },
        TargetControlTerminator::PrivilegeExit {
            psi_edge,
            machine_control,
            interrupt_control,
            kind,
            operands,
            restored_registers,
        } => {
            let restored_registers = match restored_registers {
                Some(regs) => Some(legalized_operations::LegalizedPrivilegeExitRegisters {
                    source: regs.source.place,
                    access: regs.source.access,
                    path: std::sync::Arc::from(regs.source.path.as_slice()),
                    indices: crate::preparation::legalization::runtime_indices::retained_operands(
                        facts,
                        machine,
                        terminal_psi::ExecutionSite::Block(block_id),
                        &regs.indices,
                    )?
                    .into(),
                }),
                None => None,
            };
            LegalizedScalarTerminator::PrivilegeExit {
                psi_edge: *psi_edge,
                machine_control: *machine_control,
                interrupt_control: *interrupt_control,
                kind: *kind,
                operands: operands
                    .iter()
                    .map(|operand| operand.source_value())
                    .collect(),
                restored_registers,
                work: std::sync::Arc::clone(&metadata.work),
                effect: metadata.effect,
                ownership: std::sync::Arc::clone(&metadata.ownership),
            }
        }
        TargetControlTerminator::ExternalCompletion {
            psi_edge,
            boundary,
            kind,
            binding,
            arguments,
            structural_arguments,
            requirement_obligations,
            frontier_lower_bound,
        } => LegalizedScalarTerminator::ExternalCompletion {
            psi_edge: *psi_edge,
            boundary: *boundary,
            kind: *kind,
            arguments: std::sync::Arc::clone(arguments),
            binding: binding.clone(),
            structural_arguments: std::sync::Arc::clone(structural_arguments),
            requirement_obligations: std::sync::Arc::clone(requirement_obligations),
            frontier_lower_bound: std::sync::Arc::clone(frontier_lower_bound),
            work: std::sync::Arc::clone(&metadata.work),
            effect: metadata.effect,
            ownership: std::sync::Arc::clone(&metadata.ownership),
        },
        TargetControlTerminator::InvokeNoNormal {
            psi_edge,
            callee,
            call_plan,
            scalar_arguments,
            arguments,
            access_bindings,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            declared_result,
        } => {
            let mut actuals = scalar_arguments
                .iter()
                .map(LegalizedScalarArgument::from)
                .collect::<Vec<_>>();
            actuals.extend(structural_arguments(machine, *psi_edge, arguments, facts)?);
            let call = LegalizedScalarCall {
                suspension_crossing: None,
                descriptor_origins: std::sync::Arc::from([]),
                access_bindings: std::sync::Arc::clone(access_bindings),
                source: target_operations::NativeCallOrigin::Authored,
                target: target_operations::AbstractCallTarget::Machine(*callee),
                call_plan: call_plan.clone(),
                arguments: actuals.into(),
                result_placement: call_plan.result.clone(),
                structural_result: None,
                claim_transfers: std::sync::Arc::clone(claim_transfers),
                requirement_obligations: std::sync::Arc::clone(requirement_obligations),
                crash_continuations: std::sync::Arc::clone(crash_continuations),
            };
            call.validate_no_normal_shape()
                .map_err(|cause| LegalizationError::custody_with_cause(cause))?;
            call.validate_source(&metadata.ownership)
                .map_err(|cause| LegalizationError::custody_with_cause(cause))?;
            LegalizedScalarTerminator::InvokeNoNormal {
                psi_edge: *psi_edge,
                call: std::sync::Arc::new(call),
                declared_result: declared_result.clone(),
                work: std::sync::Arc::clone(&metadata.work),
                effect: metadata.effect,
                ownership: std::sync::Arc::clone(&metadata.ownership),
            }
        }
        TargetControlTerminator::StructuralCase {
            psi_block,
            source,
            path,
            indices,
            byte_offset,
            layout,
            pointer_slots,
            region_byte_size,
            cases,
        } => {
            // Scalar-descriptor chases require a different lowering.
            if pointer_slots.iter().any(|slot| slot.scalar_descriptor)
                || byte_offset
                    .checked_add(layout.shape.byte_size)
                    .is_none_or(|end| end > *region_byte_size)
                || cases.len() != layout.cases.len()
            {
                return Err(LegalizationError::custody());
            }
            // The checked block owns the discriminator's read before any case edge.
            let indices = if indices.is_empty() {
                empty_runtime_indices()
            } else {
                crate::preparation::legalization::runtime_indices::retained_operands(
                    facts,
                    machine,
                    terminal_psi::ExecutionSite::Block(*psi_block),
                    indices,
                )?
                .into()
            };
            let selected_source = match source {
                target_operations::TargetStructuralCaseSource::Home(home) => {
                    home_source(&home.origin)
                }
                target_operations::TargetStructuralCaseSource::Parameter { parameter, .. }
                | target_operations::TargetStructuralCaseSource::BorrowedParameter {
                    parameter,
                    ..
                } => {
                    let declaration = parameters
                        .iter()
                        .find(|declaration| declaration.place == parameter.place)
                        .ok_or(LegalizationError::custody())?
                        .clone();
                    if matches!(
                        source,
                        target_operations::TargetStructuralCaseSource::Parameter { .. }
                    ) {
                        LegalizedStructuralCaseSource::Parameter { declaration }
                    } else {
                        LegalizedStructuralCaseSource::BorrowedParameter { declaration }
                    }
                }
                target_operations::TargetStructuralCaseSource::BorrowedBlockParameter {
                    parameter,
                    ..
                } => LegalizedStructuralCaseSource::BorrowedParameter {
                    declaration: parameter.clone(),
                },
            };
            let cases = cases
                .iter()
                .map(|case| {
                    Ok(legalized_operations::LegalizedStructuralCaseSuccessor {
                        edge: case.psi_edge,
                        target: case.target,
                        case: case.case,
                        case_tag: case.case_tag,
                        payloads: case
                            .payloads
                            .iter()
                            .enumerate()
                            .map(|(position, payload)| {
                                Ok(legalized_operations::LegalizedStructuralCasePayload {
                                    field: payload.field,
                                    field_byte_offset: payload.field_byte_offset,
                                    parameter: legalized_operations::LegalizedValueDefinition {
                                        value: payload.parameter.value,
                                        scalar_type: types
                                            .scalar(payload.parameter.scalar_type)
                                            .ok_or_else(LegalizationError::custody)?,
                                        definition_site:
                                            optimization_unit::ValueDefinitionSite::BlockParameter {
                                                block: case.target,
                                                position: u32::try_from(position).map_err(
                                                    |cause| {
                                                        LegalizationError::custody_with_cause(cause)
                                                    },
                                                )?,
                                            },
                                    },
                                })
                            })
                            .collect::<Result<Vec<_>, LegalizationError>>()?
                            .into(),
                        structural_bindings: bindings(
                            machine,
                            case.psi_edge,
                            &case.structural_bindings,
                            &case.structural_indices,
                            facts,
                        )?
                        .into(),
                        cleanup_actions: std::sync::Arc::clone(&case.cleanup_actions),
                        cleanup_calls: empty_cleanup_calls(),
                        work: std::sync::Arc::clone(&case.work),
                    })
                })
                .collect::<Result<Vec<_>, LegalizationError>>()?;
            LegalizedScalarTerminator::StructuralCase {
                psi_block: *psi_block,
                source: selected_source,
                path: std::sync::Arc::clone(path),
                indices,
                root_shape: source.layout().shape(),
                byte_offset: *byte_offset,
                layout: std::sync::Arc::clone(layout),
                pointer_slots: std::sync::Arc::clone(pointer_slots),
                region_byte_size: *region_byte_size,
                cases: cases.into(),
                effect: metadata.effect,
                ownership: std::sync::Arc::clone(&metadata.ownership),
            }
        }
    };
    let first_cleanup = operations
        .iter()
        .position(|operation| matches!(&operation.kind, TargetUnitOperation::CleanupCall { .. }))
        .unwrap_or(operations.len());
    let mut calls = Vec::with_capacity(operations.len() - first_cleanup);
    for operation in &operations[first_cleanup..] {
        if operation.source.is_some() {
            return Err(LegalizationError::instruction_metadata(
                "compiler cleanup call carries authored instruction metadata",
            ));
        }
        let TargetUnitOperation::CleanupCall {
            owner,
            callee,
            call_plan,
            arguments,
            claim_transfers,
            requirement_obligations,
        } = &operation.kind
        else {
            return Err(LegalizationError::custody());
        };
        let edge = owner.edge().ok_or(LegalizationError::custody())?;
        calls.push((
            *owner,
            LegalizedScalarCall {
                suspension_crossing: None,
                descriptor_origins: std::sync::Arc::from([]),
                access_bindings: std::sync::Arc::from([]),
                source: target_operations::NativeCallOrigin::Authored,
                target: target_operations::AbstractCallTarget::Machine(*callee),
                call_plan: call_plan.clone(),
                arguments: structural_arguments(machine, edge, arguments, facts)?.into(),
                result_placement: None,
                structural_result: None,
                claim_transfers: std::sync::Arc::clone(claim_transfers),
                requirement_obligations: std::sync::Arc::clone(requirement_obligations),
                crash_continuations: std::sync::Arc::from([]),
            },
        ));
    }
    if calls.is_empty() {
        return Ok(result);
    }
    if let LegalizedScalarTerminator::Return(returned) = result {
        if calls
            .iter()
            .any(|(owner, _)| owner.edge() != Some(returned.edge))
        {
            return Err(LegalizationError::custody());
        }
        return Ok(LegalizedScalarTerminator::ReturnCleanup {
            returned,
            calls: calls.into(),
        });
    }
    match &mut result {
        LegalizedScalarTerminator::Jump { successor, .. } => {
            if calls
                .iter()
                .any(|(owner, _)| owner.edge() != Some(successor.edge))
            {
                return Err(LegalizationError::custody());
            }
            successor.cleanup_calls = calls.into();
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            let mut true_calls = Vec::new();
            let mut false_calls = Vec::new();
            for (owner, call) in calls {
                if owner.edge() == Some(when_true.edge) {
                    true_calls.push((owner, call));
                } else if owner.edge() == Some(when_false.edge) {
                    false_calls.push((owner, call));
                } else {
                    return Err(LegalizationError::custody());
                }
            }
            when_true.cleanup_calls = true_calls.into();
            when_false.cleanup_calls = false_calls.into();
        }
        LegalizedScalarTerminator::StructuralCase { cases, .. } => {
            let cases = std::sync::Arc::get_mut(cases)
                .expect("freshly legalized StructuralCase cases are uniquely owned");
            let mut per_case: Vec<Vec<_>> = vec![Vec::new(); cases.len()];
            for (owner, call) in calls {
                let index = cases
                    .iter()
                    .position(|case| owner.edge() == Some(case.edge))
                    .ok_or(LegalizationError::custody())?;
                per_case[index].push((owner, call));
            }
            for (case, case_calls) in cases.iter_mut().zip(per_case) {
                if !case_calls.is_empty() {
                    case.cleanup_calls = case_calls.into();
                }
            }
        }
        LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::InvokeNoNormal { .. }
        | LegalizedScalarTerminator::ExternalCompletion { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. }
        | LegalizedScalarTerminator::Return(_)
        | LegalizedScalarTerminator::ReturnCleanup { .. } => {
            return Err(LegalizationError::custody());
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use semantic_vocabulary::BlockId;
    use target_operations::{TargetInstruction, TargetOperationMetadata};
    use target_vocabulary::CallSiteOwner;

    #[test]
    fn return_cleanup_rejects_cleanup_call_owned_by_another_edge() {
        let closed =
            terminal_codec::ClosedTerminalModule::new(terminal_psi::TerminalModule::declarations())
                .unwrap();
        let types = crate::preparation::native_geometry::ModuleTypes::of(&closed);
        let machine = MachineId::new(1).unwrap();
        let return_edge = EdgeId::new(10).unwrap();
        let foreign_edge = EdgeId::new(20).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::MicrosoftX64,
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let make_block = |cleanup_edge: EdgeId| TargetControlBlock {
            block: BlockId::new(1).unwrap(),
            parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([]),
            operations: vec![TargetInstruction {
                source: None,
                kind: TargetUnitOperation::CleanupCall {
                    owner: CallSiteOwner::CleanupAction {
                        edge: cleanup_edge,
                        action_ordinal: 0,
                    },
                    callee: MachineId::new(2).unwrap(),
                    call_plan: call_plan.clone(),
                    arguments: Vec::new().into(),
                    claim_transfers: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            }]
            .into(),
            terminator: TargetControlTerminator::Return {
                psi_edge: return_edge,
                cleanup_actions: std::sync::Arc::from([]),
            },
            terminator_metadata: TargetOperationMetadata {
                work: std::sync::Arc::from([]),
                effect: operation_evidence::provenance::EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: std::sync::Arc::from([]),
            },
        };

        // Positive: cleanup call on the return block's own edge succeeds.
        assert!(matches!(
            project(machine, &make_block(return_edge), &[], &[], &types),
            Ok(LegalizedScalarTerminator::ReturnCleanup { .. })
        ));
        // Negative: cleanup call attributed to another edge fails closed.
        assert!(project(machine, &make_block(foreign_edge), &[], &[], &types).is_err());
    }
}
