// Support module in `machine` that lowers Terminal Psi block terminators into `AbstractOperation` terminators while verifying target block existence, binding arity, and return-shape agreement.

use super::LoweringError;
use abstract_operations::{AbstractOperation, AbstractSuccessor, ValueBinding};
use semantic_vocabulary::ValueId;
use terminal_psi::{TerminalAffineCleanupAction, TerminalMachine, Terminator, ValueDeclaration};

fn structural_bindings(
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    arguments: &[terminal_psi::StructuralArgument],
) -> Vec<abstract_operations::AbstractStructuralBinding> {
    parameters
        .iter()
        .zip(arguments)
        .map(
            |(parameter, argument)| abstract_operations::AbstractStructuralBinding {
                parameter: parameter.place,
                argument: argument.clone(),
            },
        )
        .collect()
}

fn value_bindings(parameters: &[ValueDeclaration], arguments: &[ValueId]) -> Vec<ValueBinding> {
    parameters
        .iter()
        .zip(arguments)
        .map(|(parameter, argument)| ValueBinding {
            parameter: parameter.id,
            argument: *argument,
            scalar_type: parameter.scalar_type,
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_terminator<'machine>(
    module: &terminal_psi::TerminalModule,
    block: &terminal_psi::Block,
    machine: &'machine TerminalMachine,
    result: Option<ValueDeclaration>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    inhabitation: &std::sync::OnceLock<Option<terminal_semantics::inhabitation::Inhabitation>>,
    folded_conditional: Option<bool>,
    return_sources: &mut Option<terminal_semantics::normal_completion::ReturnSources<'machine>>,
    operations: &mut Vec<AbstractOperation>,
) -> Result<(), LoweringError> {
    match &block.terminator {
        Terminator::EliminateEmpty { edge, source, path } => {
            operations.push(AbstractOperation::EliminateEmpty {
                psi_edge: *edge,
                source: *source,
                path: path.clone(),
            });
        }
        Terminator::InvokeNoNormal {
            edge,
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } => operations.push(AbstractOperation::InvokeNoNormal {
            psi_edge: *edge,
            callee: *callee,
            arguments: arguments.to_vec(),
            structural_arguments: structural_arguments.to_vec(),
            claim_transfers: claim_transfers.to_vec(),
            requirement_obligations: requirement_obligations.to_vec(),
            crash_continuations: crash_continuations.to_vec(),
        }),
        Terminator::Jump {
            edge,
            target,
            arguments,
            cleanup_actions,
            structural_arguments,
            erased_arguments: _,
            erased_proof_arguments: _,
        } => {
            let target_block =
                machine
                    .block(target)
                    .ok_or(LoweringError::VerifiedBlockMissing {
                        machine: machine.id,
                        block: *target,
                    })?;
            if target_block.parameters.len() != arguments.len()
                || target_block.structural_parameters.len() != structural_arguments.len()
            {
                return Err(LoweringError::VerifiedJumpArityMismatch { edge: *edge });
            }
            operations.push(AbstractOperation::Jump {
                psi_edge: *edge,
                target: *target,
                structural_bindings: structural_bindings(
                    &target_block.structural_parameters,
                    structural_arguments,
                ),
                bindings: value_bindings(&target_block.parameters, arguments),
                cleanup_actions: runtime_cleanup_actions(module, cleanup_actions),
            });
        }
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            let lower_successor = |successor: &terminal_psi::SuccessorEdge| {
                let target_block = machine.block(&successor.target).ok_or(
                    LoweringError::VerifiedBlockMissing {
                        machine: machine.id,
                        block: successor.target,
                    },
                )?;
                if target_block.parameters.len() != successor.arguments.len()
                    || target_block.structural_parameters.len()
                        != successor.structural_arguments.len()
                {
                    return Err(LoweringError::VerifiedJumpArityMismatch {
                        edge: successor.edge,
                    });
                }
                Ok(AbstractSuccessor {
                    psi_edge: successor.edge,
                    target: successor.target,
                    structural_bindings: structural_bindings(
                        &target_block.structural_parameters,
                        &successor.structural_arguments,
                    ),
                    bindings: value_bindings(&target_block.parameters, &successor.arguments),
                    cleanup_actions: runtime_cleanup_actions(module, &successor.cleanup_actions),
                })
            };
            if let Some(taken) = folded_conditional {
                let chosen = lower_successor(if taken { when_true } else { when_false })?;
                operations.push(AbstractOperation::Jump {
                    psi_edge: chosen.psi_edge,
                    target: chosen.target,
                    structural_bindings: chosen.structural_bindings,
                    bindings: chosen.bindings,
                    cleanup_actions: chosen.cleanup_actions,
                });
            } else {
                operations.push(AbstractOperation::Conditional {
                    condition: *condition,
                    when_true: lower_successor(when_true)?,
                    when_false: lower_successor(when_false)?,
                });
            }
        }
        Terminator::StructuralCase {
            source,
            path,
            cases,
        } => {
            let cases = cases
                .iter()
                .map(|successor| {
                    let target_block = machine.block(&successor.target).ok_or(
                        LoweringError::VerifiedBlockMissing {
                            machine: machine.id,
                            block: successor.target,
                        },
                    )?;
                    if target_block.parameters.len() != successor.payload_fields.len()
                        || target_block.structural_parameters.len()
                            != successor.structural_arguments.len()
                    {
                        return Err(LoweringError::VerifiedJumpArityMismatch {
                            edge: successor.edge,
                        });
                    }
                    Ok(abstract_operations::AbstractStructuralCaseSuccessor {
                        psi_edge: successor.edge,
                        target: successor.target,
                        case: successor.case,
                        structural_bindings: structural_bindings(
                            &target_block.structural_parameters,
                            &successor.structural_arguments,
                        ),
                        payloads: target_block
                            .parameters
                            .iter()
                            .zip(&successor.payload_fields)
                            .map(|(parameter, field)| {
                                abstract_operations::AbstractStructuralCasePayloadBinding {
                                    parameter: parameter.id,
                                    field: *field,
                                    scalar_type: parameter.scalar_type,
                                }
                            })
                            .collect(),
                        cleanup_actions: runtime_cleanup_actions(
                            module,
                            &successor.cleanup_actions,
                        ),
                    })
                })
                .collect::<Result<Vec<_>, LoweringError>>()?;
            operations.push(AbstractOperation::StructuralCase {
                psi_block: block.id,
                source: *source,
                path: path.clone(),
                cases,
            });
        }
        Terminator::Return {
            edge,
            value,
            cleanup_actions,
        } => {
            let result = result.ok_or(LoweringError::ScalarReturnFromUnitMachine(machine.id))?;
            operations.push(AbstractOperation::Return {
                psi_edge: *edge,
                result: result.id,
                value: *value,
                scalar_type: result.scalar_type,
                cleanup_actions: runtime_cleanup_actions(module, cleanup_actions),
            });
        }
        Terminator::ReturnUnit {
            edge,
            cleanup_actions,
        } => {
            if result.is_some() {
                return Err(LoweringError::UnitReturnFromScalarMachine(machine.id));
            }
            operations.push(AbstractOperation::ReturnUnit {
                psi_edge: *edge,
                cleanup_actions: runtime_cleanup_actions(module, cleanup_actions),
            });
        }
        Terminator::ReturnStructural {
            edge,
            source,
            returned_claims,
            cleanup_actions,
        } => {
            let unsupported = || LoweringError::UnsupportedStructuralReturn {
                machine: machine.id,
                edge: *edge,
            };
            // Fast path: when all scalar/place/operation identities in this
            // machine are strictly unique and `source` resolves directly to
            // the declared structural result type, skip building whole-machine
            // `ReturnSources` tables and module-wide `Inhabitation` state.
            if value_types.can_fast_validate_return_structural()
                && let Some(expected) = machine.result.structural()
                && fast_matching_structural_return(machine, *source, expected.structural_type)
            {
                operations.push(AbstractOperation::ReturnStructural {
                    psi_edge: *edge,
                    source: *source,
                    returned_claims: returned_claims.clone(),
                    trivial_affine_locals: Vec::new(),
                    cleanup_actions: runtime_cleanup_actions(module, cleanup_actions),
                });
                return Ok(());
            }
            let sources = match return_sources {
                Some(existing) => existing,
                None => {
                    let computed =
                        terminal_semantics::normal_completion::ReturnSources::new(machine)
                            .map_err(|_| unsupported())?;
                    return_sources.insert(computed)
                }
            };
            let query = inhabitation
                .get_or_init(|| {
                    let contracts =
                        terminal_semantics::inhabitation::TerminalContracts::new(structural_types);
                    terminal_semantics::inhabitation::Inhabitation::prepare(&contracts).ok()
                })
                .as_ref()
                .ok_or_else(unsupported)?;
            sources
                .validate_return(&machine.result, &block.terminator, query)
                .map_err(|_| unsupported())?;
            let matches_declared_result = machine.result.structural().is_some_and(|expected| {
                structural_place_type(machine, *source) == Some(expected.structural_type)
            });
            if matches_declared_result {
                operations.push(AbstractOperation::ReturnStructural {
                    psi_edge: *edge,
                    source: *source,
                    returned_claims: returned_claims.clone(),
                    trivial_affine_locals: Vec::new(),
                    cleanup_actions: runtime_cleanup_actions(module, cleanup_actions),
                });
            } else if sources
                .is_uninhabited_return(&block.terminator, query)
                .unwrap_or(false)
            {
                operations.push(AbstractOperation::EliminateEmpty {
                    psi_edge: *edge,
                    source: *source,
                    path: Vec::new(),
                });
            } else {
                return Err(unsupported());
            }
        }
        Terminator::ExternalCompletion {
            edge,
            boundary,
            kind,
            arguments,
            structural_arguments,
            requirement_obligations,
            frontier_lower_bound,
        } => operations.push(AbstractOperation::ExternalCompletion {
            psi_edge: *edge,
            boundary: *boundary,
            kind: *kind,
            arguments: arguments.to_vec(),
            structural_arguments: structural_arguments.to_vec(),
            requirement_obligations: requirement_obligations.to_vec(),
            frontier_lower_bound: frontier_lower_bound.to_vec(),
        }),
        Terminator::Crash {
            edge,
            cause,
            site_guard,
            frontier_lower_bound,
        } => {
            operations.push(AbstractOperation::Crash {
                psi_edge: *edge,
                cause: *cause,
                site_guard: site_guard.clone(),
                frontier_lower_bound: frontier_lower_bound.clone(),
            });
        }
        Terminator::PrivilegeExit {
            edge,
            machine_control,
            interrupt_control,
            kind,
            operands,
            restored_registers,
        } => {
            operations.push(AbstractOperation::PrivilegeExit {
                psi_edge: *edge,
                machine_control: *machine_control,
                interrupt_control: *interrupt_control,
                kind: *kind,
                operands: operands.clone(),
                restored_registers: restored_registers.clone(),
            });
        }
    }
    Ok(())
}

/// Mirrors `ReturnSources::new` + `structural_place_type` for a single
/// `source` place when `value_types.can_fast_validate_return_structural()`
/// already proved uniqueness of all executable scalars, structural sources,
/// places, and operations in `machine`.
fn fast_matching_structural_return(
    machine: &TerminalMachine,
    place_id: semantic_vocabulary::PlaceId,
    expected_type: semantic_vocabulary::StructuralTypeId,
) -> bool {
    let Some(place) = machine.structural_place(place_id) else {
        return false;
    };
    match place.kind {
        semantic_vocabulary::StructuralPlaceKind::Parameter { position } => {
            let Some(parameter) = machine
                .structural_parameters
                .get(position as usize)
                .filter(|parameter| parameter.position == position)
            else {
                return false;
            };
            parameter.place == place_id && parameter.structural_type == expected_type
        }
        semantic_vocabulary::StructuralPlaceKind::BlockParameter { block, position } => {
            let Some(parameter) = machine
                .block(&block)
                .and_then(|block| block.structural_parameters.get(position as usize))
            else {
                return false;
            };
            parameter.place == place_id && parameter.structural_type == expected_type
        }
        semantic_vocabulary::StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            structural_type == expected_type
                && machine
                    .operation(producer)
                    .and_then(|operation| operation.result.structural())
                    .is_some_and(|result| {
                        result.place == place_id && result.structural_type == expected_type
                    })
        }
        semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        }
        | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } => structural_type == expected_type,
        semantic_vocabulary::StructuralPlaceKind::Result
        | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. } => false,
    }
}

fn structural_place_type(
    machine: &TerminalMachine,
    place_id: semantic_vocabulary::PlaceId,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    let place = machine.structural_place(place_id)?;
    match place.kind {
        semantic_vocabulary::StructuralPlaceKind::Parameter { position } => machine
            .structural_parameters
            .iter()
            .find(|parameter| parameter.position == position)
            .map(|parameter| parameter.structural_type),
        semantic_vocabulary::StructuralPlaceKind::BlockParameter { block, position } => machine
            .block(&block)
            .and_then(|block| block.structural_parameters.get(position as usize))
            .map(|parameter| parameter.structural_type),
        semantic_vocabulary::StructuralPlaceKind::OperationResult {
            structural_type, ..
        }
        | semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        }
        | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } => Some(structural_type),
        semantic_vocabulary::StructuralPlaceKind::Result
        | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. } => None,
    }
}

fn runtime_cleanup_actions(
    _module: &terminal_psi::TerminalModule,
    actions: &[TerminalAffineCleanupAction],
) -> Vec<TerminalAffineCleanupAction> {
    // Requirements retain their exact checked source action until
    // native receiving authenticates them against the authorized module.
    actions.to_vec()
}

#[cfg(test)]
mod return_structural_tests {
    use super::*;
    use semantic_vocabulary::{
        BlockId, EdgeId, MachineId, PlaceId, Proposition, ScalarType, StructuralPlaceKind,
        StructuralTypeId,
    };
    use terminal_psi::{
        Block, StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
        StructuralPlaceDeclaration, StructuralRecordStorage, StructuralResultDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalMachineResult, TerminalModule,
    };

    fn record_type(raw: u64, empty: bool) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(raw).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: if empty {
                vec![Proposition::Falsehood]
            } else {
                Vec::new()
            },
        }
    }

    fn machine_with_return_structural(
        source_type: StructuralTypeId,
        access: StructuralAccess,
        result: TerminalMachineResult,
    ) -> TerminalMachine {
        let entry = BlockId::new(1).unwrap();
        let edge = EdgeId::new(4).unwrap();
        let place = PlaceId::new(1).unwrap();
        let id = MachineId::new(7246).unwrap();
        let mut machine = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry,
            blocks: vec![Block {
                id: entry,
                parameters: Default::default(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: Default::default(),
                assembly_exit: None,
                terminator: Terminator::ReturnStructural {
                    edge,
                    source: place,
                    returned_claims: Vec::new(),
                    cleanup_actions: Vec::new().into(),
                },
            }]
            .into(),
            contract: terminal_psi::MachineContract::empty(
                semantic_vocabulary::ContractId::new(1).unwrap(),
            ),
        };
        machine.result = result;
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: source_type,
                access,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        machine
    }

    fn structural_result(structural_type: StructuralTypeId) -> TerminalMachineResult {
        TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: PlaceId::new(2).unwrap(),
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        })
    }

    fn lower_single(
        machine: &TerminalMachine,
        types: &[StructuralTypeDeclaration],
    ) -> Result<Vec<AbstractOperation>, LoweringError> {
        let module = TerminalModule::declarations();
        let mut value_types = crate::abstract_lowering::operations::ValueTypeTable::default();
        value_types.reset(machine);
        let inhabitation = std::sync::OnceLock::new();
        let mut return_sources = None;
        let mut operations = Vec::new();
        lower_terminator(
            &module,
            &machine.blocks[0],
            machine,
            machine.result.scalar(),
            types,
            &value_types,
            &inhabitation,
            None,
            &mut return_sources,
            &mut operations,
        )?;
        Ok(operations)
    }

    #[test]
    fn uninhabited_owned_structural_return_lowers_to_eliminate_empty_across_result_kinds() {
        let types = [record_type(1, true), record_type(2, false)];
        let scalar_result = TerminalMachineResult::Scalar(ValueDeclaration {
            id: ValueId::new(2).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: Default::default(),
            secrecy: Default::default(),
        });
        for result in [
            TerminalMachineResult::Unit,
            scalar_result,
            structural_result(types[1].id),
        ] {
            let machine =
                machine_with_return_structural(types[0].id, StructuralAccess::Owned, result);
            let operations = lower_single(&machine, &types).expect("uninhabited return lowers");
            assert!(matches!(
                operations.as_slice(),
                [AbstractOperation::EliminateEmpty {
                    psi_edge,
                    source,
                    path,
                }] if *psi_edge == EdgeId::new(4).unwrap()
                    && *source == PlaceId::new(1).unwrap()
                    && path.is_empty()
            ));
        }
    }

    #[test]
    fn matching_structural_return_stays_return_structural_even_when_empty() {
        let types = [record_type(1, true), record_type(2, false)];
        for structural_type in [types[0].id, types[1].id] {
            let machine = machine_with_return_structural(
                structural_type,
                StructuralAccess::Owned,
                structural_result(structural_type),
            );
            let operations = lower_single(&machine, &types).expect("matching return lowers");
            assert!(matches!(
                operations.as_slice(),
                [AbstractOperation::ReturnStructural { .. }]
            ));
        }
    }

    #[test]
    fn inhabited_or_borrowed_mismatched_structural_returns_fail_closed() {
        let types = [record_type(1, true), record_type(2, false)];
        let scalar_result = TerminalMachineResult::Scalar(ValueDeclaration {
            id: ValueId::new(2).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: Default::default(),
            secrecy: Default::default(),
        });
        let expected_error = LoweringError::UnsupportedStructuralReturn {
            machine: MachineId::new(7246).unwrap(),
            edge: EdgeId::new(4).unwrap(),
        };
        for (source_type, access, result) in [
            (
                types[1].id,
                StructuralAccess::Owned,
                TerminalMachineResult::Unit,
            ),
            (types[1].id, StructuralAccess::Owned, scalar_result.clone()),
            (
                types[1].id,
                StructuralAccess::Owned,
                structural_result(types[0].id),
            ),
            (types[0].id, StructuralAccess::SharedBorrow, scalar_result),
        ] {
            let machine = machine_with_return_structural(source_type, access, result);
            assert_eq!(lower_single(&machine, &types), Err(expected_error.clone()));
        }
    }
}
