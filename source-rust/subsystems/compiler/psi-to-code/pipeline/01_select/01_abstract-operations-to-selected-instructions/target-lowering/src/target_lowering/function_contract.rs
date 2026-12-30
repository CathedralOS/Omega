//! Retain function storage and instruction contracts alongside target operations.
//!
//! Selection needs this contract, not the earlier body's operations. The input
//! has already been admitted; independent correspondence checks remain in stage 03.

use crate::target_lowering::LoweringError;
use std::sync::Arc;
use target_operations::{TargetOperationMetadata, TargetStructuralContract};

/// Per-function evidence shared by the block terminators and ordinary
/// instructions. Each function owns one empty event slice.
pub(super) struct InstructionContracts {
    machine: semantic_vocabulary::MachineId,
    empty_work: Arc<[optimization_unit::WorkSettlement]>,
    empty_ownership: Arc<[optimization_unit::OwnershipEvent]>,
}

impl InstructionContracts {
    pub(super) fn new(machine: semantic_vocabulary::MachineId) -> Self {
        Self {
            machine,
            empty_work: Arc::from([]),
            empty_ownership: Arc::from([]),
        }
    }

    pub(super) fn empty_work(&self) -> Arc<[optimization_unit::WorkSettlement]> {
        Arc::clone(&self.empty_work)
    }

    pub(super) fn metadata(
        &self,
        node: &optimization_unit::OptimizationNodeMetadata,
    ) -> TargetOperationMetadata {
        TargetOperationMetadata {
            work: match node.work.as_slice() {
                [] => Arc::clone(&self.empty_work),
                work => Arc::from(work),
            },
            effect: node.effect,
            ownership: match node.ownership.as_slice() {
                [] => Arc::clone(&self.empty_ownership),
                events => Arc::from(events),
            },
        }
    }

    /// Attach the admitted instruction obligations while both stage inputs are available.
    /// Synthesized cleanup calls carry their own cleanup owner.
    pub(super) fn instructions(
        &self,
        block: &optimization_unit::OptimizationBlock,
        mut instructions: Vec<target_operations::TargetInstruction>,
    ) -> Result<Vec<target_operations::TargetInstruction>, LoweringError> {
        use target_operations::{TargetInstructionSource, TargetUnitOperation};
        let invalid = |reason| LoweringError::InstructionMetadata {
            machine: self.machine,
            block: block.id,
            reason,
        };
        let mut body = block.nodes();
        body.next_back()
            .ok_or_else(|| invalid("instruction block has no terminator"))?;
        // Lowering appends synthesized cleanup calls after the block's authored
        // operations, so the first `CleanupCall` marks the end of the 1:1 prefix
        // that maps back to `block.nodes()`.
        let ordinary_count = instructions
            .iter()
            .position(|row| matches!(row.kind, TargetUnitOperation::CleanupCall { .. }))
            .unwrap_or(instructions.len());
        if ordinary_count != body.len() {
            return Err(invalid("target instruction roster differs from its input"));
        }
        for (operation_position, row) in instructions.iter_mut().enumerate() {
            row.source = if operation_position < ordinary_count {
                let node = body
                    .next()
                    .ok_or_else(|| invalid("missing source instruction"))?;
                let result = match node.definitions.as_slice() {
                    [] => None,
                    [result] => Some(*result),
                    _ => {
                        return Err(invalid(
                            "target instruction has more than one scalar definition",
                        ));
                    }
                };
                Some(TargetInstructionSource {
                    operation: node.operation.psi_operation().ok_or_else(|| {
                        invalid("nonterminal instruction has no operation identity")
                    })?,
                    result,
                    metadata: self.metadata(node.metadata),
                })
            } else {
                if !matches!(row.kind, TargetUnitOperation::CleanupCall { .. }) {
                    return Err(invalid("ordinary instruction follows a cleanup call"));
                }
                None
            };
        }
        Ok(instructions)
    }
}

pub(super) fn retain_storage(
    source: &abstract_operations::AbstractFunction,
    optimized: &optimization_unit::PsiOptimizationFunction,
    target: &mut target_operations::TargetFunction,
    mixed_abi: bool,
) {
    let has_storage = mixed_abi
        || !target.graph.parameters.is_empty()
        || !optimized.declared_places.is_empty()
        || !source.block_entry_claims.is_empty();
    if has_storage {
        target.structural_contract = Some(TargetStructuralContract {
            parameters: std::sync::Arc::clone(&source.structural_parameters),
            places: std::sync::Arc::clone(&optimized.structural_places),
            entry_claims: std::sync::Arc::clone(&source.entry_claims),
            block_entry_claims: std::sync::Arc::clone(&source.block_entry_claims),
            published_service_ceiling: std::sync::Arc::clone(&source.published_service_ceiling),
            result: source.result.structural().cloned(),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::InstructionContracts;
    use abstract_operations::AbstractOperation;
    use arena::NumericId;
    use optimization_unit::{
        EffectLink, OptimizationBlock, OptimizationNodeMetadata, OwnershipEvent, PsiProvenance,
        WorkSettlement,
    };
    use semantic_vocabulary::{MachineId, OperationId, PlaceId, ScalarType};
    use target_operations::TargetUnitOperation;
    use terminal_psi::{StructuralAccess, StructuralArgument};

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    fn metadata(operation: &AbstractOperation) -> OptimizationNodeMetadata {
        let work = operation
            .psi_operation()
            .map(|operation| WorkSettlement {
                site: PsiProvenance::Operation(operation),
                units: 1,
            })
            .into_iter()
            .collect();
        OptimizationNodeMetadata {
            provenance: optimization_unit::InlineList::Empty,
            work,
            effect: EffectLink {
                input: 3,
                output: 3,
            },
            definitions: optimization_unit::InlineList::Empty,
            uses: optimization_unit::InlineList::Empty,
            successors: Box::new([]),
            ownership: optimization_unit::InlineList::Empty,
        }
    }

    #[test]
    fn decomposition_keeps_its_instruction_slot_and_annotations() {
        let subject = StructuralArgument {
            place: id::<PlaceId>(7),
            path: vec![].into(),
            access: StructuralAccess::Owned,
        };
        let operation = id::<OperationId>(2);
        let following = id::<OperationId>(3);
        let value = id(11);
        let block_id = id(1);
        let operations = vec![
            AbstractOperation::DecomposeStructuralValue {
                psi_operation: operation,
                subject: subject.clone(),
            },
            AbstractOperation::BooleanConstant {
                result_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                psi_operation: following,
                result: value,
                value: true,
            },
            AbstractOperation::ReturnUnit {
                psi_edge: id(4),
                cleanup_actions: vec![],
            },
        ];
        let mut annotations: Box<[_]> = operations.iter().map(metadata).collect();
        annotations[1]
            .definitions
            .push(optimization_unit::ValueDefinition {
                value,
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                site: optimization_unit::ValueDefinitionSite::Node {
                    block: block_id,
                    node: 1,
                },
            });
        annotations[0]
            .ownership
            .push(OwnershipEvent::ClaimTransfer(vec![id(8)]));
        let block = OptimizationBlock::new(block_id, vec![], vec![], operations, annotations);
        let rows = vec![
            TargetUnitOperation::DecomposeStructuralValue {
                psi_operation: operation,
                subject,
            },
            TargetUnitOperation::BooleanConstant {
                result_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                psi_operation: following,
                result: value,
                value: true,
            },
        ];
        let contracts = InstructionContracts::new(id::<MachineId>(1));
        let publish = |operations: Vec<TargetUnitOperation>| {
            let pending = operations
                .into_iter()
                .map(|kind| target_operations::TargetInstruction { kind, source: None })
                .collect();
            contracts.instructions(&block, pending)
        };
        let retained = publish(rows.clone()).unwrap();
        assert_eq!(retained.len(), 2);
        let partition = retained[0].source.as_ref().unwrap();
        assert_eq!(partition.operation, operation);
        assert!(partition.result.is_none());
        assert_eq!(
            partition.metadata.work.as_ref(),
            block.metadata[0].work.as_slice()
        );
        assert_eq!(partition.metadata.effect, block.metadata[0].effect);
        assert_eq!(
            partition.metadata.ownership.as_ref(),
            block.metadata[0].ownership.as_slice()
        );
        let scalar = retained[1].source.as_ref().unwrap();
        assert_eq!(scalar.operation, following);
        assert_eq!(
            scalar.metadata.ownership.as_ref(),
            block.metadata[1].ownership.as_slice()
        );
        assert_eq!(scalar.result, Some(block.metadata[1].definitions[0]));
        assert_eq!(retained[0].kind, rows[0]);
        assert_eq!(retained[1].kind, rows[1]);

        let mut missing = rows.clone();
        missing.remove(0);
        let mut duplicate = rows.clone();
        duplicate.insert(0, rows[0].clone());
        for malformed in [missing, duplicate] {
            assert!(matches!(
                publish(malformed),
                Err(crate::target_lowering::LoweringError::InstructionMetadata {
                    reason: "target instruction roster differs from its input",
                    ..
                })
            ));
        }
    }
}
