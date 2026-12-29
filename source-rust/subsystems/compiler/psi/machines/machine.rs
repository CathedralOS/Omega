// Support module defining `TerminalMachine` and its indexed block, operation, and place lookups.

pub use super::block::Block;
use crate::{
    ContentIdentityReshuffle, ContentPartitionComposition, EntryClaim, MachineContract, Operation,
    StructuralParameterDeclaration, StructuralPlaceDeclaration, TerminalRankedScc,
    ValueDeclaration,
};
use semantic_vocabulary::{
    BlockId, MachineId, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalMachine {
    /// Formation facts for calls whose source markers must survive lowering.
    /// Sorted by site; these do not select a callee or create a pause.
    pub call_formations: crate::SlabRange<crate::CallFormation>,
    pub assembly_target_requirement: crate::RegisterTargetApplicability,
    pub assembly_verbatim: bool,
    pub id: MachineId,
    pub attachment: Option<StructuralTypeId>, // Owner type when this machine is attached to a structural type.
    pub ranked_scc: Option<TerminalRankedScc>, // Loop-termination ranking witnesses for cyclic blocks in this machine.
    pub structural_places: crate::SlabRange<StructuralPlaceDeclaration>, // Sorted by `PlaceId` in checked machines; lookup falls back to linear scan otherwise.
    pub block_entry_claims: crate::SlabRange<EntryClaim>,
    pub loan_completions: crate::SlabRange<crate::LoanCompletion>,
    pub content_identity_reshuffles: crate::SlabRange<ContentIdentityReshuffle>,
    pub content_partition_compositions: crate::SlabRange<ContentPartitionComposition>,
    pub entry: BlockId,
    pub blocks: crate::SlabRange<Block>, // Checked machines store block `n` at index `n - 1` with ascending `OperationId`s.
    pub contract: MachineContract, // Exposed via `Deref`/`DerefMut` so header readers share one contract layout.
}

// Existing machine-header readers borrow the same declaration contract.
// This view stores nothing and cannot give a bodyless contract executable code.
impl std::ops::Deref for TerminalMachine {
    type Target = MachineContract;

    fn deref(&self) -> &Self::Target {
        &self.contract
    }
}

impl std::ops::DerefMut for TerminalMachine {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.contract
    }
}

impl TerminalMachine {
    pub fn entry_proposition_context(
        &self,
    ) -> Result<semantic_vocabulary::PropositionContext, semantic_vocabulary::PropositionError>
    {
        semantic_vocabulary::PropositionContext::from_value_types_and_places(
            self.parameters
                .iter()
                .chain(&self.contract.erased_scalar_formals)
                .map(|value| (value.id, value.scalar_type)),
            self.structural_places
                .iter()
                .filter(|place| {
                    matches!(
                        place.kind,
                        semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
                    )
                })
                .map(|place| (place.id, place.kind)),
        )
    }
    pub fn structural_place_type(&self, place: PlaceId) -> Option<StructuralTypeId> {
        self.structural_parameter(place)
            .map(|parameter| parameter.structural_type)
            .or_else(|| {
                let row = self.structural_place(place)?;
                if matches!(row.kind, semantic_vocabulary::StructuralPlaceKind::Result) {
                    self.result
                        .structural()
                        .filter(|result| result.place == place)
                        .map(|result| result.structural_type)
                } else {
                    row.kind.produced_structural_type()
                }
            })
    }

    /// Checked machines store block n at slot n - 1. Unchecked machines may
    /// still have sparse or out-of-order block identities.
    pub fn block_slot(&self, id: BlockId) -> Option<usize> {
        usize::try_from(id.get() - 1)
            .ok()
            .filter(|&slot| self.blocks.get(slot).is_some_and(|block| block.id == id))
            .or_else(|| self.blocks.iter().position(|block| block.id == id))
    }

    pub fn block(&self, id: &BlockId) -> Option<&Block> {
        self.block_slot(*id).map(|slot| &self.blocks[slot])
    }

    pub fn operations(&self) -> impl Iterator<Item = &Operation> + '_ {
        self.blocks.iter().flat_map(|block| &block.operations)
    }

    /// The runtime scalar declarations in this machine, including block arguments
    /// and operation results. Erased formals have no runtime value.
    pub fn scalar_values(&self) -> impl Iterator<Item = &ValueDeclaration> {
        self.parameters.iter().chain(self.block_parameters()).chain(
            self.operations()
                .filter_map(|operation| operation.result.scalar_ref()),
        )
    }

    pub fn block_parameters(&self) -> impl Iterator<Item = &ValueDeclaration> + '_ {
        self.blocks.iter().flat_map(|block| &block.parameters)
    }

    pub fn block_structural_parameters(
        &self,
    ) -> impl Iterator<Item = &StructuralParameterDeclaration> + '_ {
        self.blocks
            .iter()
            .flat_map(|block| &block.structural_parameters)
    }

    pub fn operation(&self, id: OperationId) -> Option<&Operation> {
        // Checked machines emit operations in ascending OperationId order
        // across blocks. Narrow to the first non-empty block whose last
        // operation is at least `id`, binary-search inside that block, and
        // fall back to a full scan while a machine is still being built.
        let mut low_block = 0usize;
        let mut high_block = self.blocks.len();
        while low_block < high_block {
            let middle_block = low_block + (high_block - low_block) / 2;
            let mut candidate_block = middle_block;
            while candidate_block < high_block && self.blocks[candidate_block].operations.is_empty()
            {
                candidate_block += 1;
            }
            if candidate_block == high_block {
                high_block = middle_block;
            } else if self.blocks[candidate_block]
                .operations
                .last()
                .is_some_and(|operation| operation.id < id)
            {
                low_block = candidate_block + 1;
            } else {
                high_block = candidate_block;
            }
        }
        if let Some(block) = self.blocks[low_block..]
            .iter()
            .find(|block| !block.operations.is_empty())
        {
            let operations = &block.operations;
            let first = &operations[0];
            if first.id == id {
                return Some(first);
            }
            let last_index = operations.len() - 1;
            let last = &operations[last_index];
            if last.id == id {
                return Some(last);
            }
            if last_index > 1 && id > first.id && id < last.id {
                if let Some(offset) = id
                    .get()
                    .checked_sub(first.id.get())
                    .and_then(|slot| usize::try_from(slot).ok())
                    && let Some(operation) = operations.get(offset)
                    && operation.id == id
                {
                    return Some(operation);
                }
                let operation_position =
                    1 + operations[1..last_index].partition_point(|operation| operation.id < id);
                if let Some(operation) = operations.get(operation_position)
                    && operation.id == id
                {
                    return Some(operation);
                }
            }
        }
        self.operations().find(|operation| operation.id == id)
    }

    pub fn structural_place(&self, place: PlaceId) -> Option<&StructuralPlaceDeclaration> {
        crate::find_by_identity(&self.structural_places, place, |entry| entry.id)
    }

    /// Only a store receiving the immediately preceding, incomplete constructor
    /// initializes its destination without observing the source as a whole value.
    pub fn direct_partial_initializer(
        &self,
        block: BlockId,
        store_position: usize,
        source: &crate::StructuralArgument,
    ) -> Option<(
        Option<semantic_vocabulary::StructuralCaseId>,
        &[crate::RecordFieldInitializer],
    )> {
        if source.access != crate::StructuralAccess::Owned || !source.path.is_empty() {
            return None;
        }
        let producer = self
            .block(&block)?
            .operations
            .get(store_position.checked_sub(1)?)?;
        if producer.result.as_structural()?.place != source.place {
            return None;
        }
        let (case, fields) = producer.kind.constructor_fields()?;
        fields
            .iter()
            .any(|field| field.value == crate::RecordFieldValue::Uninitialized)
            .then_some((case, fields))
    }

    pub fn producing_operation(&self, place: PlaceId) -> Option<(&Operation, StructuralTypeId)> {
        let declaration = self.structural_place(place)?;
        let (producer, structural_type) = declaration.kind.as_operation_result()?;
        let operation = self.operation(producer)?;
        Some((operation, structural_type))
    }

    pub fn structural_parameter(&self, place: PlaceId) -> Option<&StructuralParameterDeclaration> {
        if let Some(parameter) = self
            .structural_parameters
            .iter()
            .find(|parameter| parameter.place == place)
        {
            return Some(parameter);
        }
        if let Some(declaration) = self.structural_place(place) {
            match declaration.kind {
                StructuralPlaceKind::Parameter { .. } => {}
                StructuralPlaceKind::BlockParameter { block, position } => {
                    if let Some(parameter) = self
                        .block(&block)
                        .and_then(|block| block.structural_parameters.get(position as usize))
                        .filter(|parameter| parameter.place == place)
                    {
                        return Some(parameter);
                    }
                }
                StructuralPlaceKind::Result
                | StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => return None,
            }
        }
        self.block_structural_parameters()
            .find(|parameter| parameter.place == place)
    }
    pub fn parameter(&self, place: PlaceId) -> Option<&StructuralParameterDeclaration> {
        self.structural_parameter(place)
    }
    pub fn signature_structural_parameter(
        &self,
        place: PlaceId,
    ) -> Option<&StructuralParameterDeclaration> {
        self.structural_parameters
            .iter()
            .find(|parameter| parameter.place == place)
    }

    /// Returns the modeled x86-64 hardware arrival frame if this machine is an
    /// exact-control hardware-entry `asm machine`.
    pub fn hardware_entry(&self) -> Option<crate::AssemblyHardwareEntry> {
        self.blocks
            .iter()
            .find_map(|block| match block.assembly_exit {
                Some(crate::AssemblyExitConstraint::HardwareEntryExit(entry)) => Some(entry),
                _ => None,
            })
    }
}

pub fn structural_parameter_position(
    parameters: &[StructuralParameterDeclaration],
    place: PlaceId,
) -> Option<usize> {
    parameters
        .iter()
        .position(|parameter| parameter.place == place)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{OperationKind, OperationResult, Terminator};
    use semantic_vocabulary::{ContractId, EdgeId, StructuralPlaceKind};

    fn test_operation(raw_id: u64) -> Operation {
        Operation::unsuspended(
            OperationId::new(raw_id).unwrap(),
            OperationResult::Unit,
            OperationKind::BooleanConstant { value: true },
        )
    }

    fn test_block(raw_block_id: u64, operation_ids: &[u64]) -> Block {
        let mut block = Block::plain(
            BlockId::new(raw_block_id).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(raw_block_id).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        block.operations = operation_ids.iter().copied().map(test_operation).collect();
        block
    }

    fn test_machine(
        blocks: Vec<Block>,
        structural_places: Vec<StructuralPlaceDeclaration>,
    ) -> TerminalMachine {
        TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: crate::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: structural_places.into(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: blocks.into(),
            contract: MachineContract {
                id: ContractId::new(1).unwrap(),
                declaration: None,
                selected_application: Default::default(),
                parameters: Vec::new(),
                parameter_order: Vec::new(),
                structural_parameters: Vec::new(),
                result: crate::TerminalMachineResult::Unit,
                result_lifetimes: None,
                entry_claims: Vec::new(),
                declared_service_reach: None,
                declared_synchronous_entries: None,
                declared_crash_routes: None,
                declared_suspension: None,
                declared_blocking: None,
                declared_must_suspend: false,
                declared_must_block: false,
                declared_must_crash: false,
                published_may_suspend: false,
                published_may_block: false,
                closed_reach_application: Default::default(),
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
                published_writes: None,
                termination: semantic_vocabulary::Termination::NoGuarantee,
                content_entry_claims: Vec::new(),
                crash_routes: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                termination_premises: Vec::new(),
                requires: Vec::new(),
                source_checked_requires: Vec::new(),
                ensures: Vec::new(),
                outcome_specific_ensures: Vec::new(),
            },
        }
    }

    #[test]
    fn operation_lookup_handles_ascending_blocks_with_empty_gaps() {
        let produced_place = PlaceId::new(5).unwrap();
        let produced_type = StructuralTypeId::new(9).unwrap();
        let produced_operation = OperationId::new(7).unwrap();
        let machine = test_machine(
            vec![
                test_block(1, &[]),
                test_block(2, &[1, 3]),
                test_block(3, &[]),
                test_block(4, &[]),
                test_block(5, &[7, 10, 14]),
                test_block(6, &[]),
                test_block(7, &[20]),
            ],
            vec![StructuralPlaceDeclaration {
                id: produced_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: produced_operation,
                    structural_type: produced_type,
                },
            }],
        );

        for raw_id in [1, 3, 7, 10, 14, 20] {
            let operation_id = OperationId::new(raw_id).unwrap();
            assert_eq!(
                machine
                    .operation(operation_id)
                    .map(|operation| operation.id),
                Some(operation_id)
            );
        }
        for missing_id in [2, 4, 8, 15, 25] {
            assert_eq!(
                machine.operation(OperationId::new(missing_id).unwrap()),
                None
            );
        }

        let (producer, structural_type) = machine.producing_operation(produced_place).unwrap();
        assert_eq!(producer.id, produced_operation);
        assert_eq!(structural_type, produced_type);
    }

    #[test]
    fn operation_lookup_falls_back_for_unsorted_unchecked_blocks() {
        let produced_place = PlaceId::new(2).unwrap();
        let produced_type = StructuralTypeId::new(4).unwrap();
        let produced_operation = OperationId::new(5).unwrap();
        let machine = test_machine(
            vec![
                test_block(1, &[30, 12]),
                test_block(2, &[]),
                test_block(3, &[5, 19]),
            ],
            vec![StructuralPlaceDeclaration {
                id: produced_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: produced_operation,
                    structural_type: produced_type,
                },
            }],
        );

        for raw_id in [30, 12, 5, 19] {
            let operation_id = OperationId::new(raw_id).unwrap();
            assert_eq!(
                machine
                    .operation(operation_id)
                    .map(|operation| operation.id),
                Some(operation_id)
            );
        }
        assert_eq!(machine.operation(OperationId::new(11).unwrap()), None);

        let (producer, structural_type) = machine.producing_operation(produced_place).unwrap();
        assert_eq!(producer.id, produced_operation);
        assert_eq!(structural_type, produced_type);
    }
}
