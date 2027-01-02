// Selected functions, per-function contract chunks, basic blocks, terminators, and typed successor edge transports.

use crate::SelectedInstructionId;
use crate::SelectedMemoryAccessRole::{ReadIndexedPrimitive, ReadPlace};
use crate::{SelectedBlockId, SelectedInstruction, VirtualRegister, VirtualRegisterId};
use operation_evidence::provenance::WorkSettlement;
use operation_operands::values::ValueBinding;
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};
use target_vocabulary::TerminalPsiProvenance;

#[derive(Debug, Clone)]
pub struct SelectedFunction {
    pub contracts: std::sync::Arc<SelectedFunctionContracts>, // Shared across clones; detached on `DerefMut`.
    pub entry_block: SelectedBlockId,
    pub blocks: crate::SelectedBlocks,
}

impl PartialEq for SelectedFunction {
    fn eq(&self, other: &Self) -> bool {
        self.entry_block == other.entry_block
            && (std::sync::Arc::ptr_eq(&self.contracts, &other.contracts)
                || self.contracts == other.contracts)
            && self.blocks == other.blocks
    }
}

impl Eq for SelectedFunction {}

/// Cloned selected functions share these facts while their control graphs change.
/// Contract edits detach the chunk, so one function cannot change another's facts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedFunctionContracts {
    pub payloads: crate::SelectedPayloads,
    pub machine: MachineId,
    pub attachment: Option<semantic_vocabulary::StructuralTypeId>,
    pub provenance: TerminalPsiProvenance,
    pub structural: Option<target_vocabulary::LegalizedStructuralContract>,
    /// Original block declarations remain shared when selection expands control.
    pub structural_block_parameters: Vec<SelectedStructuralBlockParameters>,
    pub local_storage_slots: Vec<crate::SelectedLocalStorageSlot>,
    pub outgoing_arguments: Vec<crate::SelectedOutgoingArgumentSlot>,
    pub calls: Vec<crate::SelectedCallContract>,
    pub normalized_foreign_calls: Vec<crate::SelectedNormalizedForeignCall>,
    pub memory_accesses: Vec<crate::SelectedMemoryAccess>,
    pub boundary_settlements: Vec<crate::SelectedBoundarySettlement>,
    pub virtual_registers: Vec<VirtualRegister>,
}

pub type SelectedStructuralBlockParameters = (
    BlockId,
    std::sync::Arc<[terminal_psi::StructuralParameterDeclaration]>,
);

impl std::ops::Deref for SelectedFunction {
    type Target = SelectedFunctionContracts;

    fn deref(&self) -> &Self::Target {
        &self.contracts
    }
}

impl std::ops::DerefMut for SelectedFunction {
    fn deref_mut(&mut self) -> &mut Self::Target {
        std::sync::Arc::make_mut(&mut self.contracts)
    }
}

impl SelectedFunction {
    /// Returns `true` when this function emits any explicit AArch64 `PSTATE.DIT`
    /// or `sb` synchronization register-access instruction.
    pub fn has_explicit_aarch64_timing_ops(&self) -> bool {
        self.blocks.iter().any(|block| {
            block.instructions.iter().any(|instruction| {
                matches!(
                    instruction.kind,
                    crate::SelectedInstructionKind::RegisterAccess {
                        operation: crate::RegisterOperation::Aarch64ReadDit
                            | crate::RegisterOperation::Aarch64EnableDit
                            | crate::RegisterOperation::Aarch64RestoreDit
                            | crate::RegisterOperation::Aarch64SpeculationBarrier,
                    }
                )
            })
        })
    }

    pub fn instruction_in_block(
        &self,
        block: SelectedBlockId,
        instruction: SelectedInstructionId,
    ) -> Option<&SelectedInstruction> {
        self.blocks
            .instruction_in_block(self.block_index(block)?, instruction)
    }

    /// A copy of this function that names `virtual_registers` instead of its
    /// own. Blocks stay shared, and the replaced register rows are not copied.
    pub fn with_virtual_registers(&self, virtual_registers: Vec<VirtualRegister>) -> Self {
        let SelectedFunctionContracts {
            payloads,
            machine,
            attachment,
            provenance,
            structural,
            structural_block_parameters,
            local_storage_slots,
            outgoing_arguments,
            calls,
            normalized_foreign_calls,
            memory_accesses,
            boundary_settlements,
            virtual_registers: _, // Replaced by the caller's rows.
        } = &*self.contracts;
        let contracts = SelectedFunctionContracts {
            payloads: payloads.clone(),
            machine: *machine,
            attachment: *attachment,
            provenance: provenance.clone(),
            structural: structural.clone(),
            structural_block_parameters: structural_block_parameters.clone(),
            local_storage_slots: local_storage_slots.clone(),
            outgoing_arguments: outgoing_arguments.clone(),
            calls: calls.clone(),
            normalized_foreign_calls: normalized_foreign_calls.clone(),
            memory_accesses: memory_accesses.clone(),
            boundary_settlements: boundary_settlements.clone(),
            virtual_registers,
        };
        Self {
            contracts: std::sync::Arc::new(contracts),
            ..self.clone()
        }
    }

    pub fn block(&self, block: SelectedBlockId) -> Option<&SelectedBlock> {
        self.block_index(block).map(|index| &self.blocks[index])
    }

    pub fn block_index(&self, id: SelectedBlockId) -> Option<usize> {
        let index = id.0 as usize;
        self.blocks
            .get(index)
            .is_some_and(|block| block.id == id)
            .then_some(index)
    }

    /// Returns whether block and virtual-register IDs match their slice indices
    /// (`0..len`), enabling O(1) direct indexing via `block_index` and
    /// `virtual_register` without hash/tree maps.
    ///
    /// Note: `SelectedInstructionId`s may contain gaps after spill/elision
    /// rewrites, and `virtual_registers` may retain unreferenced tombstones to
    /// preserve dense `VirtualRegisterId` positions. Passes tracking instruction
    /// or register IDs should use `crate::scratch::{StampSet, StampMap}` instead
    /// of per-function `HashSet`/`HashMap` allocations.
    pub fn ids_are_positions(&self) -> bool {
        self.blocks
            .iter()
            .enumerate()
            .all(|(index, block)| block.id.0 as usize == index)
            && self
                .virtual_registers
                .iter()
                .enumerate()
                .all(|(index, register)| register.id.0 as usize == index)
            && self
                .structural_block_parameters
                .iter()
                .all(|(_, rows)| !rows.is_empty())
            && self
                .structural_block_parameters
                .windows(2)
                .all(|pair| pair[0].0 < pair[1].0)
    }

    pub fn instructions(&self) -> impl Iterator<Item = &crate::SelectedInstruction> + '_ {
        self.blocks.iter().flat_map(|block| &block.instructions)
    }

    /// Complete executable roster, including non-returning calls held by a
    /// terminator. Resource and body discovery must include those calls even
    /// though they have no normal successor instruction.
    pub fn instructions_and_terminators(
        &self,
    ) -> impl Iterator<Item = &crate::SelectedInstruction> + '_ {
        self.blocks.iter().flat_map(|block| {
            block
                .instructions
                .iter()
                .chain(std::iter::once(crate::terminator_instruction(
                    &block.terminator,
                )))
        })
    }

    pub fn block_mut(&mut self, block: SelectedBlockId) -> Option<&mut SelectedBlock> {
        let index = self.block_index(block)?;
        self.blocks.get_mut(index)
    }

    pub fn is_entry_register(&self, register: &VirtualRegister) -> bool {
        use crate::VirtualRegisterOrigin;
        match register.origin {
            VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => true,
            VirtualRegisterOrigin::AbiTransport {
                place,
                byte_offset: 0,
                ..
            } => {
                register.entry_fixed_view.is_some()
                    && register.definition_site.is_none()
                    && self
                        .structural
                        .as_ref()
                        .and_then(|signature| signature.result.as_ref())
                        .is_some_and(|result| result.place == place)
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::BlockParameter { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => false,
        }
    }
}

impl SelectedFunctionContracts {
    pub fn structural_block_parameter(
        &self,
        block: BlockId,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<&terminal_psi::StructuralParameterDeclaration> {
        let index = self
            .structural_block_parameters
            .binary_search_by_key(&block, |(id, _)| *id)
            .ok()?;
        if index > 0 && self.structural_block_parameters[index - 1].0 == block
            || self
                .structural_block_parameters
                .get(index + 1)
                .is_some_and(|(id, _)| *id == block)
        {
            return None;
        }
        let mut parameters = self.structural_block_parameters[index]
            .1
            .iter()
            .filter(|row| row.place == place);
        let parameter = parameters.next()?;
        parameters.next().is_none().then_some(parameter)
    }

    pub fn virtual_register(&self, register: VirtualRegisterId) -> Option<&VirtualRegister> {
        self.virtual_registers
            .get(register.0 as usize)
            .filter(|row| row.id == register)
    }

    pub fn vreg_index(&self, register: VirtualRegisterId) -> Option<usize> {
        let index = register.0 as usize;
        self.virtual_registers
            .get(index)
            .is_some_and(|row| row.id == register)
            .then_some(index)
    }

    pub fn call(&self, instruction: SelectedInstructionId) -> Option<&crate::SelectedCallContract> {
        self.calls
            .iter()
            .find(|call| call.instruction == instruction)
    }

    pub fn memory_access(
        &self,
        instruction: SelectedInstructionId,
    ) -> Option<&crate::SelectedMemoryAccess> {
        self.memory_accesses
            .iter()
            .find(|access| access.instruction == instruction)
    }

    pub fn block_entry_claims(&self) -> &[terminal_psi::EntryClaim] {
        self.structural
            .as_ref()
            .map_or(&[], |structural| structural.block_entry_claims.as_ref())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedBlock {
    pub id: SelectedBlockId,
    pub origin: SelectedBlockOrigin,
    pub instructions: Vec<SelectedInstruction>,
    pub terminator: SelectedTerminator,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedBlockOrigin {
    Source(BlockId),
    Operation {
        source: BlockId,
        operation: OperationId,
    },
    CaseDispatch {
        source: BlockId,
        case_ordinal: u32,
    },
    EdgeTransfer {
        edge: EdgeId,
        target: BlockId,
    },
}

impl SelectedBlock {
    pub const fn source_block(&self) -> BlockId {
        match self.origin {
            SelectedBlockOrigin::Source(block) => block,
            SelectedBlockOrigin::Operation { source, .. } => source,
            SelectedBlockOrigin::CaseDispatch { source, .. } => source,
            SelectedBlockOrigin::EdgeTransfer { target, .. } => target,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedSuccessorRole {
    Semantic,
    OperationContinuation { operation: OperationId },
    EdgeTransferContinuation,
    CaseDispatchContinuation,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedTerminator {
    /// Defensive trap encoding for an impossible checked storage observation.
    /// This has no authored crash cause or normal-return semantics.
    EliminateEmpty {
        instruction: SelectedInstruction,
        psi_edge: EdgeId,
    },
    InvokeNoNormal {
        instruction: SelectedInstruction,
        psi_edge: EdgeId,
    },
    OperationInvokeNoNormal {
        instruction: SelectedInstruction,
        operation: OperationId,
    },
    OperationTrap {
        instruction: SelectedInstruction,
        operation: OperationId,
    },
    Crash {
        instruction: SelectedInstruction,
        psi_edge: EdgeId,
        cause: terminal_psi::CrashCause,
        site_guard: Vec<terminal_psi::CrashPredicateTerm>,
        frontier_lower_bound: Vec<semantic_vocabulary::ClaimId>,
    },
    PrivilegeExit {
        instruction: SelectedInstruction,
        psi_edge: EdgeId,
        kind: terminal_psi::PrivilegeExitKind,
    },
    HostedExitProcess {
        instruction: SelectedInstruction,
        completion_edge: EdgeId,
    },
    Jump {
        instruction: SelectedInstruction,
        successor: SelectedSuccessor,
    },
    ConditionalBranch {
        instruction: SelectedInstruction,
        when_nonzero: SelectedSuccessor,
        when_zero: SelectedSuccessor,
    },
    ConditionalBranchZero {
        instruction: SelectedInstruction,
        when_zero: SelectedSuccessor,
        when_nonzero: SelectedSuccessor,
    },
    ConditionalBranchU64LessThan {
        instruction: SelectedInstruction,
        when_less: SelectedSuccessor,
        when_not_less: SelectedSuccessor,
    },
    ConditionalBranchI64LessThan {
        instruction: SelectedInstruction,
        when_less: SelectedSuccessor,
        when_not_less: SelectedSuccessor,
    },
    ConditionalBranchU64GreaterOrEqual {
        instruction: SelectedInstruction,
        when_not_less: SelectedSuccessor,
        when_less: SelectedSuccessor,
    },
    ConditionalBranchI64GreaterOrEqual {
        instruction: SelectedInstruction,
        when_not_less: SelectedSuccessor,
        when_less: SelectedSuccessor,
    },
    ConditionalBranchU64LessOrEqual {
        instruction: SelectedInstruction,
        when_less_or_equal: SelectedSuccessor,
        when_greater: SelectedSuccessor,
    },
    ConditionalBranchU64GreaterThan {
        instruction: SelectedInstruction,
        when_greater: SelectedSuccessor,
        when_less_or_equal: SelectedSuccessor,
    },
    Return {
        instruction: SelectedInstruction,
        psi_return_edge: EdgeId,
    },
    TailCall {
        instruction: SelectedInstruction,
        psi_return_edge: EdgeId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedSuccessor {
    pub role: SelectedSuccessorRole,
    pub psi_edge: Option<EdgeId>, // Absent only for operation-internal control.
    pub block: SelectedBlockId,
    pub source_target: BlockId,
    pub bindings: Vec<SelectedValueBinding>,
    pub structural_bindings: Vec<SelectedStructuralBinding>,
    pub structural_case: Option<crate::SelectedStructuralCaseEdge>,
    pub work: Vec<WorkSettlement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedStructuralBinding {
    pub semantic: operation_operands::values::AbstractStructuralBinding,
    pub transport: SelectedStructuralTransport,
    pub source_indices: Vec<target_vocabulary::LegalizedRuntimeIndexOperand>,
}

impl SelectedStructuralBinding {
    pub fn source_read_roles(&self) -> impl Iterator<Item = crate::SelectedMemoryAccessRole> + '_ {
        self.source_indices
            .iter()
            .map(|index| ReadIndexedPrimitive {
                index: index.operand.value,
                stride: index.stride,
                extent: index.extent,
                obligation: index.obligation,
                accepted_fact: index.accepted_fact,
            })
            .chain(self.source_indices.is_empty().then_some(ReadPlace))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedStructuralTransport {
    Unused,
    ScalarReference {
        base: SelectedAddressBase,
        byte_offset: u32,
        source: SelectedScalarReferenceSource,
        destination: crate::LocalStorageSlotId,
    },
    WholeValue {
        argument: VirtualRegisterId,
        source_byte_offset: u32,
        destination: crate::LocalStorageSlotId,
        byte_size: u32,
        alignment: u16,
    },
    Address {
        base: SelectedAddressBase,
        byte_offset: u32,
        byte_count: u32,
        destination: crate::LocalStorageSlotId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedScalarReferenceSource {
    Canonical { codec: u64 },
    Descriptor,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedAddressBase {
    Register(VirtualRegisterId),
    Local(crate::LocalStorageSlotId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedValueBinding {
    pub semantic: ValueBinding,
    pub transport: SelectedValueTransport,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedValueTransport {
    Unused,
    Registers {
        argument: VirtualRegisterId,
        parameter: VirtualRegisterId,
    },
}

macro_rules! terminator_instruction_match {
    ($terminator:expr) => {
        match $terminator {
            SelectedTerminator::EliminateEmpty { instruction, .. }
            | SelectedTerminator::InvokeNoNormal { instruction, .. }
            | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
            | SelectedTerminator::ConditionalBranch { instruction, .. }
            | SelectedTerminator::ConditionalBranchZero { instruction, .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { instruction, .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { instruction, .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { instruction, .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { instruction, .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { instruction, .. }
            | SelectedTerminator::Jump { instruction, .. }
            | SelectedTerminator::Return { instruction, .. }
            | SelectedTerminator::TailCall { instruction, .. }
            | SelectedTerminator::Crash { instruction, .. }
            | SelectedTerminator::PrivilegeExit { instruction, .. }
            | SelectedTerminator::OperationTrap { instruction, .. }
            | SelectedTerminator::HostedExitProcess { instruction, .. } => instruction,
        }
    };
}

pub fn terminator_instruction(terminator: &SelectedTerminator) -> &SelectedInstruction {
    terminator_instruction_match!(terminator)
}

pub fn terminator_instruction_mut(terminator: &mut SelectedTerminator) -> &mut SelectedInstruction {
    terminator_instruction_match!(terminator)
}

/// Direct CFG edges in binding order. No terminator has more than two, so
/// shared and mutable walks can both borrow the edges without a heap buffer.
#[derive(Clone, Copy)]
pub enum Successors<Edge> {
    None,
    One([Edge; 1]),
    Two([Edge; 2]),
}

impl<Edge> std::ops::Deref for Successors<Edge> {
    type Target = [Edge];
    fn deref(&self) -> &[Edge] {
        match self {
            Self::None => &[],
            Self::One(edges) => edges,
            Self::Two(edges) => edges,
        }
    }
}

impl<Edge> std::ops::DerefMut for Successors<Edge> {
    fn deref_mut(&mut self) -> &mut [Edge] {
        match self {
            Self::None => &mut [],
            Self::One(edges) => edges,
            Self::Two(edges) => edges,
        }
    }
}

impl<Edge> IntoIterator for Successors<Edge> {
    type Item = Edge;
    type IntoIter = std::iter::Flatten<std::array::IntoIter<Option<Edge>, 2>>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_options().into_iter().flatten()
    }
}

impl<Edge> Successors<Edge> {
    fn into_options(self) -> [Option<Edge>; 2] {
        match self {
            Self::None => [None, None],
            Self::One([edge]) => [Some(edge), None],
            Self::Two(edges) => edges.map(Some),
        }
    }
}

macro_rules! terminator_successors_match {
    ($terminator:expr) => {
        match $terminator {
            SelectedTerminator::Jump { successor, .. } => Successors::One([successor]),
            SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } => Successors::Two([when_nonzero, when_zero]),
            SelectedTerminator::ConditionalBranchZero {
                when_zero,
                when_nonzero,
                ..
            } => Successors::Two([when_zero, when_nonzero]),
            SelectedTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                when_less,
                when_not_less,
                ..
            } => Successors::Two([when_less, when_not_less]),
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            } => Successors::Two([when_not_less, when_less]),
            SelectedTerminator::ConditionalBranchU64LessOrEqual {
                when_less_or_equal,
                when_greater,
                ..
            } => Successors::Two([when_less_or_equal, when_greater]),
            SelectedTerminator::ConditionalBranchU64GreaterThan {
                when_greater,
                when_less_or_equal,
                ..
            } => Successors::Two([when_greater, when_less_or_equal]),
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::HostedExitProcess { .. } => Successors::None,
        }
    };
}

#[inline]
pub fn terminator_successors(terminator: &SelectedTerminator) -> Successors<&SelectedSuccessor> {
    terminator_successors_match!(terminator)
}

#[inline]
pub fn terminator_successors_mut(
    terminator: &mut SelectedTerminator,
) -> Successors<&mut SelectedSuccessor> {
    terminator_successors_match!(terminator)
}

#[inline]
pub fn terminator_successor_blocks(
    terminator: &SelectedTerminator,
) -> [Option<SelectedBlockId>; 2] {
    terminator_successors(terminator)
        .into_options()
        .map(|edge| edge.map(|successor| successor.block))
}

#[macro_export]
macro_rules! terminator_no_successor_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedTerminator::EliminateEmpty { $($fields)* }
            | $crate::SelectedTerminator::InvokeNoNormal { $($fields)* }
            | $crate::SelectedTerminator::OperationInvokeNoNormal { $($fields)* }
            | $crate::SelectedTerminator::Crash { $($fields)* }
            | $crate::SelectedTerminator::PrivilegeExit { $($fields)* }
            | $crate::SelectedTerminator::OperationTrap { $($fields)* }
            | $crate::SelectedTerminator::HostedExitProcess { $($fields)* }
            | $crate::SelectedTerminator::Return { $($fields)* }
            | $crate::SelectedTerminator::TailCall { $($fields)* }
    };
}

#[macro_export]
macro_rules! conditional_branch_less_pair_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedTerminator::ConditionalBranchI64LessThan { $($fields)* }
            | $crate::SelectedTerminator::ConditionalBranchU64LessThan { $($fields)* }
    };
}

#[macro_export]
macro_rules! conditional_branch_greater_or_equal_pair_pattern {
    ($($fields:tt)*) => {
        $crate::SelectedTerminator::ConditionalBranchI64GreaterOrEqual { $($fields)* }
            | $crate::SelectedTerminator::ConditionalBranchU64GreaterOrEqual { $($fields)* }
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn successor_walks_preserve_branch_order_and_update_the_original_edges() {
        let instruction = |kind| SelectedInstruction {
            id: SelectedInstructionId(0),
            kind,
            constraint: register_model::RegisterConstraintKey::instruction(1),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: Default::default(),
        };
        let edge = |block| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: EdgeId::new(u64::from(block)),
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block)).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let mut branch = SelectedTerminator::ConditionalBranchZero {
            instruction: instruction(crate::SelectedInstructionKind::ConditionalBranchZero),
            when_zero: edge(7),
            when_nonzero: edge(3),
        };
        assert_eq!(
            terminator_successor_blocks(&branch),
            [Some(SelectedBlockId(7)), Some(SelectedBlockId(3))]
        );
        for (successor, redirected) in terminator_successors_mut(&mut branch)
            .into_iter()
            .zip([2, 5])
        {
            successor.block = SelectedBlockId(redirected);
        }
        let shared = terminator_successors(&branch);
        assert_eq!(shared[0].block, SelectedBlockId(2));
        assert_eq!(shared[1].block, SelectedBlockId(5));

        let jump = SelectedTerminator::Jump {
            instruction: instruction(crate::SelectedInstructionKind::Jump),
            successor: edge(4),
        };
        assert_eq!(
            terminator_successor_blocks(&jump),
            [Some(SelectedBlockId(4)), None]
        );
        let exit = SelectedTerminator::Return {
            instruction: instruction(crate::SelectedInstructionKind::ReturnUnit),
            psi_return_edge: EdgeId::new(1).unwrap(),
        };
        assert!(terminator_successors(&exit).is_empty());
    }

    #[test]
    fn selected_function_contracts_exposes_block_entry_claims_and_identity_distinguishes_them() {
        let claim = terminal_psi::EntryClaim {
            claim: semantic_vocabulary::ClaimId::new(4).unwrap(),
            input: semantic_vocabulary::PlaceId::new(2).unwrap(),
            path: Vec::new().into(),
        };
        let empty_structural = target_vocabulary::LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        };
        let mut with_claim_structural = empty_structural.clone();
        with_claim_structural.block_entry_claims = std::sync::Arc::from([claim.clone()]);

        assert_ne!(
            empty_structural.canonical_bytes(),
            with_claim_structural.canonical_bytes()
        );

        let mut contracts = SelectedFunctionContracts {
            payloads: Default::default(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        };
        assert!(contracts.block_entry_claims().is_empty());

        contracts.structural = Some(with_claim_structural);
        assert_eq!(contracts.block_entry_claims(), &[claim]);
    }
}
