use crate::{SelectedBlockId, SelectedInstructionId};
use operation_evidence::provenance::EffectLink;
use operation_evidence::provenance::OwnershipEvent;
use semantic_vocabulary::InvocationSite::ExternalCompletion;
use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, OperationId, PlaceId};
use target_vocabulary::encode_hosted_read_byte_identity;
use target_vocabulary::identity::encode_boundary_execution_identity;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OutgoingArgumentSlotId {
    pub invocation_site: InvocationSite,
    pub argument_index: u32,
    pub role: OutgoingArgumentSlotRole,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OutgoingArgumentSlotRole {
    Argument,
    ValueCopy,
}

impl OutgoingArgumentSlotId {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LocalStorageSlotId {
    InvocationResult {
        edge: EdgeId,
    },
    InvocationArgument {
        edge: EdgeId,
        argument_index: u32,
    },
    StructuralParameter {
        place: PlaceId,
    },
    StructuralBlockParameter {
        block: BlockId,
        place: PlaceId,
    },
    Spill {
        register: crate::VirtualRegisterId,
    },
    Structural {
        operation: OperationId,
        place: PlaceId,
    },
    StructuralCallArgument {
        operation: OperationId,
        argument_index: u32,
    },
    EdgeSnapshot {
        edge: semantic_vocabulary::EdgeId,
        binding_index: u32,
    },
    Boundary {
        operation: OperationId,
    },
    BoundaryResult {
        operation: OperationId,
    },
    Inlined {
        call_site: u32,
        slot_index: u32,
    },
    /// Stack home for a multiword fixed-width integer (`65..=4096` bits) SSA value.
    WideScalar {
        value: semantic_vocabulary::ValueId,
    },
    /// Operation-local scratch storage used by multiword integer lowering.
    WideScratch {
        operation: OperationId,
        slot: u32,
    },
}

impl LocalStorageSlotId {
    pub const fn operation(self) -> Option<OperationId> {
        match self {
            Self::Structural { operation, .. }
            | Self::StructuralCallArgument { operation, .. }
            | Self::Boundary { operation }
            | Self::BoundaryResult { operation }
            | Self::WideScratch { operation, .. } => Some(operation),
            Self::InvocationResult { .. }
            | Self::InvocationArgument { .. }
            | Self::Spill { .. }
            | Self::EdgeSnapshot { .. }
            | Self::StructuralBlockParameter { .. }
            | Self::StructuralParameter { .. }
            | Self::Inlined { .. }
            | Self::WideScalar { .. } => None,
        }
    }

    pub const fn structural_place(self) -> Option<PlaceId> {
        match self {
            Self::Structural { place, .. }
            | Self::StructuralBlockParameter { place, .. }
            | Self::StructuralParameter { place } => Some(place),
            Self::InvocationResult { .. }
            | Self::InvocationArgument { .. }
            | Self::Boundary { .. }
            | Self::BoundaryResult { .. }
            | Self::Spill { .. }
            | Self::StructuralCallArgument { .. }
            | Self::EdgeSnapshot { .. }
            | Self::Inlined { .. }
            | Self::WideScalar { .. }
            | Self::WideScratch { .. } => None,
        }
    }

    pub fn encode_identity(self, bytes: &mut Vec<u8>) {
        match self {
            Self::InvocationResult { edge } => {
                bytes.push(8);
                crate::codec_bytes::push_encoded(bytes, edge.get().to_le_bytes());
            }
            Self::InvocationArgument {
                edge,
                argument_index,
            } => {
                bytes.push(9);
                crate::codec_bytes::push_encoded(bytes, edge.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, argument_index.to_le_bytes());
            }
            Self::EdgeSnapshot {
                edge,
                binding_index,
            } => {
                bytes.push(6);
                crate::codec_bytes::push_encoded(bytes, edge.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, binding_index.to_le_bytes());
            }
            Self::StructuralCallArgument {
                operation,
                argument_index,
            } => {
                bytes.push(5);
                crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, argument_index.to_le_bytes());
            }
            Self::StructuralParameter { place } => {
                bytes.push(4);
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
            }
            Self::StructuralBlockParameter { block, place } => {
                bytes.push(3);
                crate::codec_bytes::push_encoded(bytes, block.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
            }
            Self::Spill { register } => {
                bytes.push(2);
                crate::codec_bytes::push_encoded(bytes, register.0.to_le_bytes());
            }
            Self::Structural { operation, place } => {
                bytes.push(0);
                crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
            }
            Self::BoundaryResult { operation } => {
                bytes.push(7);
                crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
            }
            Self::Boundary { operation } => {
                bytes.push(1);
                crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
            }
            Self::Inlined {
                call_site,
                slot_index,
            } => {
                bytes.push(10);
                crate::codec_bytes::push_encoded(bytes, call_site.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, slot_index.to_le_bytes());
            }
            Self::WideScalar { value } => {
                bytes.push(11);
                crate::codec_bytes::push_encoded(bytes, value.get().to_le_bytes());
            }
            Self::WideScratch { operation, slot } => {
                bytes.push(12);
                crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, slot.to_le_bytes());
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FrameStorageSlotId {
    ActivationBase,
    Incoming {
        parameter_index: u32,
        abi_stack_byte_offset: u32,
    },
    Outgoing(OutgoingArgumentSlotId),
    Local(LocalStorageSlotId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedLocalStorageSlot {
    pub id: LocalStorageSlotId,
    pub byte_size: u32,
    pub alignment: u16,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedOutgoingArgumentSlot {
    pub id: OutgoingArgumentSlotId,
    pub byte_size: u32,
    pub alignment: u16,
    pub abi_stack_byte_offset: u32,
}

impl SelectedOutgoingArgumentSlot {
    pub fn reserved_byte_size(&self, stack_alignment: u16) -> Option<u32> {
        let padding = if self.id.role == OutgoingArgumentSlotRole::ValueCopy {
            u32::from(self.alignment.saturating_sub(stack_alignment))
        } else {
            0
        };
        self.byte_size.checked_add(padding)
    }

    pub fn reservation_alignment(&self, stack_alignment: u16) -> u16 {
        if self.id.role == OutgoingArgumentSlotRole::ValueCopy {
            self.alignment.min(stack_alignment)
        } else {
            self.alignment
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedCallContract {
    pub instruction: SelectedInstructionId,
    pub owner: target_vocabulary::CallSiteOwner,
    pub call: target_vocabulary::LegalizedScalarCall,
    pub effect: EffectLink,
    pub ownership: Vec<OwnershipEvent>,
    pub inlined_from_callee: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedMemoryAccessRole {
    ReadReturnedView {
        producer: OperationId,
    },
    ReadByteSpan {
        length: semantic_vocabulary::ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    WriteByteSpan {
        length: semantic_vocabulary::ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    WriteByteSequence {
        index: semantic_vocabulary::ValueId,
        value: semantic_vocabulary::ValueId,
        length: semantic_vocabulary::ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ReadByteSequence {
        index: semantic_vocabulary::ValueId,
        length: semantic_vocabulary::ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ReadMeasuredSpan {
        length: semantic_vocabulary::ValueId,
    },
    WriteIndexedPrimitive {
        index: semantic_vocabulary::ValueId,
        value: semantic_vocabulary::ValueId,
        stride: u32,
        extent: Option<u64>,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    WriteIndexedStructural {
        index: semantic_vocabulary::ValueId,
        stride: u32,
        extent: Option<u64>,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ReadIndexedPrimitive {
        index: semantic_vocabulary::ValueId,
        stride: u32,
        extent: Option<u64>,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ReadElementView {
        index: semantic_vocabulary::ValueId,
        length: semantic_vocabulary::ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    WriteElementView {
        index: semantic_vocabulary::ValueId,
        length: semantic_vocabulary::ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ReadPlace,
    WritePlace,
    ReadBacking,
    WriteBacking,
    ReadBackingSpan,
    WriteBackingSpan,
    ReadLocal {
        slot: LocalStorageSlotId,
    },
    WriteLocal {
        slot: LocalStorageSlotId,
    },
    AddressLocal {
        slot: LocalStorageSlotId,
    },
    WriteOutgoing {
        slot: OutgoingArgumentSlotId,
    },
    AddressOutgoing {
        slot: OutgoingArgumentSlotId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedMemoryAccess {
    pub instruction: SelectedInstructionId,
    pub origin: SelectedMemoryAccessOrigin,
    pub place: PlaceId,
    pub byte_offset: u32,
    pub byte_count: u32,
    pub role: SelectedMemoryAccessRole,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedMemoryAccessOrigin {
    Operation(OperationId),
    Edge(EdgeId),
    Block(BlockId),
}

impl SelectedMemoryAccessOrigin {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedBoundarySettlement {
    pub block: SelectedBlockId,
    pub instruction_index: u32,
    pub settlement: SelectedBoundarySettlementPayload,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedBoundarySettlementPayload {
    HostedReadByte {
        operation: OperationId,
        boundary: semantic_vocabulary::BoundaryMachineId,
        result: terminal_psi::StructuralOperationResult,
        layout: calling_conventions::ConventionalSumLayout,
    },
    HostedExitProcessI32 {
        edge: semantic_vocabulary::EdgeId,
        execution: target_vocabulary::BoundaryExecutionBinding,
        boundary: semantic_vocabulary::BoundaryMachineId,
        source: semantic_vocabulary::ValueId,
    },
    ClaimCompletion(target_vocabulary::LegalizedBoundarySettlement),
    HostedWriteByteI32 {
        operation: OperationId,
        execution: target_vocabulary::BoundaryExecutionBinding,
        boundary: semantic_vocabulary::BoundaryMachineId,
        source: semantic_vocabulary::ValueId,
    },
}

impl SelectedBoundarySettlementPayload {
    pub fn invocation_site(&self) -> semantic_vocabulary::InvocationSite {
        match self {
            Self::ClaimCompletion(settlement) => settlement.operation.into(),
            Self::HostedReadByte { operation, .. } | Self::HostedWriteByteI32 { operation, .. } => {
                (*operation).into()
            }
            Self::HostedExitProcessI32 { edge, .. } => ExternalCompletion(*edge),
        }
    }

    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        match self {
            Self::HostedReadByte {
                operation,
                boundary,
                result,
                layout,
            } => {
                bytes.push(3);
                encode_hosted_read_byte_identity(&mut bytes, *operation, *boundary, result, layout);
            }
            Self::ClaimCompletion(settlement) => {
                bytes.push(0);
                bytes.extend_from_slice(&settlement.canonical_bytes());
            }
            Self::HostedExitProcessI32 {
                edge,
                execution,
                boundary,
                source,
            } => {
                bytes.push(2);
                crate::codec_bytes::push_encoded(&mut bytes, edge.get().to_le_bytes());
                encode_boundary_execution_identity(&mut bytes, *execution);
                crate::codec_bytes::push_encoded(&mut bytes, boundary.get().to_le_bytes());
                crate::codec_bytes::push_encoded(&mut bytes, source.get().to_le_bytes());
            }
            Self::HostedWriteByteI32 {
                operation,
                execution,
                boundary,
                source,
            } => {
                bytes.push(1);
                crate::codec_bytes::push_encoded(&mut bytes, operation.get().to_le_bytes());
                encode_boundary_execution_identity(&mut bytes, *execution);
                crate::codec_bytes::push_encoded(&mut bytes, boundary.get().to_le_bytes());
                crate::codec_bytes::push_encoded(&mut bytes, source.get().to_le_bytes());
            }
        }
        bytes
    }
}
