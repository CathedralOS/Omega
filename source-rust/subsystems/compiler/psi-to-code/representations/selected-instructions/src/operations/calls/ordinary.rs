// Frame/local storage slot identities, ordinary call contracts, memory-access evidence, and boundary settlements.

use crate::{SelectedBlockId, SelectedInstructionId};
use operation_evidence::provenance::EffectLink;
use operation_evidence::provenance::OwnershipEvent;
use semantic_vocabulary::InvocationSite::ExternalCompletion;
use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, OperationId, PlaceId};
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

    // @Volatile: tag bytes (0..=12) feed content-identity digests; keep unique and stable across variants.
    pub fn encode_identity(self, bytes: &mut Vec<u8>) {
        match self {
            Self::InvocationResult { edge } => {
                let mut encoded_slot_identity = [0u8; 9];
                encoded_slot_identity[0] = 8;
                encoded_slot_identity[1..9].copy_from_slice(&edge.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::InvocationArgument {
                edge,
                argument_index,
            } => {
                let mut encoded_slot_identity = [0u8; 13];
                encoded_slot_identity[0] = 9;
                encoded_slot_identity[1..9].copy_from_slice(&edge.get().to_le_bytes());
                encoded_slot_identity[9..13].copy_from_slice(&argument_index.to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::EdgeSnapshot {
                edge,
                binding_index,
            } => {
                let mut encoded_slot_identity = [0u8; 13];
                encoded_slot_identity[0] = 6;
                encoded_slot_identity[1..9].copy_from_slice(&edge.get().to_le_bytes());
                encoded_slot_identity[9..13].copy_from_slice(&binding_index.to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::StructuralCallArgument {
                operation,
                argument_index,
            } => {
                let mut encoded_slot_identity = [0u8; 13];
                encoded_slot_identity[0] = 5;
                encoded_slot_identity[1..9].copy_from_slice(&operation.get().to_le_bytes());
                encoded_slot_identity[9..13].copy_from_slice(&argument_index.to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::StructuralParameter { place } => {
                let mut encoded_slot_identity = [0u8; 9];
                encoded_slot_identity[0] = 4;
                encoded_slot_identity[1..9].copy_from_slice(&place.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::StructuralBlockParameter { block, place } => {
                let mut encoded_slot_identity = [0u8; 17];
                encoded_slot_identity[0] = 3;
                encoded_slot_identity[1..9].copy_from_slice(&block.get().to_le_bytes());
                encoded_slot_identity[9..17].copy_from_slice(&place.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::Spill { register } => {
                let mut encoded_slot_identity = [0u8; 5];
                encoded_slot_identity[0] = 2;
                encoded_slot_identity[1..5].copy_from_slice(&register.0.to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::Structural { operation, place } => {
                let mut encoded_slot_identity = [0u8; 17];
                encoded_slot_identity[0] = 0;
                encoded_slot_identity[1..9].copy_from_slice(&operation.get().to_le_bytes());
                encoded_slot_identity[9..17].copy_from_slice(&place.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::BoundaryResult { operation } => {
                let mut encoded_slot_identity = [0u8; 9];
                encoded_slot_identity[0] = 7;
                encoded_slot_identity[1..9].copy_from_slice(&operation.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::Boundary { operation } => {
                let mut encoded_slot_identity = [0u8; 9];
                encoded_slot_identity[0] = 1;
                encoded_slot_identity[1..9].copy_from_slice(&operation.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::Inlined {
                call_site,
                slot_index,
            } => {
                let mut encoded_slot_identity = [0u8; 9];
                encoded_slot_identity[0] = 10;
                encoded_slot_identity[1..5].copy_from_slice(&call_site.to_le_bytes());
                encoded_slot_identity[5..9].copy_from_slice(&slot_index.to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::WideScalar { value } => {
                let mut encoded_slot_identity = [0u8; 9];
                encoded_slot_identity[0] = 11;
                encoded_slot_identity[1..9].copy_from_slice(&value.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
            }
            Self::WideScratch { operation, slot } => {
                let mut encoded_slot_identity = [0u8; 13];
                encoded_slot_identity[0] = 12;
                encoded_slot_identity[1..9].copy_from_slice(&operation.get().to_le_bytes());
                encoded_slot_identity[9..13].copy_from_slice(&slot.to_le_bytes());
                bytes.extend_from_slice(&encoded_slot_identity);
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

/// Explicit justification for every local stack slot in a `SelectedFunction`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StackSlotReason {
    /// Place whose address escapes into a pointer, reference, or indirect memory consumer.
    EscapedAddress(PlaceId),
    /// Structural aggregate that cannot live purely in scalar or vector SSA registers.
    NonRegisterAggregate(PlaceId),
    /// Non-inlined ABI call boundary buffer (indirect result, call argument, or foreign call).
    NonInlinedAbiCall(OperationId),
    /// Structural entry parameter homed on the frame for ABI or indirect access.
    StructuralParameterHome(PlaceId),
    /// Structural block parameter homed on the frame.
    StructuralBlockParameterHome(PlaceId),
    /// Edge-transfer snapshot or invocation argument/result scratch slot.
    EdgeTransferScratch(EdgeId),
    /// Boundary descriptor or boundary result staging slot.
    BoundaryStaging(OperationId),
    /// Multiword fixed-width integer (`> 64`-bit) home or scratch slot.
    WideIntegerHome,
    /// Register allocator spill slot emitted under genuine register pressure.
    RegisterSpill(crate::VirtualRegisterId),
}

impl StackSlotReason {
    /// Derives a matching `StackSlotReason` from a `LocalStorageSlotId` for test fixtures.
    #[doc(hidden)]
    pub const fn for_test_slot(id: LocalStorageSlotId) -> Self {
        match id {
            LocalStorageSlotId::InvocationResult { edge }
            | LocalStorageSlotId::InvocationArgument { edge, .. }
            | LocalStorageSlotId::EdgeSnapshot { edge, .. } => Self::EdgeTransferScratch(edge),
            LocalStorageSlotId::StructuralParameter { place } => {
                Self::StructuralParameterHome(place)
            }
            LocalStorageSlotId::StructuralBlockParameter { place, .. } => {
                Self::StructuralBlockParameterHome(place)
            }
            LocalStorageSlotId::Spill { register } => Self::RegisterSpill(register),
            LocalStorageSlotId::Structural { place, .. } => Self::NonRegisterAggregate(place),
            LocalStorageSlotId::StructuralCallArgument { operation, .. } => {
                Self::NonInlinedAbiCall(operation)
            }
            LocalStorageSlotId::Boundary { operation }
            | LocalStorageSlotId::BoundaryResult { operation } => Self::BoundaryStaging(operation),
            LocalStorageSlotId::Inlined { .. }
            | LocalStorageSlotId::WideScalar { .. }
            | LocalStorageSlotId::WideScratch { .. } => Self::WideIntegerHome,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedLocalStorageSlot {
    pub id: LocalStorageSlotId,
    pub byte_size: u32,
    pub alignment: u16, // Power-of-two byte alignment required by the slot's value layout.
    pub reason: StackSlotReason,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedOutgoingArgumentSlot {
    pub id: OutgoingArgumentSlotId,
    pub byte_size: u32,
    pub alignment: u16,
    pub abi_stack_byte_offset: u32, // Byte offset relative to outgoing SP at the call boundary.
}

impl SelectedOutgoingArgumentSlot {
    // A `ValueCopy` slot with alignment exceeding the ABI stack alignment cannot
    // rely on SP alignment alone, so we pad the reservation by the difference
    // and let frame lowering align the pointer dynamically inside that window.
    pub const fn reserved_byte_size(&self, stack_alignment: u16) -> Option<u32> {
        let padding = if matches!(self.id.role, OutgoingArgumentSlotRole::ValueCopy) {
            self.alignment.saturating_sub(stack_alignment) as u32
        } else {
            0
        };
        self.byte_size.checked_add(padding)
    }

    pub const fn reservation_alignment(&self, stack_alignment: u16) -> u16 {
        if matches!(self.id.role, OutgoingArgumentSlotRole::ValueCopy)
            && stack_alignment < self.alignment
        {
            stack_alignment
        } else {
            self.alignment
        }
    }
}

#[derive(Debug, Clone, Eq)]
pub struct SelectedCallContract {
    pub instruction: SelectedInstructionId,
    pub owner: target_vocabulary::CallSiteOwner,
    pub call: std::sync::Arc<target_vocabulary::LegalizedScalarCall>,
    pub effect: EffectLink,
    pub ownership: std::sync::Arc<[OwnershipEvent]>,
    /// Calls below the effective owner, outermost first. An empty path denotes
    /// a local call. The last machine owns the original call's value, effect,
    /// ownership and proof IDs. Stack slots still use the effective owner.
    pub inline_path: crate::InlineCallPath,
}

impl PartialEq for SelectedCallContract {
    fn eq(&self, other: &Self) -> bool {
        self.instruction == other.instruction
            && self.owner == other.owner
            && self.effect == other.effect
            && self.inline_path == other.inline_path
            && (std::sync::Arc::ptr_eq(&self.call, &other.call) || self.call == other.call)
            && (std::sync::Arc::ptr_eq(&self.ownership, &other.ownership)
                || self.ownership == other.ownership)
    }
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
            Self::HostedWriteByteI32 { operation, .. } => (*operation).into(),
            Self::HostedExitProcessI32 { edge, .. } => ExternalCompletion(*edge),
        }
    }

    // @Volatile: discriminant bytes (0..=2) feed canonical settlement commitments.
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(48);
        match self {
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

#[cfg(test)]
mod tests {
    use super::{
        LocalStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole,
        SelectedOutgoingArgumentSlot,
    };
    use crate::VirtualRegisterId;
    use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, OperationId, PlaceId, ValueId};

    #[test]
    fn local_storage_slot_predicates_and_identity_bytes_are_distinct_and_exact() {
        let operation_id = OperationId::new(11).expect("op");
        let place = PlaceId::new(22).expect("place");
        let edge = EdgeId::new(33).expect("edge");
        let block = BlockId::new(44).expect("block");
        let value = ValueId::new(55).expect("value");

        let structural = LocalStorageSlotId::Structural {
            operation: operation_id,
            place,
        };
        assert_eq!(structural.operation(), Some(operation_id));
        assert_eq!(structural.structural_place(), Some(place));
        let mut bytes = Vec::new();
        structural.encode_identity(&mut bytes);
        assert_eq!(bytes.len(), 17);
        assert_eq!((bytes[0], bytes[1], bytes[9]), (0, 11, 22));

        let spill = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(260),
        };
        assert_eq!(spill.operation(), None);
        assert_eq!(spill.structural_place(), None);
        bytes.clear();
        spill.encode_identity(&mut bytes);
        assert_eq!(bytes, vec![2, 4, 1, 0, 0]);

        let all = [
            structural,
            LocalStorageSlotId::Boundary {
                operation: operation_id,
            },
            spill,
            LocalStorageSlotId::StructuralBlockParameter { block, place },
            LocalStorageSlotId::StructuralParameter { place },
            LocalStorageSlotId::StructuralCallArgument {
                operation: operation_id,
                argument_index: 1,
            },
            LocalStorageSlotId::EdgeSnapshot {
                edge,
                binding_index: 2,
            },
            LocalStorageSlotId::BoundaryResult {
                operation: operation_id,
            },
            LocalStorageSlotId::InvocationResult { edge },
            LocalStorageSlotId::InvocationArgument {
                edge,
                argument_index: 3,
            },
            LocalStorageSlotId::Inlined {
                call_site: 4,
                slot_index: 5,
            },
            LocalStorageSlotId::WideScalar { value },
            LocalStorageSlotId::WideScratch {
                operation: operation_id,
                slot: 6,
            },
        ];
        let mut tags = Vec::new();
        for slot in all {
            bytes.clear();
            slot.encode_identity(&mut bytes);
            assert!(!bytes.is_empty());
            tags.push(bytes[0]);
        }
        tags.sort_unstable();
        tags.dedup();
        assert_eq!(tags.len(), all.len());
    }

    #[test]
    fn outgoing_argument_slot_reservation_sizing_handles_roles_and_overflow() {
        let operation_id = OperationId::new(1).expect("op");
        let argument = SelectedOutgoingArgumentSlot {
            id: OutgoingArgumentSlotId {
                invocation_site: InvocationSite::from(operation_id),
                argument_index: 0,
                role: OutgoingArgumentSlotRole::Argument,
            },
            byte_size: 24,
            alignment: 32,
            abi_stack_byte_offset: 0,
        };
        assert_eq!(argument.reserved_byte_size(16), Some(24));
        assert_eq!(argument.reservation_alignment(16), 32);

        let value_copy = SelectedOutgoingArgumentSlot {
            id: OutgoingArgumentSlotId {
                role: OutgoingArgumentSlotRole::ValueCopy,
                ..argument.id
            },
            ..argument
        };
        assert_eq!(value_copy.reserved_byte_size(16), Some(40));
        assert_eq!(value_copy.reservation_alignment(16), 16);

        let overflow = SelectedOutgoingArgumentSlot {
            byte_size: u32::MAX - 5,
            ..value_copy
        };
        assert_eq!(overflow.reserved_byte_size(16), None);
    }
}
