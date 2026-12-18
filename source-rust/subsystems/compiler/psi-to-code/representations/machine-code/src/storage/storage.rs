// Physical ABI parameter homes, durable scalar homes, and target stack-frame
// layouts and protocols.
//
// We group two halves of physical storage evidence under `storage`:
//   - parameter and scalar residence records defined here (`UnitParameterHomeRecord`,
//     `StructuralSourceLocation`, `UnitScalarHomeRecord`) that distinguish local
//     stack homes from incoming ABI pointers, and
//   - target stack-frame geometry, callee-save storage plans, packed prologue/epilogue
//     byte/step arenas, and applied frame records (`frames`, re-exported here).

// All records in this module are non-authoritative representation data; frame
// invariants, stack-probe geometry, and unwind rosters are independently verified
// by the backend rather than trusted by construction.

mod frames;

pub use frames::{
    CalleeSaveFrameSlot, FrameProtocolByteSpan, FrameProtocolStepSpan, FrameUnwindPlan,
    FrameUnwindRestore, FunctionAppliedFrameEpilogue, FunctionAppliedFrameProtocol,
    FunctionFragmentFrameApplication, FunctionNonAuthoritativeCalleeSaveStorage,
    FunctionTargetFrameLayout, FunctionTargetFrameProtocolEncoding, LocalStorageFrameSlot,
    NonAuthoritativeCalleeSaveSlot, NonAuthoritativeCalleeSaveSlotId,
    NonAuthoritativeCalleeSaveStoragePlan, NonAuthoritativeCalleeSaveStoragePolicy,
    OutgoingAbiFrameArea, ReturnAddressFrameCustody, StackProbePlan, TargetFrameLayoutPlan,
    TargetFrameLayoutPolicy, TargetFrameProtocolEncodingPlan, TargetFrameProtocolEncodingPolicy,
};

use calling_conventions::{CallPlan, ValuePlacement, ValueShape};
use semantic_vocabulary::{OperationId, PlaceId, ScalarType, StructuralTypeId, ValueId};
use target_vocabulary::MachineRegister;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitParameterHomeRecord {
    pub place: PlaceId,
    pub structural_type: StructuralTypeId,
    pub multiplicity: terminal_psi::StructuralMultiplicity,
    pub access: terminal_psi::StructuralAccess,
    pub shape: ValueShape,
    pub source: ValuePlacement,
    pub location: StructuralSourceLocation,
    pub indirect: bool, // Valid only with exact ABI pointer placement; never denotes an invented stack home
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnitParameterRecord {
    pub place: PlaceId,
    pub structural_type: StructuralTypeId,
    pub multiplicity: terminal_psi::StructuralMultiplicity,
    pub access: terminal_psi::StructuralAccess,
    pub shape: ValueShape,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParameterFunctionAbiRecord {
    pub call_plan: CallPlan,
    pub parameters: Vec<target_vocabulary::ScalarAbiValue>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnitScalarParameterLocationRecord {
    Register(MachineRegister),
    IncomingStack { byte_offset: u32 },
    FrameSpill { byte_offset: u32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructuralSourceLocation {
    Stack {
        byte_offset: u32,
    },
    IncomingIndirectPointer {
        register: MachineRegister,
    },
    IncomingIndirectStackPointer {
        stack_byte_offset: u32, // Pointer's ABI offset, not payload copy or local home
        alignment: u16,
    },
    IncomingBorrowedPointer {
        location: calling_conventions::IndirectPointerLocation, // Original borrowed referent reached through incoming ABI pointer
    },
    /// An unchanged incoming pointer whose declared pointee has no by-value representation.
    IncomingOpaquePointer {
        location: calling_conventions::IndirectPointerLocation,
    },
}

impl StructuralSourceLocation {
    pub const fn stack_byte_offset(self) -> Option<u32> {
        match self {
            Self::Stack { byte_offset } => Some(byte_offset),
            Self::IncomingIndirectPointer { .. }
            | Self::IncomingIndirectStackPointer { .. }
            | Self::IncomingBorrowedPointer { .. }
            | Self::IncomingOpaquePointer { .. } => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnitScalarHomeRecord {
    pub defining_operation: OperationId,
    pub source_value: ValueId,
    pub scalar_type: ScalarType,
    pub shape: ValueShape,
    pub byte_offset: u32,
}

#[cfg(test)]
mod tests;
