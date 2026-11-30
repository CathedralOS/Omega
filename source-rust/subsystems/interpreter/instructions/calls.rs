/*
    Machine and component call preparation, argument staging, saved caller
    frames, and checked-provider boundary calls for the Terminal Psi engine.

    We prepare scalar, structural, and component arguments, reserve and capture
    suspended caller frames, and restore caller state upon callee completion.
*/

pub(crate) mod arguments;
pub(crate) mod boundary_calls;
pub(crate) mod component_calls;
pub(crate) mod component_contents;
pub(crate) mod component_empty_arguments;
pub(crate) mod component_scalar_arguments;
mod execution;
#[cfg(test)]
mod finite_family_tests;
pub(crate) mod frames;
#[cfg(test)]
mod port_output_tests;

pub(crate) mod component_arguments {
    mod execution;
    pub(crate) use execution::ComponentCallScope;

    use crate::engine::custody::validate_boundary_requirements;
    use std::collections::{BTreeMap, BTreeSet};

    use semantic_vocabulary::{BlockId, ClaimId, MachineId, PlaceId};
    use terminal_psi::{
        BoundaryMachineDeclaration, CompletionReceipt, StructuralAccess, StructuralAffineDiscard,
        StructuralArgument, StructuralMultiplicity,
    };

    use super::component_empty_arguments::{SharedEmptyArgument, empty_record};
    use super::component_scalar_arguments::LentScalarArgument;
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
    use crate::embedding::program::TerminalProgram;
    use crate::engine::execution::TerminalExecution;
    use crate::storage::byte_sequences::{ByteSequenceView, binding::ByteSequenceBinding};

    pub(crate) struct PreparedComponentArguments {
        pub(crate) custody: ComponentInputCustody,
        pub(crate) remaining_affine: BTreeSet<StructuralAffineDiscard>,
        pub(crate) remaining_claims: BTreeMap<ClaimId, crate::engine::execution::LiveClaim>,
        pub(crate) retired_sources: Vec<PlaceId>,
        pub(crate) borrowed_mutations: Vec<StructuralRuntimePlace>,
    }

    pub(crate) struct ComponentInputCustody {
        pub(crate) source: Option<crate::boundary::effects::byte_buffers::BoundaryArguments>,
        pub(crate) values: Vec<TerminalStructuralValue>,
        pub(crate) contents: Vec<crate::TerminalStructuralContents>,
        byte_arguments: BTreeMap<usize, ComponentByteInput>,
        opaque_arguments: Vec<usize>,
        scalar_arguments: Vec<LentScalarArgument>,
        empty_arguments: Vec<SharedEmptyArgument>,
        _scalar_scope: Option<crate::storage::scalar_storage::ScalarLoanScope>,
    }

    enum ComponentByteInput {
        Shared(ByteSequenceView),
        Mutable(crate::component_byte_loans::ComponentByteArray),
    }
}

pub(crate) use component_arguments::{ComponentCallScope, ComponentInputCustody};

use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::effects::{TerminalEffect, TerminalEffectHandler, TerminalEffectRejection};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::TerminalExecutionStatus;
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::custody::{
    bind_active_structural_arguments, bind_arguments, bind_boundary_arguments, complete_claims,
    remove_affine_root, validate_boundary_requirements,
};
use crate::engine::execution::{
    OperationFlow, SuspendedCall, SuspendedCallResult, TerminalExecution, dispatched_operation,
    operation_kind,
};
use crate::storage::runtime_rows::RuntimeRows;
use std::collections::{BTreeMap, BTreeSet};
use terminal_psi::{
    ClaimTransfer, OperationKind, StructuralAccess, StructuralMultiplicity, TerminalMachineResult,
};

pub(crate) struct PendingBoundaryCall {
    pub(crate) site: crate::boundary::results::TerminalEffectWait,
    pub(crate) park: Option<crate::suspension::ParkOccurrence>,
    arguments: crate::boundary::effects::byte_buffers::BoundaryArguments,
    remaining_claims: BTreeMap<semantic_vocabulary::ClaimId, crate::engine::execution::LiveClaim>,
    effect: TerminalEffect,
}

impl PendingBoundaryCall {
    /// The request the provider was polled with while the guest waited.
    pub(crate) const fn effect(&self) -> &TerminalEffect {
        &self.effect
    }
}
