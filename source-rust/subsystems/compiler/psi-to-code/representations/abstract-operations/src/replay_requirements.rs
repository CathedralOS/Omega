// We classify whether an operation sequence contains structural, atomic,
// privilege, or owned-cleanup obligations that require graph storage replay.

use crate::{AbstractOperation, AbstractStructuralCallResult};

pub fn requires_graph_storage_replay<'a>(
    operations: impl IntoIterator<Item = &'a AbstractOperation>,
) -> bool {
    operations.into_iter().any(|operation| {
        if operation.cleanup_rosters().any(|(_, actions)| {
            actions.iter().any(|action| {
                matches!(
                    action,
                    terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                )
            })
        }) {
            return true;
        }
        if let AbstractOperation::CallStructural {
            structural_arguments,
            result: AbstractStructuralCallResult::Unit | AbstractStructuralCallResult::Scalar(_),
            ..
        } = operation
            && structural_arguments
                .iter()
                .any(|argument| argument.access == terminal_psi::StructuralAccess::Owned)
        {
            return true;
        }
        matches!(
            operation,
            AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::PrivilegeExit { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | crate::establish_record_or_case_pattern!(..)
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::CallStructural {
                    result: AbstractStructuralCallResult::Structural { .. },
                    ..
                }
                | AbstractOperation::ReturnStructural { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | crate::byte_len_or_field_read_pattern!(..)
                | crate::byte_sequence_store_pair_pattern!(..)
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | crate::move_or_store_structural_field_pattern!()
        )
    })
}
