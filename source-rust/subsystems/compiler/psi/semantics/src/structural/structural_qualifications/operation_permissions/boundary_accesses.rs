//! Bound the reads and writes of an open call using its public interface.
use super::*;
use crate::descriptor_results::{DescriptorInvocationTarget, ProviderWriteEffect};

pub(super) struct BoundaryAccess {
    pub(super) operation: AccessOperation,
    pub(super) query: DescriptorContentsQuery,
    pub(super) bytes: Option<ByteSequenceAccess>,
}

impl Permissions<'_> {
    /// A closed provider can reach its numeric cells and byte views through
    /// their declared access modes. Replay each displayed argument
    /// against its actual backing and the caller's active permissions.
    pub(super) fn closed_argument_accesses(
        &self,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
    ) -> Option<Vec<BoundaryAccess>> {
        let OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return None;
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id)
            || !arguments.is_empty()
            || !completion_receipts.is_empty()
        {
            return None;
        }
        let DescriptorInvocationTarget::Provider {
            effects,
            invalidates_contents: false,
            write_effect,
            ..
        } = &call.target
        else {
            return None;
        };
        if !effects.is_empty()
            || (structural_arguments.is_empty() && *write_effect != ProviderWriteEffect::None)
        {
            return None;
        }
        let header = self.module.boundary_machine(*boundary)?;
        let declaration = header.declaration.as_ref()?;
        if declaration.execution != terminal_psi::CheckedBoundaryExecution::Provider
            || declaration.source.published_may_block
            || declaration.source.published_may_suspend
            || header.attachment.is_some()
            || !header.scalar_parameters.is_empty()
            || !header.published_service_ceiling.is_empty()
            || !header.fixed_service_reach.is_empty()
            || header.service_reach_is_installation_bound
            || !header.published_synchronous_entries.is_empty()
            || !header.content_guarantees.is_empty()
            || !header.requires.is_empty()
            || !header.membership_requires.is_empty()
            || !header.scalar_domain_requirements.is_empty()
            || !header.reference_outputs.is_empty()
            || !header.result_reference_regions.is_empty()
            || !header.program_local_root_introductions.is_empty()
            || !matches!(
                header.result,
                terminal_psi::BoundaryMachineResult::Unit
                    | terminal_psi::BoundaryMachineResult::Scalar(_)
            )
            || header.structural_parameters.len() != structural_arguments.len()
            || structural_arguments.len() != call.argument_contents.len()
        {
            return None;
        }
        let mut accesses = Vec::new();
        for ((formal, actual), query) in header
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .zip(&call.argument_contents)
        {
            if formal.access != actual.access
                || !formal.is_unqualified_root()
                || !formal.additional_input_qualifications.is_empty()
                || type_has_governed_scalar(self.module, formal.structural_type)
            {
                return None;
            }
            let shape = &self.module.structural_type(formal.structural_type)?.shape;
            // A byte-view operand is a descriptor. Its data access must also
            // follow the loan back to the storage that produced this view.
            let (shared_can_write, bytes) = match shape {
                StructuralTypeShape::AtomicCell(_) => (true, None),
                StructuralTypeShape::PrimitiveScalar(scalar)
                    if !matches!(scalar, semantic_vocabulary::ScalarType::Callable(_)) =>
                {
                    (false, None)
                }
                StructuralTypeShape::ByteSequence(carrier) if carrier.is_borrowed() => (
                    crate::shared_mutation(
                        self.module.types.structural_types.iter(),
                        formal.structural_type,
                        &[],
                    ) != crate::SharedMutation::None,
                    Some(ByteSequenceAccess::Bytes),
                ),
                _ => return None,
            };
            use terminal_psi::StructuralAccess;
            let access = match formal.access {
                StructuralAccess::SharedBorrow if !shared_can_write => AccessOperation::Read,
                StructuralAccess::WriteOnlyBorrow => AccessOperation::Write,
                _ => AccessOperation::CompoundMutation,
            };
            accesses.push(BoundaryAccess {
                operation: access,
                query: query.clone()?,
                bytes,
            });
        }
        Some(accesses)
    }
}
