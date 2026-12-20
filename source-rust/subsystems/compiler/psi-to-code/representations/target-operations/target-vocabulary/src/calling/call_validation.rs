// Call-shape, access-binding, and ownership-origin validation for `LegalizedScalarCall`.

use crate::{LegalizedScalarArgument, LegalizedScalarCall, NativeCallOrigin};
use calling_conventions::{EntryControl, ValueLocation, ValuePlacement, ValueShape};
use operation_evidence::provenance::OwnershipEvent;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LegalizedCallSourceError {
    ProviderIdentityMismatch,
    ArgumentSignatureMismatch,
    CompletionEvidenceMismatch,
    OwnershipMismatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LegalizedScalarCallShapeError {
    ArgumentCount,
    ArgumentPlacement { argument: usize },
    Result,
    CallControl,
    AccessBinding { binding: usize },
}

impl LegalizedScalarCall {
    /// Only a direct machine can receive the private x64 ABI. Selection
    /// checks the target bank, and stage 02 compares the plan with the callee.
    pub fn stored_plan_placements(&self, caller: calling_conventions::CallingPolicy) -> Option<()> {
        use calling_conventions::CallingPolicy::{MicrosoftX64, SystemVAMD64};
        let bridge = match (caller, self.call_plan.policy) {
            (MicrosoftX64, SystemVAMD64) => self.target.machine().is_some(),
            (SystemVAMD64, MicrosoftX64) => true,
            _ => false,
        };
        ((self.call_plan.policy == caller || bridge)
            && self.arguments.len() == self.call_plan.parameters.len()
            && self
                .arguments
                .iter()
                .zip(&self.call_plan.parameters)
                .all(|(argument, placement)| argument.placement() == placement)
            && self.result_placement == self.call_plan.result)
            .then_some(())
    }

    pub fn validate_source(
        &self,
        ownership: &[OwnershipEvent],
    ) -> Result<(), LegalizedCallSourceError> {
        validate_call_source(self, ownership)
    }

    pub fn validate_shape(&self) -> Result<(), LegalizedScalarCallShapeError> {
        self.validate_invocation_shape(false)
    }

    pub fn validate_no_normal_shape(&self) -> Result<(), LegalizedScalarCallShapeError> {
        self.validate_invocation_shape(true)
    }

    fn validate_invocation_shape(
        &self,
        no_normal: bool,
    ) -> Result<(), LegalizedScalarCallShapeError> {
        use LegalizedScalarCallShapeError as Error;
        if self.call_plan.entry_control != EntryControl::CallReturn
            || !self.call_plan.callback_materializations.is_empty()
        {
            return Err(Error::CallControl);
        }
        if self.arguments.len() != self.call_plan.parameters.len() {
            return Err(Error::ArgumentCount);
        }
        for (index, (argument, placement)) in self
            .arguments
            .iter()
            .zip(&self.call_plan.parameters)
            .enumerate()
        {
            if argument.placement() != placement
                || matches!(argument, LegalizedScalarArgument::Scalar { source, .. }
                    if (!direct_scalar_placement(placement) && !wide_scalar_argument_placement(placement))
                        || ValueShape::for_internal_scalar(source.scalar_type) != Some(placement.shape))
            {
                return Err(Error::ArgumentPlacement { argument: index });
            }
        }
        if !self.access_bindings.is_empty() {
            let mut structural = self.arguments.iter().filter_map(|argument| match argument {
                crate::LegalizedScalarArgument::Structural { target, .. } => Some(target),
                _ => None,
            });
            let mut previous = None;
            let mut next_position = 0usize;
            for (index, binding) in self.access_bindings.iter().enumerate() {
                if previous.is_some_and(|previous| previous >= binding.argument_index) {
                    return Err(Error::AccessBinding { binding: index });
                }
                let position = usize::try_from(binding.argument_index)
                    .map_err(|_| Error::AccessBinding { binding: index })?;
                let Some(argument) = structural.nth(position - next_position) else {
                    return Err(Error::AccessBinding { binding: index });
                };
                next_position = position + 1;
                if binding.argument_index != binding.input.runtime_position
                    || self.target != crate::NativeCallTarget::Machine(binding.input.machine)
                    || argument.access != binding.input.access
                    || argument.access == terminal_psi::StructuralAccess::Owned
                    || match &binding.association {
                        crate::TargetAccessCallAssociation::Captured { carrier, .. } => {
                            *carrier != argument.structural_type
                        }
                        crate::TargetAccessCallAssociation::CallerFormal(input) => {
                            input.carrier_identity != binding.input.carrier_identity
                                || input.view_identity != binding.input.view_identity
                                || input.policy_identity != binding.input.policy_identity
                                || input.policy_plan_machine_identity
                                    != binding.input.policy_plan_machine_identity
                                || input.schema_identity != binding.input.schema_identity
                                || input.placement_commitment != binding.input.placement_commitment
                                || !binding.input.access.admits(input.access)
                        }
                    }
                {
                    return Err(Error::AccessBinding { binding: index });
                }
                previous = Some(binding.argument_index);
            }
        }
        if self.result_placement != self.call_plan.result
            || self.result_placement.as_ref().is_some_and(|placement| {
                if no_normal {
                    !direct_scalar_register(placement)
                        && !direct_aggregate_registers(placement)
                        && !indirect_aggregate_result(placement)
                } else if self.structural_result.is_some() {
                    !direct_aggregate_registers(placement) && !indirect_aggregate_result(placement)
                } else if placement.shape.byte_size > 8 {
                    !wide_scalar_result_placement(placement)
                } else {
                    !direct_scalar_register(placement)
                }
            })
            || self.structural_result.is_some() && self.result_placement.is_none()
            || self.structural_result.is_none() && !self.descriptor_origins.is_empty()
            || no_normal && self.structural_result.is_some()
        {
            return Err(Error::Result);
        }
        Ok(())
    }
}

fn validate_call_source(
    call: &LegalizedScalarCall,
    ownership: &[OwnershipEvent],
) -> Result<(), LegalizedCallSourceError> {
    match &call.source {
        NativeCallOrigin::ProgramEntry {
            entry,
            source_signature,
            completion_claim_sources: claim_sources,
            completion_receipts: receipts,
            ..
        } => {
            if call.target.machine() != Some(*entry) || *source_signature == [0; 32] {
                return Err(LegalizedCallSourceError::ProviderIdentityMismatch);
            }
            validate_completion(call, ownership, claim_sources, receipts)
        }
        NativeCallOrigin::Authored => match ownership {
            [] if call.claim_transfers.is_empty() => Ok(()),
            [OwnershipEvent::ClaimTransfer(claims)]
                if claims.len() == call.claim_transfers.len()
                    && claims
                        .iter()
                        .zip(&call.claim_transfers)
                        .all(|(claim, transfer)| *claim == transfer.claim) =>
            {
                Ok(())
            }
            _ => Err(LegalizedCallSourceError::OwnershipMismatch),
        },
        NativeCallOrigin::InstalledProvider {
            boundary,
            provider,
            completion_claim_sources: claim_sources,
            completion_receipts: receipts,
        } => {
            if provider.boundary != *boundary || call.target.machine() != Some(provider.candidate) {
                return Err(LegalizedCallSourceError::ProviderIdentityMismatch);
            }
            let first_structural = call
                .arguments
                .iter()
                .position(|argument| !matches!(argument, LegalizedScalarArgument::Scalar { .. }))
                .unwrap_or(call.arguments.len());
            let trailing = &call.arguments[first_structural..];
            if trailing.len() != provider.signature.parameters.len()
                || trailing.iter().zip(&provider.signature.parameters).any(
                    |(argument, parameter)| match argument {
                        LegalizedScalarArgument::Structural {
                            semantic, target, ..
                        } => {
                            semantic.access != parameter.access
                                || target.place != semantic.place
                                || target.path != semantic.path
                                || target.access != parameter.access
                                || target.structural_type != parameter.structural_type
                        }
                        LegalizedScalarArgument::Scalar { .. } => true,
                    },
                )
            {
                return Err(LegalizedCallSourceError::ArgumentSignatureMismatch);
            }
            validate_completion(call, ownership, claim_sources, receipts)
        }
    }
}

// Avoid heap allocation on small (<= 8) or already strictly sorted claim lists before falling back
// to sorting a temporary copy.
fn source_claims_unique(
    claim_sources: &[operation_evidence::completion_claims::CompletionClaimSource],
) -> bool {
    if claim_sources.len() <= 1 {
        return true;
    }
    if claim_sources.len() <= 8 {
        for i in 0..claim_sources.len() {
            let claim = claim_sources[i].claim;
            if claim_sources[i + 1..]
                .iter()
                .any(|other| other.claim == claim)
            {
                return false;
            }
        }
        return true;
    }
    if claim_sources
        .windows(2)
        .all(|pair| pair[0].claim < pair[1].claim)
    {
        return true;
    }
    let mut claims = Vec::with_capacity(claim_sources.len());
    claims.extend(claim_sources.iter().map(|source| source.claim));
    claims.sort_unstable();
    claims.windows(2).all(|pair| pair[0] != pair[1])
}

fn validate_completion(
    call: &LegalizedScalarCall,
    ownership: &[OwnershipEvent],
    claim_sources: &[operation_evidence::completion_claims::CompletionClaimSource],
    receipts: &[terminal_psi::CompletionReceipt],
) -> Result<(), LegalizedCallSourceError> {
    let structural_count = call
        .arguments
        .iter()
        .filter(|argument| matches!(argument, LegalizedScalarArgument::Structural { .. }))
        .count();
    let transfers_match = receipts.len() == call.claim_transfers.len()
        && receipts
            .iter()
            .zip(&call.claim_transfers)
            .all(|(receipt, transfer)| {
                receipt.claim == transfer.claim
                    && receipt.argument_index == transfer.argument_index
                    && receipt.path == transfer.path
            });
    if !source_claims_unique(claim_sources)
        || !transfers_match
        || receipts.windows(2).any(|pair| pair[0] >= pair[1])
        || receipts
            .iter()
            .any(|receipt| receipt.argument_index as usize >= structural_count)
    {
        return Err(LegalizedCallSourceError::CompletionEvidenceMismatch);
    }
    match ownership {
        [] if receipts.is_empty() => Ok(()),
        [OwnershipEvent::ClaimCompletion(completed)] if completed.as_slice() == receipts => Ok(()),
        _ => Err(LegalizedCallSourceError::OwnershipMismatch),
    }
}

fn direct_aggregate_registers(placement: &ValuePlacement) -> bool {
    if placement.shape == ValueShape::integer(0, 1) && placement.locations.is_empty() {
        return true;
    }
    if placement.shape.class == calling_conventions::ValueClass::Vector128 {
        return placement.shape.byte_size == 16
            && matches!(
                placement.locations.as_slice(),
                [ValueLocation::Register {
                    value_byte_offset: 0,
                    byte_size: 16,
                    ..
                }]
            );
    }
    if !placement.shape.class.is_integer()
        || placement.shape.byte_size == 0
        || placement.shape.byte_size > 16
        || placement.locations.is_empty()
        || placement.locations.len() > 2
    {
        return false;
    }
    let mut offset = 0;
    let mut first_register = None;
    for location in &placement.locations {
        let ValueLocation::Register {
            register,
            value_byte_offset,
            byte_size,
        } = location
        else {
            return false;
        };
        if *value_byte_offset != offset
            || *byte_size == 0
            || *byte_size > 8
            || first_register == Some(*register)
        {
            return false;
        }
        let Some(end) = offset.checked_add(*byte_size) else {
            return false;
        };
        offset = end;
        first_register = Some(*register);
    }
    offset == placement.shape.byte_size
}

fn direct_scalar_placement(placement: &ValuePlacement) -> bool {
    let width = placement.shape.byte_size;
    matches!(width, 1 | 2 | 4 | 8)
        && (placement.shape == ValueShape::integer(width, width as u16)
            || matches!(width, 4 | 8) && placement.shape == ValueShape::float(width as u16))
        && (matches!(
            placement.locations.as_slice(),
            [ValueLocation::Register {
                value_byte_offset: 0,
                byte_size,
                ..
            }] if *byte_size == width
        ) || matches!(placement.locations.as_slice(),
            [ValueLocation::Stack { stack_byte_offset, value_byte_offset: 0, byte_size, alignment }]
                if *byte_size == width
                    && *alignment >= placement.shape.alignment && alignment.is_power_of_two()
                    && stack_byte_offset.is_multiple_of(u32::from(*alignment))))
}

fn direct_scalar_register(placement: &ValuePlacement) -> bool {
    let width = placement.shape.byte_size;
    matches!(width, 1 | 2 | 4 | 8)
        && (placement.shape == ValueShape::integer(width, width as u16)
            || matches!(width, 4 | 8) && placement.shape == ValueShape::float(width as u16))
        && matches!(
            placement.locations.as_slice(),
            [ValueLocation::Register {
                value_byte_offset: 0,
                byte_size,
                ..
            }] if *byte_size == width
        )
}

fn wide_scalar_argument_placement(placement: &ValuePlacement) -> bool {
    let width = placement.shape.byte_size;
    if width <= 8 || !width.is_multiple_of(8) || placement.shape != ValueShape::integer(width, 8) {
        return false;
    }
    if matches!(
        placement.locations.as_slice(),
        [ValueLocation::Indirect {
            byte_size,
            alignment,
            ..
        }] if *byte_size == width && *alignment == 8
    ) {
        return true;
    }
    if placement.locations.is_empty() {
        return false;
    }
    let mut offset = 0u32;
    for location in &placement.locations {
        match location {
            ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } => {
                if *value_byte_offset != offset || *byte_size == 0 || *byte_size > 8 {
                    return false;
                }
                let Some(end) = offset.checked_add(*byte_size) else {
                    return false;
                };
                offset = end;
            }
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset,
                byte_size,
                alignment,
            } => {
                if *value_byte_offset != offset
                    || *byte_size == 0
                    || !byte_size.is_multiple_of(8)
                    || *alignment < 8
                    || !alignment.is_power_of_two()
                    || !stack_byte_offset.is_multiple_of(u32::from(*alignment))
                {
                    return false;
                }
                let Some(end) = offset.checked_add(*byte_size) else {
                    return false;
                };
                offset = end;
            }
            ValueLocation::Indirect { .. } => return false,
        }
    }
    offset == width
}

fn wide_scalar_result_placement(placement: &ValuePlacement) -> bool {
    let width = placement.shape.byte_size;
    width > 8
        && width.is_multiple_of(8)
        && placement.shape == ValueShape::integer(width, 8)
        && (direct_aggregate_registers(placement) || indirect_aggregate_result(placement))
}

fn indirect_aggregate_result(placement: &ValuePlacement) -> bool {
    placement.shape.class.is_integer()
        && placement.shape.byte_size > 0
        && placement.shape.alignment.is_power_of_two()
        && matches!(placement.locations.as_slice(), [ValueLocation::Indirect {
            pointer: calling_conventions::IndirectPointerLocation::Register(_),
            copy_stack_byte_offset: None, byte_size, alignment,
        }] if *byte_size == placement.shape.byte_size && *alignment == placement.shape.alignment)
}

#[cfg(test)]
mod tests;
