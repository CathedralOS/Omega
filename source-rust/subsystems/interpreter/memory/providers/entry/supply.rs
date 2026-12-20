// Defines the dynamic provider-storage resolver interface and binds host-supplied extents on demand while rejecting overlapping allocations or live owners.

use super::backing::ProviderBytes;
use super::{
    ProviderByteAllocation, ProviderStorageBinding, ProviderStorageSlot, TerminalProviderBacking,
};
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::execution::TerminalExecution;
use crate::extents::Extent;
use crate::storage_access::AdmittedResourceProfile;
use crate::{TerminalEffectRejection, TerminalInterpretError};
use semantic_vocabulary::{BoundaryMachineId, MachineId};

pub struct TerminalProviderStorageRequest {
    pub(crate) base: u64,
    pub(crate) length: u64,
    pub(crate) boundary: BoundaryMachineId,
    pub(crate) provider: MachineId,
}

impl TerminalProviderStorageRequest {
    pub fn base(&self) -> u64 {
        self.base
    }
    pub fn length(&self) -> u64 {
        self.length
    }
    pub fn boundary(&self) -> BoundaryMachineId {
        self.boundary
    }
    pub fn provider(&self) -> MachineId {
        self.provider
    }
}

pub struct TerminalProviderStorageSupply {
    pub extent: Extent,
    pub profile: AdmittedResourceProfile,
    pub backing: TerminalProviderBacking,
}

pub trait TerminalProviderStorageResolver {
    fn resolve(
        &self,
        request: &TerminalProviderStorageRequest,
    ) -> Result<Option<TerminalProviderStorageSupply>, TerminalEffectRejection>;
}

impl TerminalExecution<'_> {
    pub(crate) fn bind_dynamic_provider_storage(
        &mut self,
        home: StructuralRuntimePlace,
        request: &TerminalProviderStorageRequest,
        supply: TerminalProviderStorageSupply,
    ) -> Result<ProviderStorageBinding, TerminalInterpretError> {
        let refusal = |reason| TerminalInterpretError::ContentTransformationMismatch(reason);
        let end = request
            .base
            .checked_add(request.length)
            .ok_or_else(|| refusal("provider storage request overflows its address space"))?;
        if supply.extent.provider_issuance().is_none()
            || request.base < supply.extent.base()
            || end > supply.extent.end()
            || usize::try_from(supply.extent.length()).ok()
                != Some(
                    supply
                        .backing
                        .lock()
                        .map_err(TerminalInterpretError::ResidentStorage)?
                        .len(),
                )
        {
            return Err(refusal(
                "dynamic provider storage differs from its actual allocation",
            ));
        }
        let offset = request.base - supply.extent.base();
        let loan = supply
            .extent
            .loan(offset, request.length)
            .map_err(|error| TerminalInterpretError::AccessReference(error.to_string()))?;
        supply
            .profile
            .restrict_to_loan(&loan)
            .map_err(|error| TerminalInterpretError::AccessReference(error.to_string()))?;

        // Reuse the existing allocation handle if the host returns the same
        // `TerminalProviderBacking` with unchanged extent and profile; reject
        // any distinct allocation whose address range overlaps in the same era.
        let mut existing_handle = None;
        for (handle, row) in self.provider_storage.allocations.iter() {
            let ProviderStorageSlot::Live {
                allocation,
                profile,
                ..
            } = row
            else {
                continue;
            };
            if let ProviderBytes::Host(backing) = &allocation.bytes
                && backing.same_allocation(&supply.backing)
            {
                if allocation.extent != supply.extent
                    || profile.receipt() != supply.profile.receipt()
                    || profile.profile() != supply.profile.profile()
                {
                    return Err(refusal(
                        "provider changed the admission of an existing allocation",
                    ));
                }
                existing_handle = Some(handle);
            } else if allocation.extent.address_space() == supply.extent.address_space()
                && allocation.extent.era() == supply.extent.era()
                && allocation.extent.base() < supply.extent.end()
                && supply.extent.base() < allocation.extent.end()
            {
                return Err(refusal(
                    "different provider allocations overlap in one address space",
                ));
            }
        }
        if let Some(allocation) = existing_handle {
            let request_end = offset
                .checked_add(request.length)
                .ok_or_else(|| refusal("dynamic provider grant overflows its allocation"))?;
            for (other, binding) in self.provider_storage.descriptors.iter() {
                if binding.allocation == allocation
                    && *other != home
                    && binding.offset < request_end
                    && binding
                        .offset
                        .checked_add(binding.length)
                        .is_none_or(|binding_end| offset < binding_end)
                    && self.is_live_provider_descriptor(other, binding)
                {
                    return Err(refusal(
                        "dynamic provider grant overlaps another live owner",
                    ));
                }
            }
        }
        let lease = self
            .account
            .as_ref()
            .filter(|_| existing_handle.is_none())
            .map(|account| account.reserve_storage(1, 0))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        let binding = self.provider_storage.descriptors.insert_vacant(
            home,
            ProviderStorageBinding {
                allocation: existing_handle.unwrap_or_default(),
                offset,
                length: request.length,
                resident: arena::Handle::default(),
            },
        )?;
        if existing_handle.is_none() {
            binding.allocation =
                self.provider_storage
                    .allocations
                    .insert(ProviderStorageSlot::Live {
                        allocation: ProviderByteAllocation {
                            extent: supply.extent,
                            bytes: ProviderBytes::Host(supply.backing),
                        },
                        profile: supply.profile,
                        _lease: lease,
                    });
        }
        Ok(*binding)
    }
}
