// Tracks provider-backed byte allocations, descriptor windows, and
// resource-profile results in the Terminal Psi interpreter.
//
// `RuntimeProviderStorage` tracks active provider allocations, live
// `StructuralRuntimePlace` descriptor bindings `(allocation, offset, length)`,
// and verified `completed_profiles` so `AccessView` primitives can prove a
// profile came from the selected provider for the exact same binding.

// This module enforces interpreter-side layout geometry and resource-profile
// admission; it does not allocate OS memory or drive real hardware. Host
// embeddings supply raw bytes through `TerminalProviderBacking` (entry inputs
// or `TerminalProviderStorageResolver`), and we validate every borrowed view
// read and write against those admitted bounds.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::extents::Extent;
use crate::storage::runtime_rows::RuntimeRows;
use crate::storage_access::AdmittedResourceProfile;
use build_model::accounting::EvaluationStorageLease;

pub(crate) mod backing;
pub(crate) mod core_each;
pub(crate) mod core_resident;
#[path = "entry/entry.rs"]
pub(crate) mod entry;
#[path = "resident/field_access.rs"]
pub(crate) mod field_access;
#[path = "entry/initialization.rs"]
pub(crate) mod initialization;
#[path = "profiles/profile_values.rs"]
pub(crate) mod profile_values;
#[path = "profiles/profiles.rs"]
pub(crate) mod profiles;
#[path = "entry/supply.rs"]
pub(crate) mod supply;
#[path = "value_image/value_image.rs"]
pub(crate) mod value_image;
pub(crate) mod view;
#[path = "runs/windowed_sequence.rs"]
pub(crate) mod windowed_sequence;

use backing::ProviderBytes;
pub use backing::TerminalProviderBacking;
pub use entry::{
    TerminalProviderStorageInput, TerminalProviderStorageRejection, TerminalReturnedProviderStorage,
};
pub use supply::{
    TerminalProviderStorageRequest, TerminalProviderStorageResolver, TerminalProviderStorageSupply,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ProviderStorageBinding {
    pub(crate) allocation: arena::Handle<ProviderStorageSlot>,
    pub(crate) offset: u64, // Byte offset from `allocation.extent.base()`.
    pub(crate) length: u64, // Byte length of this descriptor's owned window.
}

#[derive(Debug, Default)]
pub(crate) enum ProviderStorageSlot {
    #[default]
    Empty,
    Live {
        allocation: ProviderByteAllocation,
        profile: AdmittedResourceProfile,
        _lease: Option<EvaluationStorageLease>,
    },
    CoreBacking {
        bytes: ProviderBytes,
    },
}

impl ProviderStorageSlot {
    pub(crate) fn bytes(&self) -> Option<&ProviderBytes> {
        match self {
            Self::Live { allocation, .. } => Some(allocation.bytes()),
            Self::CoreBacking { bytes } => Some(bytes),
            Self::Empty => None,
        }
    }

    pub(crate) fn bytes_mut(&mut self) -> Option<&mut ProviderBytes> {
        match self {
            Self::Live { allocation, .. } => Some(allocation.bytes_mut()),
            Self::CoreBacking { bytes } => Some(bytes),
            Self::Empty => None,
        }
    }
}

pub(crate) struct RuntimeProviderStorage {
    pub(crate) allocations: arena::Arena<ProviderStorageSlot>,
    pub(crate) descriptors:
        RuntimeRows<crate::boundary::values::StructuralRuntimePlace, ProviderStorageBinding>,
    pub(crate) completed_profiles: RuntimeRows<
        crate::boundary::values::StructuralRuntimePlace,
        profiles::CompletedResourceProfile,
    >,
}

impl RuntimeProviderStorage {
    #[inline]
    pub(crate) fn new_local(account: Option<&crate::storage::runtime_rows::LocalAccount>) -> Self {
        Self {
            allocations: Default::default(),
            descriptors: RuntimeRows::new_local(account),
            completed_profiles: RuntimeRows::new_local(account),
        }
    }

    pub(crate) fn binding_is_live(&self, binding: ProviderStorageBinding) -> bool {
        let ProviderStorageSlot::Live { allocation, .. } = self.allocations.get(binding.allocation)
        else {
            return false;
        };
        binding
            .offset
            .checked_add(binding.length)
            .is_some_and(|end| end <= allocation.extent.length())
    }

    pub(crate) fn live_binding_and_allocation(
        &self,
        binding: ProviderStorageBinding,
    ) -> Result<
        Option<(&ProviderByteAllocation, &AdmittedResourceProfile, u64)>,
        TerminalInterpretError,
    > {
        let ProviderStorageSlot::Live {
            allocation,
            profile,
            ..
        } = self.allocations.get(binding.allocation)
        else {
            return Ok(None);
        };
        if !binding
            .offset
            .checked_add(binding.length)
            .is_some_and(|end| end <= allocation.extent.length())
        {
            return Ok(None);
        }
        let base = allocation
            .extent
            .base()
            .checked_add(binding.offset)
            .ok_or(malformed())?;
        Ok(Some((allocation, profile, base)))
    }

    pub(crate) fn live_provider_allocation(
        &self,
        binding: &ProviderStorageBinding,
    ) -> Result<(&ProviderByteAllocation, &AdmittedResourceProfile, u64), TerminalInterpretError>
    {
        let ProviderStorageSlot::Live {
            allocation,
            profile,
            ..
        } = self.allocations.get(binding.allocation)
        else {
            return Err(malformed());
        };
        let base = allocation
            .extent
            .base()
            .checked_add(binding.offset)
            .ok_or(malformed())?;
        Ok((allocation, profile, base))
    }
}

pub(crate) fn validate_access_result_contract(
    result: &terminal_psi::StructuralOperationResult,
    declaration: &terminal_psi::BoundaryStructuralResultDeclaration,
    mismatch: Option<&'static str>,
) -> Result<(), TerminalInterpretError> {
    if result.structural_type != declaration.structural_type
        || result.multiplicity != declaration.multiplicity
        || result.qualifications != declaration.qualifications
        || result.projected_qualifications != declaration.projected_qualifications
    {
        return Err(match mismatch {
            Some(message) => TerminalInterpretError::ContentTransformationMismatch(message),
            None => malformed(),
        });
    }
    Ok(())
}

pub(crate) fn restrict_allocation_profile_for_access(
    allocation: &ProviderByteAllocation,
    profile: &AdmittedResourceProfile,
    binding: &ProviderStorageBinding,
) -> Result<access_admission::ValidatedResourceProfile, TerminalInterpretError> {
    let loan = allocation
        .extent
        .loan(binding.offset, binding.length)
        .map_err(|reason| TerminalInterpretError::AccessReference(reason.to_string().into()))?;
    profile
        .restrict_to_loan(&loan)
        .map_err(|reason| TerminalInterpretError::AccessReference(reason.to_string().into()))
}

impl TerminalExecution<'_> {
    pub(crate) fn require_fresh_access_result<'a>(
        &self,
        operation: &'a terminal_psi::Operation,
    ) -> Result<&'a terminal_psi::StructuralOperationResult, TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        if self.result_place_in_use(result.place)
            || !result.qualification_establishments.is_empty()
            || !self
                .loan_completions_for_operation(operation.id)?
                .is_empty()
        {
            return Err(malformed());
        }
        Ok(result)
    }
}

#[derive(Debug)]
pub(crate) struct ProviderByteAllocation {
    extent: Extent,
    bytes: ProviderBytes,
}

impl ProviderByteAllocation {
    pub(crate) fn extent(&self) -> &Extent {
        &self.extent
    }

    pub(crate) fn bytes(&self) -> &ProviderBytes {
        &self.bytes
    }

    pub(crate) fn bytes_mut(&mut self) -> &mut ProviderBytes {
        &mut self.bytes
    }
}
