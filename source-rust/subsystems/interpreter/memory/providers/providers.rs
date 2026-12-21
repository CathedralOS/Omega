// Tracks provider-backed byte allocations, resident value/run custody,
// descriptor windows, and resource-profile results in the Terminal Psi
// interpreter.
//
// `RuntimeProviderStorage` splits state across two generational arenas and two
// lease-accounted tables: `allocations` holds each `ProviderByteAllocation`
// paired with its `AdmittedResourceProfile`; `residents` holds the live
// `StagedOwnedValue` cells (or immutable plain-element sequences) currently
// occupying an initialized window; `descriptors` maps each live
// `StructuralRuntimePlace` to a `ProviderStorageBinding` `(allocation, offset,
// length, resident)`; and `completed_profiles` records verified profile-supply
// calls so lifecycle primitives can prove a profile came from the selected
// provider for the exact same binding. A vacant binding uses
// `arena::Handle::default()` for `resident`. When occupied, the
// `ResidentStorageSlot` stores a back-pointer `window` equal to the binding
// with `resident` cleared, so `binding_is_live` and
// `live_binding_and_allocation` can reject stale handles, out-of-bounds
// windows, or mismatched residents in O(1).

// This module enforces interpreter-side custody, layout geometry, and
// resource-profile admission; it does not allocate OS memory or drive real
// hardware. Host embeddings supply raw bytes through `TerminalProviderBacking`
// (entry inputs or `TerminalProviderStorageResolver`), and we validate every
// read, write, relocation, and extraction against those admitted bounds.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::extents::Extent;
use crate::storage::record::owned_value::StagedOwnedValue;
use crate::storage::runtime_rows::RuntimeRows;
use crate::storage_access::AdmittedResourceProfile;
use access_admission::InitializationResourceCompatibility;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use terminal_psi::TerminalAccessLifecyclePlan;

pub(crate) mod backing;
pub(crate) mod core_each;
pub(crate) mod core_resident;
#[path = "runs/empty_run.rs"]
pub(crate) mod empty_run;
#[path = "entry/entry.rs"]
pub(crate) mod entry;
#[path = "resident/extraction.rs"]
pub(crate) mod extraction;
#[path = "resident/field_access.rs"]
pub(crate) mod field_access;
#[path = "entry/initialization.rs"]
pub(crate) mod initialization;
pub(crate) mod lifecycle;
#[path = "profiles/profile_values.rs"]
pub(crate) mod profile_values;
#[path = "profiles/profiles.rs"]
pub(crate) mod profiles;
#[path = "runs/relocation.rs"]
pub(crate) mod relocation;
#[path = "resident/resident_fields.rs"]
pub(crate) mod resident_fields;
#[path = "resident/structural_custody.rs"]
pub(crate) mod structural_custody;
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
    pub(crate) resident: arena::Handle<ResidentStorageSlot>, // `Handle::default()` when the window is vacant.
}

#[derive(Default)]
pub(crate) enum ResidentStorageSlot {
    #[default]
    Empty,
    Live {
        window: ProviderStorageBinding, // Matches the owning descriptor's binding with `resident = Handle::default()`.
        initialized_by: semantic_vocabulary::BoundaryMachineId,
        cells: windowed_sequence::ResidentCellSequence,
        compatibility: access_admission::InitializationResourceCompatibility,
        _lease: Option<EvaluationStorageLease>, // Held for the lifetime of the resident slot; drop releases its cell.
    },
    PlainElements {
        window: ProviderStorageBinding, // Matches the owning descriptor's binding with `resident = Handle::default()`.
        elements: windowed_sequence::PlainElementSequence,
    },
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
    pub(crate) residents: arena::Arena<ResidentStorageSlot>,
    pub(crate) descriptors:
        RuntimeRows<crate::boundary::values::StructuralRuntimePlace, ProviderStorageBinding>,
    pub(crate) completed_profiles: RuntimeRows<
        crate::boundary::values::StructuralRuntimePlace,
        profiles::CompletedResourceProfile,
    >,
}

impl RuntimeProviderStorage {
    pub(crate) fn new(account: Option<&EvaluationInvocationAccount>) -> Self {
        Self {
            allocations: Default::default(),
            residents: Default::default(),
            descriptors: RuntimeRows::new(account),
            completed_profiles: RuntimeRows::new(account),
        }
    }

    pub(crate) fn binding_is_live(&self, binding: ProviderStorageBinding) -> bool {
        let ProviderStorageSlot::Live { allocation, .. } = self.allocations.get(binding.allocation)
        else {
            return false;
        };
        if binding
            .offset
            .checked_add(binding.length)
            .is_none_or(|end| end > allocation.extent.length())
        {
            return false;
        }
        if binding.resident != arena::Handle::default() {
            let (ResidentStorageSlot::Live { window, .. }
            | ResidentStorageSlot::PlainElements { window, .. }) =
                self.residents.get(binding.resident)
            else {
                return false;
            };
            if *window
                != (ProviderStorageBinding {
                    resident: arena::Handle::default(),
                    ..binding
                })
            {
                return false;
            }
        }
        true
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
        if binding
            .offset
            .checked_add(binding.length)
            .is_none_or(|end| end > allocation.extent.length())
        {
            return Ok(None);
        }
        if binding.resident != arena::Handle::default() {
            let (ResidentStorageSlot::Live { window, .. }
            | ResidentStorageSlot::PlainElements { window, .. }) =
                self.residents.get(binding.resident)
            else {
                return Ok(None);
            };
            if *window
                != (ProviderStorageBinding {
                    resident: arena::Handle::default(),
                    ..binding
                })
            {
                return Ok(None);
            }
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

pub(crate) fn validate_resident_plan_matches(
    initialized: &TerminalAccessLifecyclePlan,
    plan: &TerminalAccessLifecyclePlan,
    mismatch: &'static str,
) -> Result<(), TerminalInterpretError> {
    if initialized.schema != plan.schema
        || initialized.schema_identity != plan.schema_identity
        || initialized.policy_identity != plan.policy_identity
        || initialized.policy_plan_machine_identity != plan.policy_plan_machine_identity
        || !initialized.storage.same_custody(&plan.storage)
        || initialized.placement != plan.placement
        || initialized.image_fields != plan.image_fields
    {
        return Err(TerminalInterpretError::ContentTransformationMismatch(
            mismatch,
        ));
    }
    Ok(())
}

pub(crate) fn restrict_allocation_profile(
    allocation: &ProviderByteAllocation,
    profile: &AdmittedResourceProfile,
    binding: &ProviderStorageBinding,
    boundary: semantic_vocabulary::BoundaryMachineId,
    loan_context: &str,
) -> Result<access_admission::ValidatedResourceProfile, TerminalInterpretError> {
    let loan = allocation
        .extent
        .loan(binding.offset, binding.length)
        .map_err(|diagnostic| TerminalInterpretError::ResourceProfile {
            boundary,
            diagnostic: access_vocabulary::AccessPlanDiagnostic(format!(
                "{loan_context}: {diagnostic}"
            )),
        })?;
    profile
        .restrict_to_loan(&loan)
        .map_err(|diagnostic| TerminalInterpretError::ResourceProfile {
            boundary,
            diagnostic,
        })
}

pub(crate) fn restrict_allocation_profile_for_access(
    allocation: &ProviderByteAllocation,
    profile: &AdmittedResourceProfile,
    binding: &ProviderStorageBinding,
) -> Result<access_admission::ValidatedResourceProfile, TerminalInterpretError> {
    let loan = allocation
        .extent
        .loan(binding.offset, binding.length)
        .map_err(|reason| TerminalInterpretError::AccessReference(reason.to_string()))?;
    profile
        .restrict_to_loan(&loan)
        .map_err(|reason| TerminalInterpretError::AccessReference(reason.to_string()))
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

    pub(crate) fn bind_expected_access_claims(
        &self,
        result: &terminal_psi::StructuralOperationResult,
        expected: &mut crate::SortedIdSet<Vec<terminal_psi::StructuralPathSegment>>,
        selected: &impl Fn(
            &terminal_psi::StructuralAffineDiscard,
        ) -> Option<semantic_vocabulary::StructuralCaseId>,
        mut bind: impl FnMut(
            &terminal_psi::StructuralResultClaimBinding,
        ) -> Result<(), TerminalInterpretError>,
    ) -> Result<(), TerminalInterpretError> {
        for binding in &result.claims {
            if !self.constructor_claim_is_active(result, &binding.path, selected)? {
                continue;
            }
            if !expected.remove(&binding.path) {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            bind(binding)?;
        }
        if !expected.is_empty() {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        Ok(())
    }

    pub(crate) fn live_run_custody(
        &self,
        resident: arena::Handle<ResidentStorageSlot>,
    ) -> Result<
        (
            &TerminalAccessLifecyclePlan,
            &windowed_sequence::ResidentCellSequence,
            &InitializationResourceCompatibility,
        ),
        TerminalInterpretError,
    > {
        let ResidentStorageSlot::Live {
            initialized_by,
            cells,
            compatibility,
            ..
        } = self.provider_storage.residents.get(resident)
        else {
            return Err(malformed());
        };
        let initialized = self
            .program
            .access_lifecycle_plans()
            .iter()
            .find(|plan| plan.boundary == *initialized_by)
            .ok_or(malformed())?;
        Ok((initialized, cells, compatibility))
    }

    pub(crate) fn live_resident_custody(
        &self,
        resident: arena::Handle<ResidentStorageSlot>,
    ) -> Result<
        (
            &TerminalAccessLifecyclePlan,
            &StagedOwnedValue,
            &InitializationResourceCompatibility,
        ),
        TerminalInterpretError,
    > {
        let (initialized, cells, compatibility) = self.live_run_custody(resident)?;
        let Some(custody) = cells.single() else {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "single-cell resident operation requires a run of length 1",
            ));
        };
        Ok((initialized, custody, compatibility))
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
