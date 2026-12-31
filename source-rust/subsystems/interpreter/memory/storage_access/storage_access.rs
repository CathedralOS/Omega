// Binds physical `ResourceProfile`s to admitted live extents and loans, and
// re-exports field-level `AccessAuthorization`.
//
// `ResourceProfileGrant` snapshots the complete identity and authority of an
// admitted `Extent` (or, in tests, an `ExtentLoan`): base, length, address
// space, provenance, mapping era, sealed root origin, lineage root, required
// rights, and permitted boundary reach. Calling `admit` validates the supplied
// `ResourceProfile` against the extent's byte length and permitted reach,
// consuming the grant on success or returning it intact inside
// `ResourceProfileAdmissionError` on failure so the caller never loses the
// grant. Later, `AdmittedResourceProfile::restrict_to_loan` checks every
// identity field and rights subset before rebasing the validated profile onto
// a child loan's subrange, preventing coincident-address replay across foreign
// roots or mapping eras.

// Scope boundary: interval normalization, overlap rejection, and field-level
// supply/demand matching live in `access_admission`. This module enforces
// extent identity, rights conservation, and borrow-polarity authorization
// (`authorization.rs`) at the interpreter boundary.

// Tests: unit tests live in sibling `tests.rs`; policy integration tests live
// in `tests/storage_access_policy.rs`.

#![forbid(unsafe_code)]
use crate::extents::{Extent, ExtentLoan, ExtentRootOrigin};
use access_vocabulary::extent_contracts::{
    AddressSpaceId, ExtentLineageId, ExtentProvenanceId, ExtentRights, MappingEraId,
};

use access_admission::ValidatedResourceProfile;
use access_admission::validate_resource_profile;
use access_vocabulary::AccessPlanDiagnostic;
use access_vocabulary::BoundaryReach;
use access_vocabulary::ResourceProfile;
use access_vocabulary::ResourceProfileReceiptId;

#[derive(Debug, Clone)]
struct BoundProfileAuthority {
    receipt: ResourceProfileReceiptId, // Admission receipt tying this profile back to the provider.
    base: u64,   // Root extent base address; `base + length` is checked not to overflow.
    length: u64, // Root extent byte length bounding all profile regions.
    address_space: AddressSpaceId,
    provenance: ExtentProvenanceId,
    era: MappingEraId, // Mapping epoch; prevents replaying a profile after remapping.
    origin: ExtentRootOrigin, // Sealed provider root origin; blocks cross-origin replay at coincident addresses.
    lineage_root: ExtentLineageId, // Root lineage; conserved across owned partitions/splits.
    required_rights: ExtentRights, // Minimum rights a child loan must retain to restrict this profile.
    permitted_reach: BoundaryReach, // Upper bound on boundary services any region in the profile may claim.
}

#[derive(Debug)]
pub struct ResourceProfileGrant(BoundProfileAuthority); // Single-use admission token; returned inside `ResourceProfileAdmissionError` if `admit` fails.

trait ExtentMetadata {
    fn base(&self) -> u64;
    fn length(&self) -> u64;
    fn address_space(&self) -> AddressSpaceId;
    fn provenance(&self) -> ExtentProvenanceId;
    fn era(&self) -> MappingEraId;
    fn origin(&self) -> ExtentRootOrigin;
    fn lineage_root(&self) -> ExtentLineageId;
}

impl ExtentMetadata for Extent {
    fn base(&self) -> u64 {
        Extent::base(self)
    }
    fn length(&self) -> u64 {
        Extent::length(self)
    }
    fn address_space(&self) -> AddressSpaceId {
        Extent::address_space(self)
    }
    fn provenance(&self) -> ExtentProvenanceId {
        Extent::provenance(self)
    }
    fn era(&self) -> MappingEraId {
        Extent::era(self)
    }
    fn origin(&self) -> ExtentRootOrigin {
        Extent::origin(self)
    }
    fn lineage_root(&self) -> ExtentLineageId {
        Extent::lineage_root(self)
    }
}

impl ExtentMetadata for ExtentLoan<'_> {
    fn base(&self) -> u64 {
        ExtentLoan::base(self)
    }
    fn length(&self) -> u64 {
        ExtentLoan::length(self)
    }
    fn address_space(&self) -> AddressSpaceId {
        ExtentLoan::address_space(self)
    }
    fn provenance(&self) -> ExtentProvenanceId {
        ExtentLoan::provenance(self)
    }
    fn era(&self) -> MappingEraId {
        ExtentLoan::era(self)
    }
    fn origin(&self) -> ExtentRootOrigin {
        ExtentLoan::origin(self)
    }
    fn lineage_root(&self) -> ExtentLineageId {
        ExtentLoan::lineage_root(self)
    }
}

impl ResourceProfileGrant {
    fn from_carrier(
        receipt: ResourceProfileReceiptId,
        carrier: &impl ExtentMetadata,
        required_rights: ExtentRights,
        permitted_reach: BoundaryReach,
    ) -> Result<Self, AccessPlanDiagnostic> {
        carrier
            .base()
            .checked_add(carrier.length())
            .ok_or_else(|| AccessPlanDiagnostic("resource-profile grant range overflows".into()))?;
        Ok(Self(BoundProfileAuthority {
            receipt,
            base: carrier.base(),
            length: carrier.length(),
            address_space: carrier.address_space(),
            provenance: carrier.provenance(),
            era: carrier.era(),
            origin: carrier.origin(),
            lineage_root: carrier.lineage_root(),
            required_rights,
            permitted_reach,
        }))
    }

    pub fn from_admitted_provider(
        receipt: ResourceProfileReceiptId,
        extent: &Extent,
        required_rights: ExtentRights,
        permitted_reach: BoundaryReach,
    ) -> Result<Self, AccessPlanDiagnostic> {
        Self::from_carrier(receipt, extent, required_rights, permitted_reach)
    }

    #[cfg(test)]
    pub fn from_admitted_provider_loan(
        receipt: ResourceProfileReceiptId,
        loan: &ExtentLoan<'_>,
        required_rights: ExtentRights,
        permitted_reach: BoundaryReach,
    ) -> Result<Self, AccessPlanDiagnostic> {
        Self::from_carrier(receipt, loan, required_rights, permitted_reach)
    }

    pub fn admit(
        self,
        profile: ResourceProfile,
    ) -> Result<AdmittedResourceProfile, ResourceProfileAdmissionError> {
        let validated = match validate_resource_profile(profile.clone(), self.0.length) {
            Ok(validated) => validated,
            Err(diagnostic) => {
                return Err(ResourceProfileAdmissionError {
                    grant: std::sync::Arc::new(self),
                    profile,
                    diagnostic,
                });
            }
        };
        if let Some(region) = validated
            .regions()
            .iter()
            .find(|region| !self.0.permitted_reach.contains_all(&region.reach))
        {
            return Err(ResourceProfileAdmissionError {
                grant: std::sync::Arc::new(self),
                profile,
                diagnostic: AccessPlanDiagnostic(
                    format!(
                        "resource region {}..{} claims reach outside the provider grant",
                        region.offset,
                        region.offset + region.length
                    )
                    .into(),
                ),
            });
        }
        Ok(AdmittedResourceProfile {
            authority: self.0,
            profile: validated,
        })
    }
}

#[derive(Debug)]
pub struct ResourceProfileAdmissionError {
    grant: std::sync::Arc<ResourceProfileGrant>, // Indirected to keep the error variant small while returning the unused grant.
    profile: ResourceProfile,
    diagnostic: AccessPlanDiagnostic,
}

impl ResourceProfileAdmissionError {
    pub const fn diagnostic(&self) -> &AccessPlanDiagnostic {
        &self.diagnostic
    }

    pub fn into_parts(self) -> (ResourceProfileGrant, ResourceProfile, AccessPlanDiagnostic) {
        let grant = std::sync::Arc::try_unwrap(self.grant).unwrap_or_else(|_| {
            unreachable!("resource profile admission error grant is uniquely owned")
        });
        (grant, self.profile, self.diagnostic)
    }
}

#[derive(Debug, Clone)]
pub struct AdmittedResourceProfile {
    authority: BoundProfileAuthority, // Immutable root extent identity and rights bound at admission time.
    profile: ValidatedResourceProfile, // Normalized, non-overlapping regions relative to `authority.base`.
}

impl AdmittedResourceProfile {
    pub const fn receipt(&self) -> ResourceProfileReceiptId {
        self.authority.receipt
    }

    pub const fn profile(&self) -> &ValidatedResourceProfile {
        &self.profile
    }

    #[cfg(test)]
    pub fn initialization_compatibility(
        &self,
        loan: &ExtentLoan<'_>,
        plan: &access_admission::ValidatedPlacement,
    ) -> Result<access_admission::InitializationResourceCompatibility, AccessPlanDiagnostic> {
        if loan.polarity() != access_vocabulary::extent_contracts::LoanPolarity::Exclusive {
            return Err(AccessPlanDiagnostic(
                "initialization requires an exclusive extent loan".into(),
            ));
        }
        let restricted = self.restrict_to_loan(loan)?;
        let compatibility = access_admission::validate_initialization_resources(plan, &restricted)?;
        let base = compatibility.placement().base_congruence();
        if !base.admits(loan.base()) {
            return Err(AccessPlanDiagnostic(
                format!(
                    "initialization base {} must satisfy base mod {} = {}",
                    loan.base(),
                    base.modulus(),
                    base.residue()
                )
                .into(),
            ));
        }
        Ok(compatibility)
    }

    pub fn restrict_to_loan(
        &self,
        loan: &ExtentLoan<'_>,
    ) -> Result<ValidatedResourceProfile, AccessPlanDiagnostic> {
        let auth = &self.authority;
        let mismatch = if loan.address_space() != auth.address_space {
            Some("extent address space does not match admitted resource profile")
        } else if loan.provenance() != auth.provenance {
            Some("extent provenance does not match admitted resource profile")
        } else if loan.era() != auth.era {
            Some("extent mapping era does not match admitted resource profile")
        } else if loan.origin() != auth.origin {
            Some("extent sealed root origin does not match admitted resource profile")
        } else if loan.lineage_root() != auth.lineage_root {
            Some("extent root lineage does not match admitted resource profile")
        } else if !loan.rights().contains(&auth.required_rights) {
            Some("extent lacks rights bound into the admitted resource profile")
        } else {
            None
        };
        if let Some(message) = mismatch {
            return Err(AccessPlanDiagnostic(message.into()));
        }
        let offset = loan.base().checked_sub(auth.base).ok_or_else(|| {
            AccessPlanDiagnostic(
                "extent loan begins before the admitted resource-profile range".into(),
            )
        })?;
        let end = offset.checked_add(loan.length()).ok_or_else(|| {
            AccessPlanDiagnostic("extent loan range overflows resource profile".into())
        })?;
        if end > auth.length {
            return Err(AccessPlanDiagnostic(format!(
                "extent loan relative range {offset}..{end} exceeds {}-byte admitted resource profile",
                auth.length
            ).into()));
        }
        self.profile
            .restrict(offset, loan.length(), &auth.permitted_reach)
    }
}
#[cfg(test)]
mod tests;

mod authorization;
pub use authorization::{AccessAuthorization, AuthorizedFieldAccess};

mod device_access;
pub use device_access::{CpuStorageAccessKind, DeviceAccessLedger, ExternalLoanTransferError};
