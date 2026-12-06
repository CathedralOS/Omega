// Public API policy shape declarations for traits, requirements, conformances, domains, operators, and data.

use crate::record::PackageReviewServiceIdentity;
use crate::record::{
    PackagePolicyCrashRoute, PackagePolicyTermination, PackagePolicyTypeParameter,
    PackageReviewCallableContract, PackageReviewConformanceBound, PackageReviewContractFact,
    PackageReviewDataKind, PackageReviewDataMember, PackageReviewDataProperties,
    PackageReviewDomainAccessPlan, PackageReviewDomainClassification,
    PackageReviewDomainEstablishmentRoute, PackageReviewDomainRequirements,
    PackageReviewDomainSemanticRole, PackageReviewDomainUse, PackageReviewEvidenceInterface,
    PackageReviewNominalIdentity, PackageReviewOperatorCoordinate,
    PackageReviewParameterQualification, PackageReviewSignatureParameter,
    PackageReviewSynchronousInvocation, PackageReviewTraitParent, PackageReviewTypeIdentity,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyMathematicalDefinition {
    pub identity: PackageReviewNominalIdentity,
    pub parameter_types: Vec<PackageReviewTypeIdentity>,
    pub result_type: PackageReviewTypeIdentity,
    pub body: crate::record::PackageReviewContractExpression,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyTraitShape {
    pub identity: PackageReviewNominalIdentity,
    pub is_boundary: bool,
    pub lifetime_parameter_count: usize,
    pub type_parameters: Vec<PackagePolicyTypeParameter>,
    pub conformance_bounds: Vec<PackageReviewConformanceBound>,
    pub parents: Vec<PackageReviewTraitParent>,
    pub requirements: Vec<PackagePolicyTraitRequirement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyTraitRequirement {
    pub identity: PackageReviewNominalIdentity,
    pub spelling: Option<language_core::OperatorSpelling>,
    pub has_default_realization: bool,
    pub lifetime_parameter_count: usize,
    pub type_parameters: Vec<PackagePolicyTypeParameter>,
    pub conformance_bounds: Vec<crate::record::PackageReviewConformanceBound>,
    pub parameters: Vec<PackageReviewSignatureParameter>,
    pub native_callback_parameters: Vec<crate::record::PackageReviewNativeCallbackParameter>,
    /// Entry i names the source formal for structural parameter i. Version 37 omitted this list.
    pub structural_parameter_positions: Option<Vec<u32>>,
    pub return_type: Option<PackageReviewTypeIdentity>,
    pub contracts: Vec<PackageReviewCallableContract>,
    /// None is open; Some(empty) is an explicit empty ceiling.
    pub published_crash: Option<Vec<PackagePolicyCrashRoute>>,
    pub service_reach: Option<Vec<PackageReviewServiceIdentity>>,
    pub service_reach_is_installation_bound: bool,
    pub synchronous_invocations: Vec<PackageReviewSynchronousInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub admitted_same_stack_bytes: u64,
    pub termination: PackagePolicyTermination,
    pub returned_borrow_origins: Vec<crate::record::PackageReviewReturnedBorrowOrigin>,
    pub parameter_qualification_preconditions: Vec<PackageReviewParameterQualification>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyConformanceShape {
    pub identity: PackageReviewNominalIdentity,
    pub lifetime_parameter_count: usize,
    pub type_parameters: Vec<PackagePolicyTypeParameter>,
    pub interface: PackageReviewEvidenceInterface,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyDomainShape {
    pub identity: PackageReviewNominalIdentity,
    pub type_parameters: Vec<PackagePolicyTypeParameter>,
    pub target_type: PackageReviewTypeIdentity,
    pub index_arguments: Vec<PackageReviewTypeIdentity>,
    pub predicate_presence: language_core::DomainPredicatePresence,
    pub predicate_facts: Vec<PackageReviewContractFact>,
    pub requirements: PackageReviewDomainRequirements,
    pub classification: Option<PackageReviewDomainClassification>,
    pub semantic_roles: Vec<PackageReviewDomainSemanticRole>,
    /// Direct issuance of this declaration. Each alias constituent carries its own routes.
    pub issuance: Option<Vec<PackageReviewDomainEstablishmentRoute>>,
    /// Evaluated access rules from this declaration's `access Policy` clause.
    pub access_plan: Option<PackageReviewDomainAccessPlan>,
    /// Checked declaration sites mentioning this domain (parameter types, results, fields, predicates).
    pub uses: Vec<PackageReviewDomainUse>,
}

impl PackagePolicyDomainShape {
    /// True when direct issuance or any expanded alias/inherited requirement restricts issuers.
    pub fn has_restricted_issuance(&self) -> bool {
        if self.issuance.is_some() {
            return true;
        }
        match &self.requirements {
            PackageReviewDomainRequirements::Legacy(_) => false,
            PackageReviewDomainRequirements::Inherited(atoms)
            | PackageReviewDomainRequirements::Alias(atoms) => {
                atoms.iter().any(|atom| atom.issuance.is_some())
            }
        }
    }

    pub(crate) fn requirements_for_version(
        &self,
        version: u16,
    ) -> Result<&PackageReviewDomainRequirements, &'static str> {
        if matches!(
            self.requirements,
            PackageReviewDomainRequirements::Legacy(_)
        ) != (version < crate::encoding::BASELINE_WITH_DOMAIN_REQUIREMENTS)
        {
            return Err("reviewed domain requirements disagree with their policy version");
        }
        Ok(&self.requirements)
    }

    pub(crate) fn access_plan_for_version(&self, version: u16) -> Result<(), &'static str> {
        if version < crate::encoding::BASELINE_WITH_DOMAIN_ACCESS_PLANS {
            let has_atom_plan = match &self.requirements {
                PackageReviewDomainRequirements::Legacy(_) => false,
                PackageReviewDomainRequirements::Inherited(atoms)
                | PackageReviewDomainRequirements::Alias(atoms) => {
                    atoms.iter().any(|atom| atom.access_plan.is_some())
                }
            };
            if self.access_plan.is_some() || has_atom_plan {
                return Err("this package policy version cannot record domain access plans");
            }
        }
        Ok(())
    }

    pub(crate) fn uses_for_version(&self, version: u16) -> Result<(), &'static str> {
        if version < crate::encoding::BASELINE_WITH_DOMAIN_USES && !self.uses.is_empty() {
            return Err("this package policy version cannot record domain uses");
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyOperatorShape {
    pub(crate) coordinate: PackageReviewOperatorCoordinate,
    pub(crate) is_boundary: bool,
    pub(crate) spelling: Option<language_core::OperatorSpelling>,
    pub(crate) lifetime_parameter_count: usize,
    pub(crate) type_parameters: Vec<PackagePolicyTypeParameter>,
    pub(crate) parameters: Vec<PackageReviewSignatureParameter>,
    pub(crate) return_type: Option<PackageReviewTypeIdentity>,
    pub(crate) contracts: Vec<PackageReviewCallableContract>,
    pub(crate) published_crash: Vec<PackagePolicyCrashRoute>,
}

/// The alias owns a public name and binders. Its expansion is the existing carrier's checked type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyTypeAlias {
    pub identity: PackageReviewNominalIdentity,
    pub lifetime_parameter_count: usize,
    pub type_parameters: Vec<PackagePolicyTypeParameter>,
    pub conformance_bounds: Vec<PackageReviewConformanceBound>,
    pub expansion: PackageReviewTypeIdentity,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyDataShape {
    pub identity: PackageReviewNominalIdentity,
    pub kind: PackageReviewDataKind,
    /// Concrete cleanup selected for an intact value at its death edge.
    pub cleanup: Option<PackageReviewNominalIdentity>,
    pub supply: language_core::DataSupplyMode,
    pub lifetime_parameter_count: usize,
    pub type_parameters: Vec<PackagePolicyTypeParameter>,
    pub properties: PackageReviewDataProperties,
    pub zero_gated: bool,
    pub invariants: Vec<PackageReviewContractFact>,
    pub retired_identities: Vec<u64>,
    pub members: Vec<PackageReviewDataMember>,
}
