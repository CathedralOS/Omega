// Boundary import signatures and the `TerminalImportAdapter` trait pairing an
// effect handler with its declared contract and Build/containment opt-ins.

use crate::boundary::effects::TerminalEffectHandler;
use semantic_vocabulary::{ScalarType, StructuralDomainId, StructuralTypeId};
use terminal_psi::{
    BoundaryCompletion, BoundaryMachineDeclaration, BoundaryMachineResult, StructuralAccess,
    StructuralMultiplicity, StructuralPathQualification,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalImportSignature {
    pub completion: BoundaryCompletion,
    pub scalar_parameters: Vec<ScalarType>,
    pub structural_parameters: Vec<TerminalImportStructuralParameter>,
    pub result: BoundaryMachineResult,
    pub result_reference_regions: Vec<terminal_psi::TerminalDynamicReferenceRegion>,
    pub result_lifetimes: Option<Vec<terminal_psi::DeclaredResultLifetime>>, // None when the declaration omits an explicit lifetime frontier.
    pub normal_qualifications: Vec<terminal_psi::StructuralDomainRequirement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalImportStructuralParameter {
    pub structural_type: StructuralTypeId,
    pub multiplicity: StructuralMultiplicity,
    pub access: StructuralAccess,
    pub qualifications: Vec<StructuralDomainId>,
    pub projected_qualifications: Vec<StructuralPathQualification>, // Qualifications scoped to descendant paths rather than the whole parameter.
}

impl From<&BoundaryMachineDeclaration> for TerminalImportSignature {
    fn from(declaration: &BoundaryMachineDeclaration) -> Self {
        Self {
            completion: declaration.completion,
            scalar_parameters: declaration.scalar_parameters.clone(),
            structural_parameters: declaration
                .structural_parameters
                .iter()
                .map(|parameter| TerminalImportStructuralParameter {
                    structural_type: parameter.structural_type,
                    multiplicity: parameter.multiplicity,
                    access: parameter.access,
                    qualifications: parameter.qualifications.clone(),
                    projected_qualifications: parameter.projected_qualifications.clone(),
                })
                .collect(),
            result: declaration.result.clone(),
            result_reference_regions: declaration.result_reference_regions.clone(),
            result_lifetimes: declaration.result_lifetimes.clone(),
            normal_qualifications: declaration.normal_qualifications.clone(),
        }
    }
}

pub trait TerminalImportAdapter: TerminalEffectHandler {
    fn implemented_signature(&self) -> TerminalImportSignature;

    /// A matching signature does not establish the Build coordinator's
    /// readiness protocol. Only the owner of this issued call can serve it.
    fn serves_build_wait(
        &self,
        _program: &terminal_codec::TerminalExecutionIdentity,
        _site: &semantic_vocabulary::source_selections::BuildCallSite,
    ) -> bool {
        false
    }

    /// Whether this adapter may serve a guest the host admitted without
    /// producer trust. Only an adapter that enforces every permission,
    /// limit, custody and value condition it relies on dynamically may
    /// answer yes; a contained instance refuses any other.
    fn serves_contained_execution(&self) -> bool {
        false
    }
}
