use crate::SelectedInstructionId;
use operation_evidence::provenance::EffectLink;
use operation_evidence::provenance::OwnershipEvent;
use semantic_vocabulary::InvocationSite;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedNormalizedForeignCall {
    pub instruction: SelectedInstructionId,
    pub invocation_site: InvocationSite,
    pub call: target_vocabulary::LegalizedNormalizedForeignCall,
    pub effect: EffectLink,
    pub ownership: Vec<OwnershipEvent>,
}

pub mod return_transport;

impl SelectedNormalizedForeignCall {
    fn result_placement(&self) -> Option<&calling_conventions::ValuePlacement> {
        self.call.binding.boundary_entry_plan.call.result.as_ref()
    }
}
