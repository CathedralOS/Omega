// Normalized foreign-call contracts and return-transport resolution for selected IR.
//
// Each `SelectedNormalizedForeignCall` anchors one `NormalizedForeignCall`
// instruction to its `InvocationSite`, legalized foreign ABI plan, effect link,
// and ownership events. The `return_transport` submodule walks the surrounding
// block instructions to verify the floating-control save/restore envelope,
// register-copy chains, and indirect scalar return-buffer loads.

// Scope boundary: this module owns only the selected-IR contract record and its
// block-level transport verification. ABI classification belongs to
// `calling_conventions`, and native call emission belongs to target encoders.

// Provenance: return-transport and floating-control envelope unit tests live in
// `return_transport/tests.rs`.

use crate::SelectedInstructionId;
use operation_evidence::provenance::EffectLink;
use operation_evidence::provenance::OwnershipEvent;
use semantic_vocabulary::InvocationSite;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedNormalizedForeignCall {
    pub instruction: SelectedInstructionId, // Must match exactly one instruction in the owning block.
    pub invocation_site: InvocationSite, // Either a source operation or an `ExternalCompletion` exit edge.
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
