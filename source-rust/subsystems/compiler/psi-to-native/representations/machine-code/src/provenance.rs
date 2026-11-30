//! Semantic code attribution mapping emitted byte ranges back to Psi sites.

use semantic_vocabulary::InvocationSite;

pub type SemanticCodeSite = operation_evidence::provenance::PsiProvenance;

pub fn semantic_code_site(site: InvocationSite) -> SemanticCodeSite {
    match site {
        InvocationSite::Operation(operation) => SemanticCodeSite::Operation(operation),
        InvocationSite::InvokeNoNormal(edge)
        | InvocationSite::ExternalCompletion(edge)
        | InvocationSite::Cleanup { edge, .. } => SemanticCodeSite::Edge(edge),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SemanticCodeAttribution {
    pub site: SemanticCodeSite,
    pub operation_ordinal: usize,
    pub code_offset: usize,
    pub byte_count: usize,
}
