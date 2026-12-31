// Semantic code attribution records mapping emitted byte ranges back to Psi sites.

pub use operation_evidence::provenance::PsiProvenance;
use semantic_vocabulary::InvocationSite;

pub fn semantic_code_site(site: InvocationSite) -> PsiProvenance {
    match site {
        InvocationSite::Operation(operation) => PsiProvenance::Operation(operation),
        InvocationSite::InvokeNoNormal(edge)
        | InvocationSite::ExternalCompletion(edge)
        | InvocationSite::Cleanup { edge, .. } => PsiProvenance::Edge(edge),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SemanticCodeAttribution {
    pub site: PsiProvenance,
    pub operation_ordinal: usize,
    pub code_offset: usize, // Byte offset within the owning emitted code buffer.
    pub byte_count: usize,
}
