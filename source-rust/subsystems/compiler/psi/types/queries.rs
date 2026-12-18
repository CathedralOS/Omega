// Catalog lookup helpers on Psi for structural types, foreign referents, and domains.

use crate::*;

impl Psi {
    pub fn structural_type(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&StructuralTypeDeclaration> {
        find_structural_type(&self.types.structural_types, id)
    }

    pub fn foreign_reference_descriptor(
        &self,
        referent: semantic_vocabulary::StructuralTypeId,
    ) -> Option<bool> {
        // Local declarations determine descriptor status directly from their shape;
        // we only consult `structural_referents` for external referents absent from `structural_types`.
        if let Some(declaration) = self.structural_type(referent) {
            return Some(matches!(
                declaration.shape,
                StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::ElementView { .. }
            ));
        }
        self.types
            .structural_referents
            .iter()
            .find(|row| row.id == referent)
            .map(|row| row.foreign_descriptor)
    }

    pub fn structural_domain(
        &self,
        id: semantic_vocabulary::StructuralDomainId,
    ) -> Option<&StructuralDomainDeclaration> {
        crate::find_by_identity(&self.types.structural_domains, id, |declaration| {
            declaration.id
        })
    }
}
