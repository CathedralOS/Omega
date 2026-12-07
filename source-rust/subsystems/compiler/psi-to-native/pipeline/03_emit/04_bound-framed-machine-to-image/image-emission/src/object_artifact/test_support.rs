pub(crate) fn structural_declaration(
    id: semantic_vocabulary::StructuralTypeId,
    identity: terminal_psi::TerminalIdentityIndex,
    shape: terminal_psi::StructuralTypeShape,
) -> terminal_psi::StructuralTypeDeclaration {
    terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        id,
        identity,
        shape,
    }
}
