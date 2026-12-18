#![deny(clippy::wildcard_enum_match_arm)]

// Verifies that a published structural boundary type or borrow retains its declared visibility, supply mode, and multiplicity.
#[cfg(test)]
use semantic_vocabulary::{PackageKeyIdentity, StructuralTypeId};
#[cfg(test)]
use terminal_psi::{StructuralMultiplicity, StructuralTypeShape};

/// Source-free summary of a nominal data declaration used by
/// [`multiplicity_retained_from_summary`] without touching `TypedTrees`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(test)]
pub(super) struct SourceFreeStructuralDataSummary {
    pub is_public: bool,
    pub owner_package: Option<PackageKeyIdentity>, // Required to match `private_owner` when `!is_public`.
    pub supply_mode: language_core::DataSupplyMode,
    pub multiplicity: language_core::Multiplicity,
}

/// Check that a published structural type retains its declared non-unrestricted
/// multiplicity directly from `TerminalModule` + source-free summary metadata
/// without touching legacy `TypedTrees`.
#[cfg(test)]
pub(super) fn multiplicity_retained_from_summary(
    module: &terminal_psi::TerminalModule,
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    authored_reference_access: Option<language_core::ReferenceAccess>,
    data: Option<&SourceFreeStructuralDataSummary>,
    private_owner: Option<PackageKeyIdentity>,
) -> bool {
    if multiplicity == StructuralMultiplicity::Unrestricted {
        return true;
    }
    if let Some(declaration) = module.structural_type(structural_type)
        && let StructuralTypeShape::Reference { access, .. } = declaration.shape
    {
        let Some(authored) = authored_reference_access else {
            return false;
        };
        return reference_result_multiplicity_matches(
            authored,
            access,
            declaration.multiplicity,
            multiplicity,
        );
    }
    let Some(data) = data else {
        return false;
    };
    let readable =
        data.is_public || (private_owner.is_some() && data.owner_package == private_owner);
    readable
        && matches!(
            data.supply_mode,
            language_core::DataSupplyMode::CheckedShape
                | language_core::DataSupplyMode::BoundaryOpaque
        )
        && module
            .structural_type(structural_type)
            .is_some_and(|declaration| declaration.multiplicity == multiplicity)
        && matches!(
            (data.multiplicity, multiplicity),
            (
                language_core::Multiplicity::Affine,
                StructuralMultiplicity::Affine
            ) | (
                language_core::Multiplicity::Linear,
                StructuralMultiplicity::Linear
            )
        )
}

#[cfg(test)]
fn reference_result_multiplicity_matches(
    declared_access: language_core::ReferenceAccess,
    actual_access: terminal_psi::StructuralAccess,
    declaration_multiplicity: StructuralMultiplicity,
    result_multiplicity: StructuralMultiplicity,
) -> bool {
    let expected_access = match declared_access {
        language_core::ReferenceAccess::Shared => terminal_psi::StructuralAccess::SharedBorrow,
        language_core::ReferenceAccess::Mutable => terminal_psi::StructuralAccess::MutableBorrow,
        language_core::ReferenceAccess::WriteOnly => {
            terminal_psi::StructuralAccess::WriteOnlyBorrow
        }
    };
    actual_access == expected_access
        && declaration_multiplicity == result_multiplicity
        // Mutable and write-only borrows cannot be duplicated (affine); shared borrows are freely copyable.
        && match actual_access {
            terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                result_multiplicity == StructuralMultiplicity::Affine
            }
            terminal_psi::StructuralAccess::SharedBorrow => {
                result_multiplicity == StructuralMultiplicity::Unrestricted
            }
            terminal_psi::StructuralAccess::Owned => false,
        }
}

#[cfg(test)]
mod tests {
    use super::reference_result_multiplicity_matches;
    use language_core::ReferenceAccess;
    use terminal_psi::{StructuralAccess, StructuralMultiplicity};

    #[test]
    fn reference_result_multiplicity_matches_declared_access_only() {
        assert!(reference_result_multiplicity_matches(
            ReferenceAccess::Mutable,
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Affine,
            StructuralMultiplicity::Affine,
        ));
        assert!(reference_result_multiplicity_matches(
            ReferenceAccess::Shared,
            StructuralAccess::SharedBorrow,
            StructuralMultiplicity::Unrestricted,
            StructuralMultiplicity::Unrestricted,
        ));
        assert!(!reference_result_multiplicity_matches(
            ReferenceAccess::Mutable,
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Unrestricted,
            StructuralMultiplicity::Unrestricted,
        ));
        assert!(!reference_result_multiplicity_matches(
            ReferenceAccess::Shared,
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Affine,
            StructuralMultiplicity::Affine,
        ));
        assert!(!reference_result_multiplicity_matches(
            ReferenceAccess::Mutable,
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Affine,
            StructuralMultiplicity::Linear,
        ));
    }

    #[test]
    fn multiplicity_retained_from_summary_enforces_visibility_supply_and_multiplicity_without_typed_trees()
     {
        use super::{
            PackageKeyIdentity, SourceFreeStructuralDataSummary, StructuralMultiplicity,
            StructuralTypeId, StructuralTypeShape, multiplicity_retained_from_summary,
        };

        let mut module = terminal_psi::TerminalModule::declarations();
        let affine_id = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: StructuralMultiplicity::Affine,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                id: affine_id,
                identity: terminal_psi::TerminalIdentityIndex(1),
                shape: StructuralTypeShape::Opaque,
            });
        let owner = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let other = PackageKeyIdentity::from_digest([8; 32]).unwrap();

        let public_affine = SourceFreeStructuralDataSummary {
            is_public: true,
            owner_package: Some(owner),
            supply_mode: language_core::DataSupplyMode::CheckedShape,
            multiplicity: language_core::Multiplicity::Affine,
        };
        assert!(multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Affine,
            None,
            Some(&public_affine),
            None,
        ));

        // Private data requires matching private_owner.
        let private_affine = SourceFreeStructuralDataSummary {
            is_public: false,
            ..public_affine
        };
        assert!(multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Affine,
            None,
            Some(&private_affine),
            Some(owner),
        ));
        assert!(!multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Affine,
            None,
            Some(&private_affine),
            Some(other),
        ));
        assert!(!multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Affine,
            None,
            Some(&private_affine),
            None,
        ));

        // Mismatched multiplicity fails closed.
        assert!(!multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Linear,
            None,
            Some(&public_affine),
            None,
        ));
    }
}
