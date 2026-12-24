// Package and toolchain custody checks for declaration selection, granting no execution effects.

use crate::DeclarationSelectionAuthority;
use semantic_vocabulary::compiler_evaluation::{DeclarationCustody, declaration_authority_request};

pub fn require_declaration_selection<A: DeclarationSelectionAuthority + ?Sized>(
    requester: DeclarationCustody,
    owner: DeclarationCustody,
    authority: Option<&A>,
) -> Result<(), String> {
    // `None` means the pair is same-custody or toolchain-owned and needs no package edge.
    let Some(selection_request) = declaration_authority_request(requester, owner)? else {
        return Ok(());
    };
    if selection_request.requester == selection_request.owner {
        return Ok(());
    }
    let authority =
        authority.ok_or("build-time invocation has no direct dependency selection authority")?;
    if authority.allows_declaration_selection(selection_request.requester, selection_request.owner)
    {
        return Ok(());
    }
    Err(format!(
        "build-time invocation selects package {} from package {} without direct dependency authority",
        authority.package_label(selection_request.owner),
        authority.package_label(selection_request.requester)
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closed_contract_custody_never_substitutes_for_a_package_edge() {
        struct AllowPackages;
        impl DeclarationSelectionAuthority for AllowPackages {
            fn allows_declaration_selection(
                &self,
                _: semantic_vocabulary::PackageKeyIdentity,
                _: semantic_vocabulary::PackageKeyIdentity,
            ) -> bool {
                true
            }
            fn package_label(&self, _: semantic_vocabulary::PackageKeyIdentity) -> String {
                "package".into()
            }
        }
        let requesting_package = DeclarationCustody::Package(
            semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap(),
        );
        let toolchain_contract = DeclarationCustody::ToolchainContract;
        let toolchain_core = DeclarationCustody::Toolchain;
        for (requester, owner) in [
            (requesting_package, toolchain_contract),
            (toolchain_contract, requesting_package),
            (DeclarationCustody::Missing, toolchain_contract),
            (
                DeclarationCustody::Toolchain,
                DeclarationCustody::UnownedUser,
            ),
            (
                DeclarationCustody::UnownedUser,
                DeclarationCustody::Toolchain,
            ),
        ] {
            assert!(require_declaration_selection(requester, owner, Some(&AllowPackages)).is_err());
            assert!(
                declaration_authority_request(requester, owner).is_err(),
                "collecting proof references must reject {requester:?} -> {owner:?}"
            );
        }
        for (requester, owner) in [
            (toolchain_contract, toolchain_contract),
            (toolchain_contract, toolchain_core),
            (toolchain_core, toolchain_contract),
            (requesting_package, requesting_package),
        ] {
            assert!(require_declaration_selection(requester, owner, Some(&AllowPackages)).is_ok());
        }
        let other_package = DeclarationCustody::Package(
            semantic_vocabulary::PackageKeyIdentity::from_digest([2; 32]).unwrap(),
        );
        assert!(
            require_declaration_selection(
                requesting_package,
                requesting_package,
                None::<&AllowPackages>,
            )
            .is_ok()
        );
        assert!(
            require_declaration_selection(
                requesting_package,
                other_package,
                None::<&AllowPackages>,
            )
            .is_err()
        );
        assert!(
            require_declaration_selection(requesting_package, other_package, Some(&AllowPackages))
                .is_ok()
        );
        assert!(
            require_declaration_selection(
                DeclarationCustody::Missing,
                toolchain_core,
                None::<&AllowPackages>,
            )
            .is_err()
        );
    }
}
