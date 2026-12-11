// We admit the declared service reach of a native import beyond its owning
// trait (`BoundaryMachineDeclaration::reach_beyond_owning_supply`) when the
// host explicitly consents (MatchingHost) and every reached service and
// parent-closure member belongs to the same declaring package.

use crate::execution::TerminalNativeServiceDelegation;
use semantic_vocabulary::{PackageKeyIdentity, ServiceId};
use terminal_psi::TerminalModule;
use terminal_semantics::closed_conformances::declaration_package;

fn package_owner(module: &TerminalModule, service: ServiceId) -> Option<PackageKeyIdentity> {
    let application = module.service(service)?.identity;
    // A service application may also retain a semantic-name alias. Only the
    // canonical declaration carries the portable package coordinate.
    let mut canonical = module
        .interfaces
        .service_schemas
        .iter()
        .filter(|schema| schema.application == application)
        .filter_map(|schema| {
            let owner = declaration_package(module, schema.declaration).ok()?;
            Some((schema, owner))
        });
    let (Some((schema, owner)), None) = (canonical.next(), canonical.next()) else {
        return None;
    };
    module
        .service_schema(schema.declaration, application)
        .ok()?;
    owner
}

pub(super) fn identity_path(identity: &str) -> &str {
    identity.split_once("::").map_or(identity, |(_, path)| path)
}

fn describe(module: &TerminalModule, service: ServiceId) -> String {
    module
        .service(service)
        .and_then(|row| module.identities.text(row.identity))
        .map_or_else(
            || format!("{service:?} without an identity"),
            |identity| identity_path(identity).to_owned(),
        )
}

pub(super) fn admit_additional_services(
    module: &TerminalModule,
    owning_service: Option<ServiceId>,
    reach_beyond_owner: impl IntoIterator<Item = ServiceId>,
    delegation: TerminalNativeServiceDelegation,
) -> Result<(), String> {
    let mut additional: Vec<ServiceId> = reach_beyond_owner.into_iter().collect();
    additional.sort_unstable();
    additional.dedup();
    if additional.is_empty() {
        return Ok(());
    }
    if delegation != TerminalNativeServiceDelegation::MatchingHost {
        let refused: Vec<String> = additional
            .iter()
            .map(|service| describe(module, *service))
            .collect();
        return Err(format!(
            "private native provider lacks native-service delegation for service reach {refused:?}"
        ));
    }
    let Some((owning_service, owner)) =
        owning_service.and_then(|service| Some((service, package_owner(module, service)?)))
    else {
        return Err(format!(
            "native-service delegation requires a package-owned import trait for additional reach {:?}",
            additional
                .iter()
                .map(|service| describe(module, *service))
                .collect::<Vec<_>>()
        ));
    };
    let mut refused = Vec::new();
    for service in std::iter::once(owning_service).chain(additional) {
        let Some(row) = module.service(service) else {
            refused.push(describe(module, service));
            continue;
        };
        for member in std::iter::once(service).chain(row.parents.iter().copied()) {
            if package_owner(module, member) != Some(owner) {
                refused.push(describe(module, member));
            }
        }
    }
    if refused.is_empty() {
        return Ok(());
    }
    refused.sort_unstable();
    refused.dedup();
    Err(format!(
        "native-service delegation only covers reach declared by the import's own package; {refused:?} belongs to another package and requires its own provider"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use application_identity::type_identity::encoding::{CoordinateTag, atom, byte_atom, compound};
    use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
    use service_surface::{ServiceReceiverApplication, ServiceSurface};
    use terminal_psi::{ServiceDeclaration, TerminalIdentityTableBuilder, TerminalServiceSchema};

    fn service(id: u64) -> ServiceId {
        ServiceId::new(id).unwrap()
    }

    const LOCAL: [u8; 32] = [0x22; 32];
    const FOREIGN: [u8; 32] = [0x33; 32];

    fn module() -> TerminalModule {
        let mut module = TerminalModule::declarations();
        let mut identities = TerminalIdentityTableBuilder::default();
        for (id, name, package, parents) in [
            (1, "CharacterCase", Some(LOCAL), vec![]),
            (2, "Lettering", Some(LOCAL), vec![]),
            (3, "Console", Some(FOREIGN), vec![]),
            (4, "FilesystemContentRead", None, vec![]),
            (5, "Shouting", Some(LOCAL), vec![service(3)]),
            (6, "Capitals", Some(LOCAL), vec![service(2)]),
        ] {
            let owner = match package {
                Some(digest) => byte_atom(OwnerForm::Package, &digest),
                None => byte_atom(OwnerForm::ToolchainSource, &[0x44; 32]),
            };
            let nominal = compound(NameForm::Nominal, [owner, atom(CoordinateTag::Path, name)]);
            let application = compound(
                CoordinateTag::TraitApplication,
                [
                    atom(CoordinateTag::Declaration, &nominal),
                    compound(CoordinateTag::Arguments, []),
                    compound(CoordinateTag::Lifetimes, []),
                ],
            );
            let mut surface = ServiceSurface::default();
            surface.trait_name = surface.identities.intern(name);
            surface.trait_package_identity = package.and_then(PackageKeyIdentity::from_digest);
            surface
                .receiver_applications
                .push(ServiceReceiverApplication {
                    application: surface.identities.intern(&application),
                    trait_name: surface.trait_name,
                    trait_package_identity: surface.trait_package_identity,
                    argument_identities: vec![],
                    lifetime_argument_identities: vec![],
                    requirement_identities: vec![],
                });
            let application = identities.intern(&application);
            module.interfaces.services.push(ServiceDeclaration {
                id: service(id),
                identity: application,
                parents,
            });
            module
                .interfaces
                .service_schemas
                .push(TerminalServiceSchema {
                    declaration: identities.intern(&nominal),
                    application,
                    surface: std::sync::Arc::new(surface),
                });
        }
        let mut alias = module.interfaces.service_schemas[1].clone();
        alias.declaration = identities.intern(
            &application_identity::type_identity::package_declaration_identity(
                PackageKeyIdentity::from_digest(LOCAL).unwrap(),
                "Lettering",
            ),
        );
        module.interfaces.service_schemas.push(alias);
        module.identities = identities.build();
        module
    }

    fn admit(
        owning: Option<u64>,
        reach: &[u64],
        delegation: TerminalNativeServiceDelegation,
    ) -> Result<(), String> {
        admit_additional_services(
            &module(),
            owning.map(service),
            reach
                .iter()
                .copied()
                .filter(|id| Some(*id) != owning)
                .map(service),
            delegation,
        )
    }

    const MATCHING: TerminalNativeServiceDelegation = TerminalNativeServiceDelegation::MatchingHost;

    #[test]
    fn owning_service_alone_needs_no_delegation() {
        for delegation in [TerminalNativeServiceDelegation::Unprovided, MATCHING] {
            assert_eq!(admit(Some(1), &[1], delegation), Ok(()));
            assert_eq!(admit(None, &[], delegation), Ok(()));
        }
    }

    #[test]
    fn package_local_reach_needs_explicit_matching_host_consent() {
        let refused = admit(
            Some(1),
            &[1, 2],
            TerminalNativeServiceDelegation::Unprovided,
        )
        .unwrap_err();
        assert!(refused.contains("Lettering"), "{refused}");
        assert_eq!(admit(Some(1), &[1, 2], MATCHING), Ok(()));
        assert_eq!(admit(Some(1), &[1, 6], MATCHING), Ok(()));
    }

    #[test]
    fn matching_host_never_performs_another_owners_service() {
        for (extra, shown) in [
            (3, "Console"),
            (4, "FilesystemContentRead"),
            (7, "without an identity"),
        ] {
            let refused = admit(Some(1), &[2, extra], MATCHING).unwrap_err();
            assert!(!refused.contains("Lettering"), "{refused}");
            assert!(refused.contains(shown), "{refused}");
        }
    }

    #[test]
    fn parent_closure_stays_inside_the_owning_package() {
        let refused = admit(Some(1), &[5], MATCHING).unwrap_err();
        assert!(refused.contains("Console"), "{refused}");
        assert!(!refused.contains("Shouting"), "{refused}");
    }

    #[test]
    fn delegated_reach_keeps_the_owning_trait_closure_local() {
        let refused = admit(Some(5), &[2], MATCHING).unwrap_err();
        assert!(refused.contains("Console"), "{refused}");
        assert!(!refused.contains("Lettering"), "{refused}");
        assert_eq!(admit(Some(6), &[1], MATCHING), Ok(()));
    }

    #[test]
    fn foreign_owned_or_unowned_imports_perform_no_additional_reach() {
        let refused = admit(Some(3), &[2], MATCHING).unwrap_err();
        assert!(refused.contains("Lettering"), "{refused}");
        for owning in [None, Some(4), Some(7)] {
            assert!(admit(owning, &[2], MATCHING).is_err(), "{owning:?}");
        }
    }
}
