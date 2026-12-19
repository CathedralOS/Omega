#![cfg_attr(not(test), deny(clippy::wildcard_enum_match_arm))]

// Checked unsafe-authority audit records for fresh package review.
//
// We retain the actual checked native operations and boundary contracts behind
// service names during a package audit, including operations inside private
// machines. `ReviewedUnsafeAuthority` pairs the package's enabled `UnsafeAtom`
// set with every callable's concrete origins (`ReviewedUnsafeUse`) and each
// selected Product dependency edge's admitted ceiling (`ReviewedUnsafeDependency`).
// Incoming call paths and admission edges live in `admission`.
mod admission;
pub use admission::{ReviewedUnsafeAdmission, ReviewedUnsafePath};
use language_core::core_vocabulary::UnsafeAtom;
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::{OperationId, PackageKeyIdentity};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeAuthority {
    pub enabled: Vec<UnsafeAtom>, // Unsafe atoms enabled for this package.
    pub uses: Vec<ReviewedUnsafeUse>, // Checked native-op and boundary origins, including private machines.
    pub dependencies: Vec<ReviewedUnsafeDependency>, // Per-edge unsafe ceilings granted to selected dependencies.
}

/// The selected Product edge has its own authority, including when two
/// registrations select the same package with different ceilings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeDependency {
    pub alias: String, // Registration alias distinguishing parallel edges to the same target.
    pub target: PackageKeyIdentity, // Selected dependency package identity.
    pub admits: Vec<UnsafeAtom>, // Unsafe atoms admitted across this specific edge.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeUse {
    pub callable: PackageReviewNominalIdentity, // Owning callable (public or private).
    pub origins: Vec<ReviewedUnsafeOrigin>, // Direct native operations or boundary contracts requiring unsafe atoms.
    pub paths: Vec<ReviewedUnsafePath>, // Admission-established call chains reaching this callable.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReviewedUnsafeOrigin {
    NativeOperation {
        id: OperationId,
        name: &'static str,
        atoms: &'static [UnsafeAtom],
    },
    BoundaryContract {
        atoms: Vec<UnsafeAtom>,
    },
}

pub(in crate::planning::package_review) fn parse_nominal_identity_or_package(
    default_package: PackageKeyIdentity,
    raw: &str,
) -> PackageReviewNominalIdentity {
    use review_evidence::record::PackageReviewNominalOwner;
    if let Some(rest) = raw.strip_prefix("nominal(package-owner(32:")
        && let Some((hex, tail)) = rest.split_once("),path(")
        && let Some(path) = tail.strip_suffix("))")
        && hex.len() == 64
    {
        let mut digest = [0u8; 32];
        let mut valid = true;
        let (pairs, _) = hex.as_bytes().as_chunks::<2>();
        for (slot, chunk) in digest.iter_mut().zip(pairs) {
            let Ok(text) = std::str::from_utf8(chunk) else {
                valid = false;
                break;
            };
            let Ok(byte) = u8::from_str_radix(text, 16) else {
                valid = false;
                break;
            };
            *slot = byte;
        }
        if valid && let Some(owner_pkg) = PackageKeyIdentity::from_digest(digest) {
            return PackageReviewNominalIdentity {
                owner: PackageReviewNominalOwner::Package(owner_pkg),
                path: path.to_owned(),
            };
        }
    }
    if let Some((_, tail)) = raw.split_once(",path(")
        && let Some(path) = tail.strip_suffix("))")
    {
        return PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(default_package),
            path: path.to_owned(),
        };
    }
    PackageReviewNominalIdentity {
        owner: PackageReviewNominalOwner::Package(default_package),
        path: raw.to_owned(),
    }
}

pub(in crate::planning::package_review) fn attach_admitted_paths(
    module: &terminal_psi::TerminalModule,
    package: PackageKeyIdentity,
    admitted_paths: &[psi_provider_selections::dependency_reach::AdmittedUnsafeCall],
    uses: &mut [ReviewedUnsafeUse],
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    use semantic_vocabulary::TargetMachineCallable;
    attach_admitted_paths_with(package, admitted_paths, uses, |callable| match callable {
        TargetMachineCallable::Machine(id) => module
            .machine(id)
            .and_then(|body| body.declaration.as_ref())
            .and_then(|decl| module.identities.text(decl.machine.identity())),
        TargetMachineCallable::Boundary(id) => module
            .boundary_machine(id)
            .and_then(|boundary| module.identities.text(boundary.identity)),
    })
}

fn attach_admitted_paths_with<'a>(
    package: PackageKeyIdentity,
    admitted_paths: &[psi_provider_selections::dependency_reach::AdmittedUnsafeCall],
    uses: &mut [ReviewedUnsafeUse],
    resolve_callable_path: impl Fn(semantic_vocabulary::TargetMachineCallable) -> Option<&'a str>,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    let incomplete = || {
        super::super::declarations::unavailable("the complete inventory of Unsafe dependency paths")
    };
    for admitted in admitted_paths {
        if admitted.calls.is_empty() {
            return Err(incomplete());
        }
        let mut calls = Vec::with_capacity(admitted.calls.len());
        for &callable in &admitted.calls {
            let raw = resolve_callable_path(callable).ok_or_else(incomplete)?;
            calls.push(parse_nominal_identity_or_package(package, raw));
        }
        let target = calls.last().ok_or_else(incomplete)?;
        let Some(entry) = uses.iter_mut().find(|entry| &entry.callable == target) else {
            return Err(incomplete());
        };
        let admission = match &admitted.dependency {
            None => ReviewedUnsafeAdmission::Product,
            Some(dep) => ReviewedUnsafeAdmission::Dependency {
                requester: dep.requester,
                target: dep.target,
                alias: dep.alias.clone(),
            },
        };
        let path = ReviewedUnsafePath { admission, calls };
        if !entry.paths.contains(&path) {
            entry.paths.push(path);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use psi_provider_selections::dependency_reach::{AdmittedUnsafeCall, AdmittingDependency};
    use review_evidence::record::PackageReviewNominalOwner;
    use semantic_vocabulary::{BoundaryMachineId, MachineId, TargetMachineCallable};

    fn test_package(byte: u8) -> PackageKeyIdentity {
        PackageKeyIdentity::from_digest([byte; 32]).unwrap()
    }

    fn test_identity(package: PackageKeyIdentity, path: &str) -> PackageReviewNominalIdentity {
        PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: path.to_owned(),
        }
    }

    #[test]
    fn attaches_product_and_dependency_unsafe_paths_and_deduplicates() {
        let package = test_package(1);
        let dependency_target = test_package(2);
        let entry = MachineId::new(1).unwrap();
        let boundary = BoundaryMachineId::new(2).unwrap();
        let mut uses = vec![ReviewedUnsafeUse {
            callable: test_identity(package, "win::open"),
            origins: vec![ReviewedUnsafeOrigin::BoundaryContract {
                atoms: vec![UnsafeAtom::ForeignCodeExecution],
            }],
            paths: Vec::new(),
        }];
        let admitted = vec![
            AdmittedUnsafeCall {
                dependency: None,
                calls: vec![
                    TargetMachineCallable::Machine(entry),
                    TargetMachineCallable::Boundary(boundary),
                ],
            },
            AdmittedUnsafeCall {
                dependency: None,
                calls: vec![
                    TargetMachineCallable::Machine(entry),
                    TargetMachineCallable::Boundary(boundary),
                ],
            },
            AdmittedUnsafeCall {
                dependency: Some(AdmittingDependency {
                    requester: Some(package),
                    target: dependency_target,
                    alias: "sys".to_owned(),
                }),
                calls: vec![TargetMachineCallable::Boundary(boundary)],
            },
        ];

        attach_admitted_paths_with(package, &admitted, &mut uses, |callable| match callable {
            TargetMachineCallable::Machine(id) if id == entry => Some("main::run"),
            TargetMachineCallable::Boundary(id) if id == boundary => Some("win::open"),
            TargetMachineCallable::Machine(_) | TargetMachineCallable::Boundary(_) => None,
        })
        .expect("admitted paths attach cleanly");

        assert_eq!(uses[0].paths.len(), 2);
        assert_eq!(uses[0].paths[0].admission, ReviewedUnsafeAdmission::Product);
        assert_eq!(
            uses[0].paths[0].calls,
            vec![
                test_identity(package, "main::run"),
                test_identity(package, "win::open"),
            ]
        );
        assert_eq!(
            uses[0].paths[1].admission,
            ReviewedUnsafeAdmission::Dependency {
                requester: Some(package),
                target: dependency_target,
                alias: "sys".to_owned(),
            }
        );
    }

    #[test]
    fn refuses_empty_unresolved_or_unmatched_unsafe_paths() {
        let package = test_package(1);
        let boundary = BoundaryMachineId::new(2).unwrap();
        let mut uses = vec![ReviewedUnsafeUse {
            callable: test_identity(package, "win::open"),
            origins: Vec::new(),
            paths: Vec::new(),
        }];

        let empty = [AdmittedUnsafeCall {
            dependency: None,
            calls: Vec::new(),
        }];
        assert!(
            attach_admitted_paths_with(package, &empty, &mut uses, |_| Some("win::open")).is_err()
        );

        let unresolved = [AdmittedUnsafeCall {
            dependency: None,
            calls: vec![TargetMachineCallable::Boundary(boundary)],
        }];
        assert!(attach_admitted_paths_with(package, &unresolved, &mut uses, |_| None).is_err());

        assert!(
            attach_admitted_paths_with(package, &unresolved, &mut uses, |_| Some("win::other"))
                .is_err()
        );
    }
}
