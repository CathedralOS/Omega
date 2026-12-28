// Compares a retained lock decision against the runtime permissions and component assumptions a checked program selects.
use crate::record::{PACKAGE_POLICY_ROW_VERSION, PackagePolicyRowKind};
use diagnostics::Diagnostic;
use semantic_vocabulary::PackageKeyIdentity;
use target::TargetProfile;

#[derive(Clone)]
pub struct TerminalPermissionAcceptance {
    pub schema_version: u16,           // Must match `PACKAGE_POLICY_ROW_VERSION`.
    pub package: PackageKeyIdentity,   // Root package activation this lock decision covers.
    pub target: TargetProfile,         // Exact target profile this lock decision covers.
    pub rows: Vec<([u8; 32], String)>, // Canonical coordinate digest and readable meaning, in lock order.
}

/// A package service and method rejoined to their nominal declarations in checked source.
pub struct RuntimeServicePermission {
    pub service: crate::record::PackageReviewServiceIdentity,
    pub permission: crate::record::PackagePolicyTerminalPermission,
}

impl TerminalPermissionAcceptance {
    pub fn compare_runtime_permissions(
        &self,
        package: PackageKeyIdentity,
        target: TargetProfile,
        permissions: &[RuntimeServicePermission],
        assumptions: &[crate::record::PackagePolicyComponentAssumption],
    ) -> Result<(), Vec<Diagnostic>> {
        self.check_subject(package, target)?;
        let rows =
            crate::encoding::runtime_permission_rows(package, target, permissions, assumptions)
                .map_err(|reason| {
                    vec![Diagnostic::error(reason.to_string()).with_refusal_kind(
                        diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid,
                    )]
                })?;
        self.compare_rows(rows)
    }

    fn check_subject(
        &self,
        package: PackageKeyIdentity,
        target: TargetProfile,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.schema_version != PACKAGE_POLICY_ROW_VERSION {
            return Err(vec![
                Diagnostic::error(
                    "accepted runtime policy uses an obsolete schema; run omega packages update",
                )
                .with_refusal_kind(diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid),
            ]);
        }
        if package != self.package || target != self.target {
            return Err(vec![
                Diagnostic::error(
                    "policy package or target differs from the accepted root activation",
                )
                .with_refusal_kind(diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid),
            ]);
        }
        Ok(())
    }

    fn compare_rows(
        &self,
        rows: Vec<crate::record::PackagePolicyRow>,
    ) -> Result<(), Vec<Diagnostic>> {
        if rows.is_empty() && self.rows.is_empty() {
            return Ok(());
        }
        // Check unsorted locks linearly up to 8 rows, and only build a sorted index once we have more than 8 rows and an actual component assumption to look up.
        let self_is_sorted = self.rows.is_sorted();
        let mut sorted_accepted: Option<Vec<&([u8; 32], String)>> = None;
        let mut unaccepted_components = Vec::new();
        let mut collected = Vec::with_capacity(rows.len());
        for row in rows {
            if !row.kind().requires_runtime_consent() {
                continue;
            }
            let component = row.kind() == PackagePolicyRowKind::ComponentAssumption;
            let key = ::wire::digest_encoder::content_identity(row.key_bytes());
            let text = row.into_canonical_text();
            if component {
                let accepted = if self_is_sorted {
                    lookup_sorted_by(&self.rows, |(accepted_key, accepted_text)| {
                        accepted_key
                            .cmp(&key)
                            .then_with(|| accepted_text.as_str().cmp(text.as_str()))
                    })
                    .is_some()
                } else if self.rows.len() <= 8 {
                    self.rows.iter().any(|(accepted_key, accepted_text)| {
                        *accepted_key == key && accepted_text == &text
                    })
                } else {
                    let index = sorted_accepted.get_or_insert_with(|| {
                        let mut entries: Vec<_> = self.rows.iter().collect();
                        entries.sort_unstable();
                        entries
                    });
                    lookup_sorted_by(index, |(accepted_key, accepted_text)| {
                        accepted_key
                            .cmp(&key)
                            .then_with(|| accepted_text.as_str().cmp(text.as_str()))
                    })
                    .is_some()
                };
                if !accepted {
                    unaccepted_components.push(text.clone());
                }
            }
            collected.push((key, text));
        }
        let mut rows = collected;
        // A component's environmental premise is the consumer's decision
        // (component_publication.md, "Consumer acceptance and Build
        // attenuation"); name each one the lock does not hold exactly.
        if !unaccepted_components.is_empty() {
            return Err(unaccepted_components
                .into_iter()
                .map(|meaning| {
                    Diagnostic::error(format!(
                        "the consuming project has not accepted this independent component assumption; review it with omega packages update: {}",
                        meaning.trim_end()
                    )).with_refusal_kind(diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid)
                })
                .collect());
        }
        if rows.len() != self.rows.len() {
            return Err(vec![Diagnostic::error(
                "checked runtime policy differs from accepted root Product permissions and component assumptions; run omega packages update",
            ).with_refusal_kind(diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid)]);
        }
        if rows == self.rows {
            return Ok(());
        }
        let rows_is_sorted = rows.is_sorted();
        if rows.len() <= 1 || (self_is_sorted && rows_is_sorted) {
            return Err(vec![Diagnostic::error(
                "checked runtime policy differs from accepted root Product permissions and component assumptions; run omega packages update",
            ).with_refusal_kind(diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid)]);
        }
        if !rows_is_sorted {
            rows.sort_unstable();
        }
        if self_is_sorted {
            if rows != self.rows {
                return Err(vec![Diagnostic::error(
                    "checked runtime policy differs from accepted root Product permissions and component assumptions; run omega packages update",
                ).with_refusal_kind(diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid)]);
            }
            return Ok(());
        }
        let accepted = sorted_accepted.unwrap_or_else(|| {
            let mut entries: Vec<_> = self.rows.iter().collect();
            entries.sort_unstable();
            entries
        });
        if !rows.iter().eq(accepted) {
            return Err(vec![Diagnostic::error(
                "checked runtime policy differs from accepted root Product permissions and component assumptions; run omega packages update",
            ).with_refusal_kind(diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid)]);
        }
        Ok(())
    }
}

// Checks the first and last elements before binary-searching the interior so boundary hits and out-of-range keys exit in O(1).
fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::PackagePolicyRow;

    fn row(kind: PackagePolicyRowKind, key: u8, meaning: &str) -> PackagePolicyRow {
        PackagePolicyRow {
            kind,
            key_bytes: vec![key],
            canonical_bytes: Vec::new(),
            canonical_text: meaning.to_owned(),
            initial_requires_decision: true,
            audit_recommended_when_present: true,
        }
    }

    #[test]
    fn source_permission_comparison_holds_the_root_target_and_exact_method_authority() {
        use semantic_vocabulary::{TerminalAuthorityClass, TerminalAuthorityDisposition};
        let package = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let target = TargetProfile::LinuxX64;
        let mut acceptance = TerminalPermissionAcceptance {
            schema_version: PACKAGE_POLICY_ROW_VERSION,
            package,
            target,
            rows: vec![],
        };
        assert!(
            acceptance
                .compare_runtime_permissions(package, target, &[], &[])
                .is_ok()
        );
        let other = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        assert!(
            acceptance
                .compare_runtime_permissions(other, target, &[], &[])
                .is_err()
        );
        assert!(
            acceptance
                .compare_runtime_permissions(package, TargetProfile::WindowsX64, &[], &[])
                .is_err()
        );
        let nominal = |path: &str| crate::record::PackageReviewNominalIdentity {
            owner: crate::record::PackageReviewNominalOwner::Package(other),
            path: path.into(),
        };
        let permission = |class| RuntimeServicePermission {
            service: nominal("Console").into(),
            permission: crate::record::PackagePolicyTerminalPermission {
                requirement: nominal("Console::write"),
                permitted: TerminalAuthorityDisposition::from_classes([class]),
            },
        };
        let rows = [permission(TerminalAuthorityClass::ProcessOutput)];
        assert!(
            acceptance
                .compare_runtime_permissions(package, target, &rows, &[])
                .is_err()
        );
        acceptance.rows = crate::encoding::runtime_permission_rows(package, target, &rows, &[])
            .unwrap()
            .into_iter()
            .map(|row| {
                (
                    wire::digest_encoder::content_identity(row.key_bytes()),
                    row.into_canonical_text(),
                )
            })
            .collect();
        assert!(
            acceptance
                .compare_runtime_permissions(package, target, &rows, &[])
                .is_ok()
        );
        // The exact source that declares a service or its method is part of its
        // reviewed identity, independently of the package supplying its body.
        let toolchain = crate::record::PackageReviewNominalOwner::ToolchainSource(
            crate::record::PackageReviewToolchainSourceIdentity { digest: [2; 32] },
        );
        let mut other_service = permission(TerminalAuthorityClass::ProcessOutput);
        other_service.service.declaration.owner = toolchain;
        let mut other_method = permission(TerminalAuthorityClass::ProcessOutput);
        other_method.permission.requirement.owner = toolchain;
        for changed in [other_service, other_method] {
            assert!(
                acceptance
                    .compare_runtime_permissions(package, target, &[changed], &[])
                    .is_err()
            );
        }
        assert!(
            acceptance
                .compare_runtime_permissions(package, target, &[], &[])
                .is_err()
        );
        assert!(
            acceptance
                .compare_runtime_permissions(
                    package,
                    target,
                    &[permission(TerminalAuthorityClass::ProcessInput)],
                    &[],
                )
                .is_err()
        );
    }

    #[test]
    fn a_component_premise_requires_the_exact_receivers_decision_and_description_rows() {
        let root = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let donor = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let target = TargetProfile::LinuxX64;
        let mut premise = crate::record::PackagePolicyComponentAssumption {
            component: donor,
            assumption: [3; 32],
            bound_rows: vec!["physical mechanism 2 port write in verified closure a".into()],
        };
        let mut decision = TerminalPermissionAcceptance {
            schema_version: PACKAGE_POLICY_ROW_VERSION,
            package: root,
            target,
            rows: Vec::new(),
        };
        assert!(
            decision
                .compare_runtime_permissions(root, target, &[], std::slice::from_ref(&premise))
                .is_err()
        );
        decision.rows = crate::encoding::runtime_permission_rows(
            root,
            target,
            &[],
            std::slice::from_ref(&premise),
        )
        .unwrap()
        .into_iter()
        .map(|row| {
            (
                ::wire::digest_encoder::content_identity(row.key_bytes()),
                row.into_canonical_text(),
            )
        })
        .collect();
        assert!(
            decision
                .compare_runtime_permissions(root, target, &[], std::slice::from_ref(&premise))
                .is_ok()
        );
        assert!(
            decision
                .compare_runtime_permissions(donor, target, &[], std::slice::from_ref(&premise))
                .is_err()
        );
        assert!(
            decision
                .compare_runtime_permissions(
                    root,
                    TargetProfile::WindowsX64,
                    &[],
                    std::slice::from_ref(&premise)
                )
                .is_err()
        );
        premise.bound_rows = vec!["physical mechanism 2 port write in verified closure b".into()];
        assert!(
            decision
                .compare_runtime_permissions(root, target, &[], &[premise])
                .is_err()
        );
    }

    #[test]
    fn runtime_consent_matches_each_exact_coordinate_and_meaning_across_lock_order() {
        use PackagePolicyRowKind::{ComponentAssumption, TerminalPermission};
        let permission = row(TerminalPermission, 1, "terminal permission");
        let other_permission = row(TerminalPermission, 2, "second permission");
        let component = row(ComponentAssumption, 3, "component premise");
        let lock = TerminalPermissionAcceptance {
            schema_version: PACKAGE_POLICY_ROW_VERSION,
            package: PackageKeyIdentity::from_digest([1; 32]).unwrap(),
            target: TargetProfile::host(),
            rows: [&other_permission, &component, &permission]
                .map(|permission_row| {
                    (
                        wire::digest_encoder::content_identity(permission_row.key_bytes()),
                        permission_row.canonical_text().to_owned(),
                    )
                })
                .to_vec(),
        };
        let provisions = vec![
            component.clone(),
            permission.clone(),
            other_permission.clone(),
        ];
        assert!(lock.compare_rows(provisions.clone()).is_ok());
        let mut extra = provisions.clone();
        extra.push(row(PackagePolicyRowKind::Callable, 4, "regular callable"));
        assert!(lock.compare_rows(extra).is_ok());
        assert!(
            lock.compare_rows(vec![component.clone(), other_permission.clone()])
                .is_err()
        );
        for changed in [
            row(ComponentAssumption, 3, "different premise"),
            row(ComponentAssumption, 4, "component premise"),
        ] {
            let failure = lock
                .compare_rows(vec![
                    changed.clone(),
                    permission.clone(),
                    other_permission.clone(),
                ])
                .unwrap_err();
            assert_eq!(
                failure[0].refusal_kind,
                Some(diagnostics::RefusalKind::Package(
                    diagnostics::PackageRefusalKind::PermissionAcceptanceInvalid
                ))
            );
            assert!(failure[0].message.contains(changed.canonical_text()));
        }
    }
}
