//! Admit the toolchain declaration for the Build value the host issues.
//!
//! A Build script runs against one compiler-owned `BuildPlan` value: the host
//! builds it, hands the script `@mutable BuildPlan`, and decodes what the script left
//! in it by field. Two things must hold before that is sound.
//!
//! The first is the vocabulary the host decodes: the program declares the
//! toolchain's `BuildPlan` exactly once. Its deployment features and optimizations
//! must use the corresponding toolchain declarations.
//!
//! The second is that source cannot construct, store or return a `BuildPlan`
//! value of its own, because the host would decode a forged one as if it had
//! issued it. That rule belongs to `BuildPlan`'s declaration: its one `seal`
//! field is the toolchain's `BuildSeal`, which is not `[copy]`, in the
//! toolchain's domain that an access policy governs
//! ([access policies](../../../../../../../../wiki/spec/resources/access.md)). The
//! lowered-form checker admits no source issuer for such a domain and no
//! zero-established or literal value of a record holding one, so the only
//! `BuildPlan` a script holds is the one it was lent. That the declaration has
//! this shape is checked here; the checker judges the program against it.

use diagnostics::Diagnostic;

/// Source-free description of one field on the toolchain `BuildPlan` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildActivationFieldSummary {
    pub name: String,
    pub exact_toolchain_type: Option<String>,
    pub matches_storage_lifetime: bool,
}

/// Source-free summary of the toolchain `BuildPlan` declaration and prelude facets
/// used by [`super::BuildValueAdmission::admit_from_summary`] without `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BuildActivationSummary {
    pub build_plan_count: usize,
    pub storage_lifetime_count: usize,
    pub fields: Vec<BuildActivationFieldSummary>,
    pub seal_field_count: usize,
    pub seal_is_valid_issued_toolchain_seal: bool,
    pub has_identifier_field: bool,
    pub facets: Vec<String>,
}

pub(super) fn admit_toolchain_build_activation_from_summary(
    summary: &BuildActivationSummary,
) -> Result<(), Vec<Diagnostic>> {
    let refused = |message: String| {
        vec![
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildExecutionInvalid),
        ]
    };
    if summary.build_plan_count == 0 {
        return Err(refused(
            "Build evaluation requires the toolchain-provided BuildPlan declaration".into(),
        ));
    }
    if summary.build_plan_count > 1 {
        return Err(refused(
            "the program declares more than one toolchain Build activation".into(),
        ));
    }
    let require_field = |name: &str, expected_type: &str, needs_storage_lifetime: bool| {
        let mut fields = summary.fields.iter().filter(|field| field.name == name);
        let (Some(field), None) = (fields.next(), fields.next()) else {
            return Err(refused(format!(
                "toolchain BuildPlan must declare exactly one `{name}` field"
            )));
        };
        let exact = field.exact_toolchain_type.as_deref() == Some(expected_type)
            && (!needs_storage_lifetime || field.matches_storage_lifetime);
        if !exact {
            return Err(refused(format!(
                "toolchain BuildPlan.{name} must have the exact toolchain {expected_type} type"
            )));
        }
        Ok(())
    };
    require_field("x86_deployment_features", "X86DeploymentFeatures", false)?;
    require_field("optimizations", "Optimizations", false)?;
    if summary.storage_lifetime_count != 1 {
        return Err(refused(
            "toolchain BuildPlan must declare its storage lifetime".into(),
        ));
    }
    require_field("product", "BuildProduct", true)?;
    require_field("package_root", "BuildPackageRoot", false)?;
    require_field("directories", "BuildDirectories", false)?;
    if summary.seal_field_count != 1 {
        return Err(refused(
            "toolchain BuildPlan must declare exactly one `seal` field".into(),
        ));
    }
    if !summary.seal_is_valid_issued_toolchain_seal {
        return Err(refused(
            "toolchain BuildPlan.seal must be the toolchain BuildSeal, not `[copy]`, in the toolchain domain an access policy governs".into(),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn admit_from_summary_validates_build_plan_and_refuses_forgeries_without_typed_trees() {
        let valid_summary = BuildActivationSummary {
            build_plan_count: 1,
            storage_lifetime_count: 1,
            fields: vec![
                BuildActivationFieldSummary {
                    name: "x86_deployment_features".into(),
                    exact_toolchain_type: Some("X86DeploymentFeatures".into()),
                    matches_storage_lifetime: false,
                },
                BuildActivationFieldSummary {
                    name: "optimizations".into(),
                    exact_toolchain_type: Some("Optimizations".into()),
                    matches_storage_lifetime: false,
                },
                BuildActivationFieldSummary {
                    name: "product".into(),
                    exact_toolchain_type: Some("BuildProduct".into()),
                    matches_storage_lifetime: true,
                },
                BuildActivationFieldSummary {
                    name: "package_root".into(),
                    exact_toolchain_type: Some("BuildPackageRoot".into()),
                    matches_storage_lifetime: false,
                },
                BuildActivationFieldSummary {
                    name: "directories".into(),
                    exact_toolchain_type: Some("BuildDirectories".into()),
                    matches_storage_lifetime: false,
                },
            ],
            seal_field_count: 1,
            seal_is_valid_issued_toolchain_seal: true,
            has_identifier_field: true,
            facets: vec!["BuildLog".into(), "BuildTests".into()],
        };
        assert!(super::super::BuildValueAdmission::admit_from_summary(&valid_summary).is_ok());

        // Missing BuildPlan fails closed.
        let mut missing = valid_summary.clone();
        missing.build_plan_count = 0;
        assert!(super::super::BuildValueAdmission::admit_from_summary(&missing).is_err());

        // Forged seal fails closed.
        let mut forged = valid_summary.clone();
        forged.seal_is_valid_issued_toolchain_seal = false;
        let errors = super::super::BuildValueAdmission::admit_from_summary(&forged).unwrap_err();
        assert!(errors[0].message.contains("BuildSeal"), "{errors:?}");
    }
}
