use build_providers::acceptance::{
    AcceptedSemanticBinding, AcceptedSemanticBindingRole, ServiceTerminalAuthorityPermission,
};
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicyTerminalPermission, PackageReviewNominalIdentity, PackageReviewNominalOwner,
    PackageReviewToolchainSourceIdentity,
};
use semantic_vocabulary::{TerminalAuthorityDisposition, provider_identity::ServiceSchemaDigest};
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::{
    TypedTrees, trait_definition::TraitDefinition,
};

/// Source-free metadata describing one checked Product boundary service candidate
/// so review and locked execution can match `AcceptedSemanticBinding` without `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedServiceCandidate {
    pub declaration_path: String,
    pub is_boundary: bool,
    pub in_product_scope: bool,
    pub is_process_exit_service: bool,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
}

/// Source-free matcher for [`AcceptedSemanticBinding`] over checked Product
/// service candidates without requiring `TypedTrees`.
pub fn reviewed_service_declaration_from<T>(
    candidates: impl IntoIterator<Item = (T, ReviewedServiceCandidate)>,
    binding: &AcceptedSemanticBinding,
) -> Result<T, Vec<Diagnostic>> {
    let path = binding.declaration_path();
    let mut matched = candidates
        .into_iter()
        .filter(|(_, candidate)| {
            candidate.is_boundary
                && candidate.in_product_scope
                && candidate.declaration_path == path
                && if binding.role() == AcceptedSemanticBindingRole::ProcessExitExitProcessI32 {
                    candidate.is_process_exit_service
                } else {
                    candidate.package == Some(binding.package())
                }
        })
        .map(|(value, _)| value);
    match (matched.next(), matched.next()) {
        (Some(service), None) => Ok(service),
        _ => Err(vec![
            Diagnostic::error(format!(
                "no unique checked Product service declaration for `{path}`"
            ))
            .with_refusal_kind(diagnostics::DriverRefusalKind::RuntimeConsentInvalid),
        ]),
    }
}

/// Source-free nominal coordinate validator matching [`reviewed_nominal_identity`]
/// without requiring `TypedTrees`.
pub fn reviewed_nominal_identity_from(
    owner: PackageReviewNominalOwner,
    path: String,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    if path.is_empty() {
        return Err(vec![
            Diagnostic::error(
                "cannot identify the accepted declaration: declaration without a stable path",
            )
            .with_refusal_kind(diagnostics::DriverRefusalKind::RuntimeConsentInvalid),
        ]);
    }
    Ok(PackageReviewNominalIdentity { owner, path })
}

/// Review and locked execution resolve the same Product declaration. Core declares
/// ProcessExit even when a dependency supplies its selected implementation.
#[cfg(feature = "legacy-typed-trees")]
pub fn reviewed_service_declaration<'a>(
    source: &'a TypedTrees,
    binding: &AcceptedSemanticBinding,
) -> Result<&'a TraitDefinition, Vec<Diagnostic>> {
    reviewed_service_declaration_from(
        source.traits().iter().map(|service| {
            (
                service,
                ReviewedServiceCandidate {
                    declaration_path: source.symbols.display_path(service.symbol, "::"),
                    is_boundary: service.is_boundary,
                    in_product_scope: source.symbols.symbol_is_in_dependency_scope(
                        service.symbol,
                        source_provenance::DependencyScope::Product,
                    ),
                    is_process_exit_service: source.core_vocabulary(service.symbol)
                        == Some(language_core::core_vocabulary::CoreVocabulary::ProcessExitService),
                    package: source.symbols.symbol_package_identity(service.symbol),
                },
            )
        }),
        binding,
    )
}

/// The nominal coordinate recorded at review and re-derived from the locked
/// program. Package review supplies its prepared, source-local digest roster.
#[cfg(feature = "legacy-typed-trees")]
pub fn reviewed_nominal_identity(
    source: &TypedTrees,
    symbol: symbols::SymbolHandle,
    toolchain_digest: impl FnOnce(&source_admission::SourceFile) -> Result<[u8; 32], String>,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let unavailable = |reason: &str| {
        vec![
            Diagnostic::error(format!(
                "cannot identify the accepted declaration: {reason}"
            ))
            .with_refusal_kind(diagnostics::DriverRefusalKind::RuntimeConsentInvalid),
        ]
    };
    let symbols = &source.symbols;
    if !symbols.symbols().nodes().is_valid(symbol) {
        return Err(unavailable(
            "internal compiler error: stale named declaration",
        ));
    }
    let owner = if let Some(package) = symbols.symbol_package_identity(symbol) {
        PackageReviewNominalOwner::Package(package)
    } else {
        let file = symbols
            .symbol_provenance_source_span(symbol)
            .and_then(|span| symbols.source_file(span))
            .filter(|file| file.origin.is_toolchain())
            .ok_or_else(|| unavailable("declaration without package or toolchain custody"))?;
        PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
            digest: toolchain_digest(file).map_err(|reason| unavailable(&reason))?,
        })
    };
    let path = source
        .authored_declaration_path(symbol)
        .map_err(|reason| unavailable(&reason))?;
    reviewed_nominal_identity_from(owner, path)
}

/// The receiving target checks both package-supplied permissions and the
/// physical operations implementing them. Only supplied permissions appear in
/// a package lock. Each one must have its exact authority on this target.
pub struct RealizedServicePermissions<'a> {
    rows: Vec<(
        ServiceSchemaDigest,
        &'a str,
        &'a TerminalAuthorityDisposition,
    )>,
}

impl<'a> RealizedServicePermissions<'a> {
    pub fn new(
        rows: &'a [ServiceTerminalAuthorityPermission],
        identities: &'a terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, &'static str> {
        let mut realized = Vec::with_capacity(rows.len());
        for row in rows {
            let requirement = identities
                .text(row.requirement_identity())
                .filter(|name| !name.is_empty())
                .ok_or("permission is missing its requirement ID")?;
            realized.push((row.service_schema(), requirement, row.permitted()));
        }
        realized.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
        if realized
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0 && pair[0].1 == pair[1].1)
        {
            return Err("requirement has duplicate receiver permissions");
        }
        Ok(Self { rows: realized })
    }

    pub fn supplied_requirement<'binding>(
        &self,
        binding: &'binding AcceptedSemanticBinding,
        grant: &ServiceTerminalAuthorityPermission,
    ) -> Result<&'binding str, &'static str> {
        if grant.service_schema() != binding.normalized_schema_digest() {
            return Err("a receiver permission names a different service schema");
        }
        let requirement = binding
            .terminal_authority_permission_identities()
            .text(grant.requirement_identity())
            .filter(|name| !name.is_empty())
            .ok_or("a supplied receiver permission has no requirement identity")?;
        let realized = lookup_realized_permission(&self.rows, grant.service_schema(), requirement);
        if realized != Some(grant.permitted()) {
            return Err(
                "the selected target does not realize the supplied requirement's exact disposition",
            );
        }
        Ok(requirement)
    }
}

fn lookup_realized_permission<'a>(
    rows: &[(
        ServiceSchemaDigest,
        &'a str,
        &'a TerminalAuthorityDisposition,
    )],
    target_schema: ServiceSchemaDigest,
    target_requirement: &str,
) -> Option<&'a TerminalAuthorityDisposition> {
    let compare = |&(schema, req, _): &(
        ServiceSchemaDigest,
        &'a str,
        &'a TerminalAuthorityDisposition,
    )| {
        schema
            .cmp(&target_schema)
            .then_with(|| req.cmp(target_requirement))
    };
    let (first, rest) = rows.split_first()?;
    match compare(first) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(first.2),
        std::cmp::Ordering::Less => {}
    }
    let (last, middle) = rest.split_last()?;
    match compare(last) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(last.2),
        std::cmp::Ordering::Greater => {}
    }
    middle
        .binary_search_by(compare)
        .ok()
        .map(|slot| middle[slot].2)
}

/// Project scoped, verified supplier premises into the same rows for review and execution.
pub(super) fn component_assumptions<'a>(
    components: impl IntoIterator<
        Item = (
            semantic_vocabulary::PackageKeyIdentity,
            &'a component_description::VerifiedComponent,
        ),
    >,
) -> Result<Vec<review_evidence::record::PackagePolicyComponentAssumption>, Vec<Diagnostic>> {
    let mut rows = Vec::new();
    for (component, verified) in components {
        for (assumption, bound_rows) in verified.assumption_rows().map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::DriverRefusalKind::RuntimeConsentInvalid),
            ]
        })? {
            rows.push(review_evidence::record::PackagePolicyComponentAssumption {
                component,
                assumption,
                bound_rows,
            });
        }
    }
    rows.sort();
    Ok(rows)
}

pub(super) fn compare(
    accepted: &review_evidence::permission_acceptance::TerminalPermissionAcceptance,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
    program: &native_compiler::NativeProgram,
    components: &[review_evidence::record::PackagePolicyComponentAssumption],
    bindings: &[build_providers::acceptance::AcceptedSemanticBinding],
    declarations: &source_compiler::RuntimePermissionDeclarations,
) -> Result<(), Vec<Diagnostic>> {
    let package = package.ok_or_else(|| {
        vec![Diagnostic::error(
            "locked runtime permission comparison requires the source Product's package identity",
        ).with_refusal_kind(diagnostics::DriverRefusalKind::RuntimeConsentInvalid)]
    })?;
    let proposal = program.native_realization_proposal();
    // The locked source and target were checked before this Build ran. Its root grants
    // still have to name providers selected by this execution of the Build.
    let grants = declarations.root_provider_grants(package)?;
    super::selected_provider_grants(
        &proposal.providers().selection,
        grants,
        proposal.target_profile(),
        program.semantic_module(),
        || Ok(proposal.providers().native_bindings.inputs()),
    )
    .map_err(|error| vec![error])?;
    let mut rows = Vec::new();
    let error = |reason: &str| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::DriverRefusalKind::RuntimeConsentInvalid),
        ]
    };
    let realized = RealizedServicePermissions::new(
        proposal.package_terminal_authority_permissions(),
        proposal.package_terminal_authority_permission_identities(),
    )
    .map_err(error)?;
    let nominal = |identity: &source_compiler::representations::RuntimeNominalIdentity| {
        let owner = match identity.owner {
            source_compiler::representations::RuntimeNominalOwner::Package(package) => {
                PackageReviewNominalOwner::Package(package)
            }
            source_compiler::representations::RuntimeNominalOwner::ToolchainSource(digest) => {
                PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
                    digest,
                })
            }
        };
        PackageReviewNominalIdentity {
            owner,
            path: identity.path.clone(),
        }
    };
    for binding in bindings
        .iter()
        .filter(|binding| !binding.terminal_authority_permissions().is_empty())
    {
        let service = declarations.service_declaration(
            binding.declaration_path(),
            binding.package(),
            binding.role() == AcceptedSemanticBindingRole::ProcessExitExitProcessI32,
        )?;
        let service_identity = nominal(service.identity()?);
        for grant in binding.terminal_authority_permissions() {
            let callable = realized
                .supplied_requirement(binding, grant)
                .map_err(error)?;
            let requirement =
                nominal(service.requirement_identity(callable, binding.declaration_path())?);
            rows.push(
                review_evidence::permission_acceptance::RuntimeServicePermission {
                    service: service_identity.clone().into(),
                    permission: PackagePolicyTerminalPermission {
                        requirement,
                        permitted: grant.permitted().clone(),
                    },
                },
            );
        }
    }
    accepted.compare_runtime_permissions(package, proposal.target_profile(), &rows, components)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        PackageKeyIdentity, TerminalAuthorityClass, provider_identity::ProviderPlanDigest,
    };

    #[test]
    fn the_exit_implementation_cannot_satisfy_the_supplied_exit_permission() {
        let schema = ServiceSchemaDigest::from_digest([1; 32]);
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let exit = identities.intern("ProcessExit::exit_process");
        let primitive = identities.intern("ProcessExitPrimitive");
        let identities = identities.build();
        let termination = TerminalAuthorityDisposition::from_classes([
            TerminalAuthorityClass::ProcessTermination,
        ]);
        let grant = ServiceTerminalAuthorityPermission::new(schema, exit, termination.clone());
        let provider = AcceptedSemanticBinding::new(
            AcceptedSemanticBindingRole::ProcessExitExitProcessI32,
            PackageKeyIdentity::from_digest([2; 32]).unwrap(),
            "ProcessExit",
            schema,
            ProviderPlanDigest::from_digest([3; 32]),
        )
        .unwrap()
        .with_terminal_authority_permissions(vec![grant.clone()], &identities)
        .unwrap();
        let supplied = &provider.terminal_authority_permissions()[0];
        let implementation =
            ServiceTerminalAuthorityPermission::new(schema, primitive, termination.clone());
        let rows = [implementation.clone(), grant.clone()];
        let realized = RealizedServicePermissions::new(&rows, &identities).unwrap();
        assert_eq!(
            realized.supplied_requirement(&provider, supplied),
            Ok("ProcessExit::exit_process")
        );
        for substituted in [
            implementation,
            ServiceTerminalAuthorityPermission::new(
                ServiceSchemaDigest::from_digest([4; 32]),
                exit,
                termination,
            ),
            ServiceTerminalAuthorityPermission::new(
                schema,
                exit,
                TerminalAuthorityDisposition::from_classes([]),
            ),
        ] {
            let rows = [substituted];
            let realized = RealizedServicePermissions::new(&rows, &identities).unwrap();
            assert!(realized.supplied_requirement(&provider, supplied).is_err());
        }
        assert!(RealizedServicePermissions::new(&[grant.clone(), grant], &identities).is_err());
    }
}

#[cfg(test)]
mod source_free_tests {
    use super::*;

    #[test]
    fn source_free_reviewed_service_and_nominal_identity_match_and_fail_closed() {
        let pkg = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32])
            .expect("nonzero package key");
        let other_pkg = semantic_vocabulary::PackageKeyIdentity::from_digest([8; 32])
            .expect("nonzero other package key");
        let binding = AcceptedSemanticBinding::new(
            AcceptedSemanticBindingRole::ConsoleIo,
            pkg,
            "system::Clock",
            ServiceSchemaDigest::from_digest([1; 32]),
            semantic_vocabulary::provider_identity::ProviderPlanDigest::from_digest([2; 32]),
        )
        .expect("valid accepted semantic binding");
        let candidates = vec![
            (
                1u32,
                ReviewedServiceCandidate {
                    declaration_path: "system::Clock".to_owned(),
                    is_boundary: true,
                    in_product_scope: true,
                    is_process_exit_service: false,
                    package: Some(pkg),
                },
            ),
            (
                2u32,
                ReviewedServiceCandidate {
                    declaration_path: "system::Clock".to_owned(),
                    is_boundary: true,
                    in_product_scope: true,
                    is_process_exit_service: false,
                    package: Some(other_pkg),
                },
            ),
        ];
        assert_eq!(
            reviewed_service_declaration_from(candidates, &binding).unwrap(),
            1u32
        );

        let missing = reviewed_service_declaration_from(
            Vec::<(u32, ReviewedServiceCandidate)>::new(),
            &binding,
        );
        assert!(missing.is_err());

        let nominal = reviewed_nominal_identity_from(
            PackageReviewNominalOwner::Package(pkg),
            "system::Clock".to_owned(),
        )
        .expect("valid nominal identity");
        assert_eq!(nominal.path, "system::Clock");
        assert!(
            reviewed_nominal_identity_from(PackageReviewNominalOwner::Package(pkg), String::new())
                .is_err()
        );
    }
}
