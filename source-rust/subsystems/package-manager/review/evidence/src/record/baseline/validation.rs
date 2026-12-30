// Cross-component structural validation for `PackagePolicyBaseline`, without reconstructing compiler proofs or acceptance.

use crate::record::PackagePolicyBaseline;
use crate::record::PackagePolicyCallable;
use crate::record::PackagePolicyCallableRole;
use crate::record::PackagePolicyExternalBinding;
use crate::record::PackagePolicySemanticDependencyConsumer;
use crate::record::PackagePolicyTargetContext;
use crate::record::PackagePolicyTypeParameterKind;
use crate::record::PackageReviewCallableSupply;
use crate::record::PackageReviewNominalIdentity;
use crate::record::PackageReviewNominalOwner;
use crate::record::PackageReviewSemanticDependencyExposure;
use crate::record::PackageReviewServiceIdentity;
use crate::record::PackageReviewSymbolicBoundaryApplicationArgument;
use crate::record::validation::ordered;

impl PackagePolicyBaseline {
    pub fn validate_canonical_structure(&self) -> Result<(), &'static str> {
        if self.schema_version != crate::encoding::PACKAGE_POLICY_BASELINE_VERSION {
            return Err("unsupported package policy baseline version");
        }
        if self.callables.package != self.package
            || self.callables.target != self.target
            || self.selected_providers.package != self.package
            || self.selected_providers.target != self.target
            || self.terminal_permissions.package != self.package
            || self.terminal_permissions.target != self.target
            || self.representation.package != self.package
            || self.representation.target.profile().backend_profile() != self.target
        {
            return Err("package policy components disagree about package or target");
        }
        self.public_api.validate_canonical_structure(self.package)?;
        self.callables.validate_canonical_structure()?;
        self.selected_providers.validate_canonical_structure()?;
        for export in &self.selected_providers.exports {
            for (_, identity) in &export.members {
                if !self.find_callable(identity).is_some_and(|callable| {
                    callable.supply == crate::record::PackageReviewCallableSupply::CheckedBody
                }) {
                    return Err("exported provider member lacks a reviewed checked body");
                }
            }
        }
        self.terminal_permissions.validate_canonical_structure()?;
        self.representation.validate_canonical_structure()?;
        self.boundary_applications.validate_canonical_structure(
            self.package,
            self.target,
            &self.selected_providers,
            true,
        )?;
        self.symbolic_demands()?;
        for row in &self.native_bindings {
            row.validate(self.package, self.target)?;
        }
        if self
            .native_bindings
            .windows(2)
            .any(|pair| pair[0].key() >= pair[1].key())
        {
            return Err("native inventory repeats or reorders its exact producer/requirement");
        }
        ordered(&self.external_supplies)?;
        self.validate_external_associations()?;
        ordered(&self.dangerous_capabilities)?;
        ordered(&self.slack_uses)?;
        self.validated_semantic_dependencies_with_sorted_callables(true)?;
        ordered(&self.service_audits)?;
        ordered(&self.component_assumptions)?;
        for row in &self.component_assumptions {
            row.validate()?;
        }
        for service in &self.service_audits {
            service.validate_resolved()?;
        }
        for supply in &self.external_supplies {
            if supply.callable().owner() != PackageReviewNominalOwner::Package(self.package) {
                return Err("external policy callable belongs to another package");
            }
            let expected_target = match supply.target_context() {
                PackagePolicyTargetContext::TargetIndependent => self.target,
                PackagePolicyTargetContext::TargetMember { target } => {
                    target::TargetProfile::from_canonical_target_name(target)
                        .map_err(|_| "external policy has an uncatalogued authored target")?
                }
            };
            match supply.binding() {
                PackagePolicyExternalBinding::NormalizedImport { target, .. }
                | PackagePolicyExternalBinding::NormalizedSyscall { target, .. }
                    if target != expected_target.identity().as_str() =>
                {
                    return Err("external policy binding belongs to another target");
                }
                PackagePolicyExternalBinding::NormalizedImport { .. }
                | PackagePolicyExternalBinding::NormalizedSyscall { .. }
                | PackagePolicyExternalBinding::Syscall { .. }
                | PackagePolicyExternalBinding::CompilerIntrinsic => {}
            }
        }
        // Build a sorted union of exposed services once when >2 capabilities check >4 callables, avoiding repeated per-callable scans.
        let exposed_services =
            if self.dangerous_capabilities.len() > 2 && self.callables.callables.len() > 4 {
                let mut services: Vec<&PackageReviewServiceIdentity> = self
                    .callables
                    .callables
                    .iter()
                    .flat_map(PackagePolicyCallable::exposed_services)
                    .collect();
                if services.len() > 1 {
                    if !services.is_sorted() {
                        services.sort_unstable();
                    }
                    services.dedup();
                }
                Some(services)
            } else {
                None
            };
        // `dangerous_capabilities` and `service_audits` are both strictly sorted, so `audit_cursor` advances monotonically.
        let mut audit_cursor = 0usize;
        for authority in &self.dangerous_capabilities {
            authority.service.validate_resolved()?;
            if authority.class == crate::record::PackageReviewDangerousAuthorityClass::ConsumerAudit
            {
                let Some(offset) =
                    super::lookup_sorted(&self.service_audits[audit_cursor..], &authority.service)
                else {
                    return Err("consumer audit finding has no retained root policy registration");
                };
                audit_cursor += offset + 1;
            }
            let is_exposed = if let Some(services) = &exposed_services {
                super::lookup_sorted(services, &&authority.service).is_some()
            } else {
                self.callables
                    .callables
                    .iter()
                    .any(|callable| exposes_sorted(callable, &authority.service))
            };
            if !is_exposed {
                return Err("dangerous capability has no retained callable exposure");
            }
        }
        let mut last_slack_callable: Option<(
            &PackageReviewNominalIdentity,
            &PackagePolicyCallable,
        )> = None;
        // `slack_uses` and `dangerous_capabilities` are sorted by `(class, ...)`, so `class_cursor` slices each authority class once.
        let mut class_cursor = 0usize;
        let mut active_class_range: Option<(
            crate::record::PackageReviewDangerousAuthorityClass,
            usize,
            usize,
        )> = None;
        for slack in &self.slack_uses {
            slack.service.validate_resolved()?;
            let callable = match last_slack_callable {
                Some((last_identity, last_callable)) if *last_identity == slack.callable => {
                    last_callable
                }
                _ => {
                    let found = self
                        .find_callable(&slack.callable)
                        .ok_or("package policy relation refers to an absent callable")?;
                    last_slack_callable = Some((&slack.callable, found));
                    found
                }
            };
            if !callable
                .declared_service_reach()
                .is_some_and(|ceiling| super::lookup_sorted(ceiling, &slack.service).is_some())
                || !callable
                    .checked_service_reach()
                    .realized()
                    .is_some_and(|realized| {
                        super::lookup_sorted(realized, &slack.service).is_none()
                    })
            {
                return Err(
                    "internal compiler error: authority slack does not match the recorded limit and actual reach",
                );
            }
            let (class_start, class_end) = match active_class_range {
                Some((cached_class, start, end)) if cached_class == slack.class => (start, end),
                _ => {
                    let remaining = &self.dangerous_capabilities[class_cursor..];
                    let start = class_cursor
                        + super::first_sorted_index_by(remaining, |authority| {
                            authority.class < slack.class
                        });
                    let end = start
                        + super::first_sorted_index_by(
                            &self.dangerous_capabilities[start..],
                            |authority| authority.class == slack.class,
                        );
                    class_cursor = end;
                    active_class_range = Some((slack.class, start, end));
                    (start, end)
                }
            };
            if super::lookup_sorted_by(
                &self.dangerous_capabilities[class_start..class_end],
                |authority| authority.service.cmp(&slack.service),
            )
            .is_none()
            {
                return Err("authority slack has no matching dangerous capability");
            }
        }
        for request in &self.restricted_build_requests {
            if request.selected_target_profile != Some(self.target) {
                return Err("restricted build request belongs to another target activation");
            }
        }
        Ok(())
    }

    pub(crate) fn validated_semantic_dependencies(
        &self,
    ) -> Result<&[crate::record::PackagePolicySemanticDependency], &'static str> {
        if self.semantic_dependencies.is_empty() {
            return Ok(&self.semantic_dependencies);
        }
        let callables_sorted = self
            .callables
            .callables
            .windows(2)
            .all(|pair| pair[0].identity < pair[1].identity);
        self.validated_semantic_dependencies_with_sorted_callables(callables_sorted)
    }

    fn validated_semantic_dependencies_with_sorted_callables(
        &self,
        callables_sorted: bool,
    ) -> Result<&[crate::record::PackagePolicySemanticDependency], &'static str> {
        ordered(&self.semantic_dependencies)?;
        let mut last_callable: Option<&PackageReviewNominalIdentity> = None;
        let mut callable_cursor = 0usize;
        let mut previous_carried: Option<(
            &crate::record::PackageReviewNominalIdentity,
            source_provenance::PackageSourceConsumptionCommitment,
        )> = None;
        for dependency in &self.semantic_dependencies {
            use crate::record::{PackagePolicySemanticDependency, PackageReviewNominalOwner};
            dependency.dependency().validate_resolved()?;
            match dependency {
                PackagePolicySemanticDependency::Declaration {
                    consumer, exposure, ..
                } => match consumer {
                    PackagePolicySemanticDependencyConsumer::Callable(identity) => {
                        if last_callable != Some(identity) {
                            if callables_sorted {
                                let offset = super::lookup_sorted_by(
                                    &self.callables.callables[callable_cursor..],
                                    |callable| callable.identity.cmp(identity),
                                )
                                .ok_or("package policy relation refers to an absent callable")?;
                                callable_cursor += offset + 1;
                            } else if !self
                                .callables
                                .callables
                                .iter()
                                .any(|callable| &callable.identity == identity)
                            {
                                return Err("package policy relation refers to an absent callable");
                            }
                            last_callable = Some(identity);
                        }
                    }
                    PackagePolicySemanticDependencyConsumer::PackageImplementation => {
                        if *exposure
                            != PackageReviewSemanticDependencyExposure::PrivateImplementation
                        {
                            return Err("private package consumer claims public semantic exposure");
                        }
                    }
                },
                PackagePolicySemanticDependency::CarriedType {
                    dependency,
                    supplier_sources,
                    ..
                } => {
                    if !matches!(dependency.owner(), PackageReviewNominalOwner::Package(owner) if owner != self.package)
                    {
                        return Err(
                            "carried type requires a different package's checked source commitment",
                        );
                    }
                    // Carried rows are ordered by nominal owner and declaration.
                    if let Some((previous, commitment)) = previous_carried
                        && (previous == dependency
                            || (previous.owner() == dependency.owner()
                                && commitment != *supplier_sources))
                    {
                        return Err(
                            "carried types disagree about their supplier or repeat a declaration",
                        );
                    }
                    previous_carried = Some((dependency, *supplier_sources));
                }
            }
        }
        Ok(&self.semantic_dependencies)
    }

    /// Binary search over `self.callables.callables`; requires canonical identity ordering.
    pub(super) fn find_callable(
        &self,
        identity: &PackageReviewNominalIdentity,
    ) -> Option<&PackagePolicyCallable> {
        super::lookup_sorted_by(&self.callables.callables, |callable| {
            callable.identity.cmp(identity)
        })
        .map(|index| &self.callables.callables[index])
    }

    fn symbolic_demands(&self) -> Result<(), &'static str> {
        let mut last_producer: Option<(&PackageReviewNominalIdentity, &PackagePolicyCallable)> =
            None;
        for demand in &self.boundary_applications.demands {
            let producer = match last_producer {
                Some((last_identity, cached_producer))
                    if *last_identity == demand.producer_callable =>
                {
                    cached_producer
                }
                _ => {
                    let found = self
                        .find_callable(&demand.producer_callable)
                        .ok_or("symbolic demand has no exact retained producer callable")?;
                    last_producer = Some((&demand.producer_callable, found));
                    found
                }
            };
            if producer.role != PackagePolicyCallableRole::Public
                || producer.supply != PackageReviewCallableSupply::CheckedBody
            {
                return Err("symbolic demand producer is not a public checked body");
            }
            for argument in &demand.arguments {
                let PackageReviewSymbolicBoundaryApplicationArgument::TypeBinder {
                    producer_binder_ordinal,
                    ..
                } = argument;
                if !producer
                    .type_parameters
                    .get(*producer_binder_ordinal as usize)
                    .is_some_and(|parameter| {
                        matches!(parameter.kind, PackagePolicyTypeParameterKind::Type)
                    })
                {
                    return Err(
                        "internal compiler error: producer binder is not an exact saved type parameter",
                    );
                }
            }
            // Foreign operators belong to their own package's baseline and are checked by `validate_boundary_application_owners`.
            if demand.operator_coordinate.identity.owner
                == PackageReviewNominalOwner::Package(self.package)
            {
                super::boundary_owners::validate_demand(demand, self)?;
            }
        }
        Ok(())
    }
}

pub(super) fn exposes(
    callable: &PackagePolicyCallable,
    service: &PackageReviewServiceIdentity,
) -> bool {
    callable
        .exposed_services()
        .any(|candidate| candidate == service)
}

/// Binary-search exposure check for a callable whose service-reach slices have
/// already passed `PackagePolicyCallables::validate_canonical_structure`.
/// The ceiling includes both realized and concrete reach after validation.
fn exposes_sorted(
    callable: &PackagePolicyCallable,
    service: &PackageReviewServiceIdentity,
) -> bool {
    super::lookup_sorted(callable.published_service_reach(), service).is_some()
        || callable
            .unresolved_installation_reaches()
            .iter()
            .any(|row| super::lookup_sorted(row.upper_bound(), service).is_some())
        || callable
            .declared_synchronous_invocations()
            .into_iter()
            .flatten()
            .chain(callable.realized_synchronous_invocations())
            .any(|entry| entry.service() == Some(service))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::{
        PackagePolicyBoundaryApplications, PackagePolicyCallables, PackagePolicyCrash,
        PackagePolicyInferredCrash, PackagePolicyMutation, PackagePolicyPublicApi,
        PackagePolicyRepresentation, PackagePolicySelectedProviders,
        PackagePolicySemanticDependency, PackagePolicyServiceReachDependency,
        PackagePolicyTerminalPermissions, PackagePolicyTermination,
        PackageReviewCheckedServiceReach, PackageReviewCrashInterface,
        PackageReviewDangerousAuthority, PackageReviewDangerousAuthorityClass,
        PackageReviewDangerousAuthoritySlack, PackageReviewRepresentationArchitecture,
        PackageReviewRepresentationObjectFormat, PackageReviewRepresentationTarget,
        PackageReviewRepresentationTargetProfile, PackageReviewSemanticDependencyKind,
        PackageReviewWriteFrameCompleteness,
    };
    use semantic_vocabulary::PackageKeyIdentity;
    use target::TargetProfile;

    fn pkg(byte: u8) -> PackageKeyIdentity {
        PackageKeyIdentity::from_digest([byte; 32]).expect("non-zero package digest")
    }

    fn nominal(owner: PackageKeyIdentity, path: &str) -> PackageReviewNominalIdentity {
        PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(owner),
            path: path.to_string(),
        }
    }

    fn service(owner: PackageKeyIdentity, path: &str) -> PackageReviewServiceIdentity {
        PackageReviewServiceIdentity::from(nominal(owner, path))
    }

    fn callable(
        owner: PackageKeyIdentity,
        path: &str,
        declared: Vec<PackageReviewServiceIdentity>,
        realized: Vec<PackageReviewServiceIdentity>,
    ) -> PackagePolicyCallable {
        PackagePolicyCallable {
            identity: nominal(owner, path),
            role: PackagePolicyCallableRole::Public,
            target_context: PackagePolicyTargetContext::TargetIndependent,
            supply: PackageReviewCallableSupply::CheckedBody,
            type_parameters: vec![],
            lifetime_parameter_count: 0,
            conformance_bounds: vec![],
            conformances: vec![],
            operator_realizations: vec![],
            requirement_realizations: vec![],
            parameters: vec![],
            return_type: None,
            spelling: None,
            native_callback_parameters: vec![],
            contracts: vec![],
            declared_service_reach: crate::record::PackagePolicyServiceReach::Declared(declared),
            service_reach_dependency: PackagePolicyServiceReachDependency {
                concrete: vec![],
                parameters: vec![],
                members: vec![],
            },
            checked_service_reach: PackageReviewCheckedServiceReach::CheckedBody {
                realized,
                concrete: vec![],
            },
            unresolved_installation_reaches: vec![],
            declared_synchronous_invocations: Some(vec![]),
            realized_synchronous_invocations: vec![],
            capability_flows: vec![],
            reachable_capability_flows: vec![],
            checked_may_suspend: false,
            checked_may_block: false,
            declared_may_suspend: Some(false),
            declared_may_block: Some(false),
            declared_termination: Some(PackagePolicyTermination::NoGuarantee),
            checked_termination: PackagePolicyTermination::NoGuarantee,
            checked_crash: PackagePolicyCrash {
                interface: PackageReviewCrashInterface::PublishedCeiling,
                published: vec![],
                structural_runtime_requirements: None,
                inferred: PackagePolicyInferredCrash::Complete { causes: vec![] },
            },
            mutation: PackagePolicyMutation {
                completeness: PackageReviewWriteFrameCompleteness::Complete,
                paths: vec![],
            },
        }
    }

    fn baseline(
        owner: PackageKeyIdentity,
        callables: Vec<PackagePolicyCallable>,
    ) -> PackagePolicyBaseline {
        let target = TargetProfile::LinuxX64;
        PackagePolicyBaseline {
            schema_version: crate::encoding::PACKAGE_POLICY_BASELINE_VERSION,
            package: owner,
            target,
            public_api: PackagePolicyPublicApi {
                traits: vec![],
                conformances: vec![],
                propositions: vec![],
                consts: vec![],
                data: vec![],
                type_aliases: vec![],
                mathematical_definitions: vec![],
                domains: vec![],
                operators: vec![],
            },
            callables: PackagePolicyCallables {
                package: owner,
                target,
                callables,
            },
            selected_providers: PackagePolicySelectedProviders {
                boundary_grants: Vec::new(),
                exports: Vec::new(),
                package: owner,
                target,
                plans: vec![],
                families: vec![],
            },
            terminal_permissions: PackagePolicyTerminalPermissions {
                package: owner,
                target,
                services: vec![],
            },
            representation: PackagePolicyRepresentation {
                package: owner,
                target: PackageReviewRepresentationTarget {
                    profile: PackageReviewRepresentationTargetProfile::LinuxX64,
                    architecture: PackageReviewRepresentationArchitecture::X86_64,
                    object_format: PackageReviewRepresentationObjectFormat::Elf,
                    pointer_size: 8,
                    pointer_alignment: 8,
                },
                declarations: vec![],
                producer_availability: vec![],
                selected_availability: vec![],
                demands: vec![],
            },
            native_bindings: vec![],
            external_supplies: vec![],
            dangerous_capabilities: vec![],
            slack_uses: vec![],
            semantic_dependencies: vec![],
            boundary_applications: PackagePolicyBoundaryApplications {
                demands: vec![],
                realizations: vec![],
            },
            service_audits: vec![],
            restricted_build_requests: vec![],
            component_assumptions: vec![],
        }
    }

    #[test]
    fn recovery_requires_a_ceiling_even_for_an_empty_checked_body() {
        use crate::record::PackagePolicyServiceReach;
        let owner = pkg(1);
        let body = callable(owner, "main.omg::value", vec![], vec![]);
        let mut policy = baseline(owner, vec![body]);
        let declared = policy.canonical_bytes().unwrap();
        let recovered =
            PackagePolicyBaseline::recover_canonical(&declared, Default::default()).unwrap();
        assert_eq!(recovered, policy);
        assert_eq!(
            recovered.callables.callables[0].declared_service_reach(),
            Some([].as_slice())
        );

        policy.callables.callables[0].declared_service_reach =
            PackagePolicyServiceReach::Inferred(vec![]);
        let inferred = policy.canonical_bytes().unwrap();
        let recovered =
            PackagePolicyBaseline::recover_canonical(&inferred, Default::default()).unwrap();
        assert_eq!(recovered, policy);
        let callable = &recovered.callables.callables[0];
        assert!(callable.declared_service_reach().is_none());
        assert!(callable.published_service_reach().is_empty());
        let text = policy.canonical_text().unwrap();
        assert_eq!(
            PackagePolicyBaseline::recover_text_with_usage(&text, Default::default())
                .unwrap()
                .0,
            policy
        );

        // Only the origin differs. Replace it with the absent option tag and
        // remove the empty sequence so the rest of the evidence is intact.
        assert_eq!(declared.len(), inferred.len());
        let mut different = declared
            .iter()
            .zip(&inferred)
            .enumerate()
            .filter(|(_, (left, right))| left != right);
        let (offset, _) = different.next().unwrap();
        assert!(different.next().is_none());
        let mut missing = inferred;
        missing[offset] = 0;
        missing.drain(offset + 1..offset + 1 + size_of::<u64>());
        assert_eq!(
            PackagePolicyBaseline::recover_canonical(&missing, Default::default()),
            Err(crate::encoding::PackagePolicyRecoveryError::InvalidTag)
        );
    }

    #[test]
    fn only_an_authored_ceiling_can_be_wider_than_the_checked_body() {
        let owner = pkg(1);
        let declared = vec![service(owner, "main.omg::Read")];
        let body = callable(owner, "main.omg::value", declared.clone(), vec![]);
        let mut policy = baseline(owner, vec![body]);
        policy.validate_canonical_structure().unwrap();
        policy.callables.callables[0].declared_service_reach =
            crate::record::PackagePolicyServiceReach::Inferred(declared);
        let invalid = policy.canonical_bytes().unwrap();
        assert_eq!(
            PackagePolicyBaseline::recover_canonical(&invalid, Default::default()),
            Err(crate::encoding::PackagePolicyRecoveryError::InvalidValue)
        );
    }

    #[test]
    fn recovery_refuses_checked_services_outside_the_ceiling() {
        let owner = pkg(1);
        let read = service(owner, "main.omg::Read");
        let body = callable(
            owner,
            "main.omg::value",
            vec![read.clone()],
            vec![read.clone()],
        );
        let mut policy = baseline(owner, vec![body]);
        let valid = policy.canonical_bytes().unwrap();
        assert_eq!(
            PackagePolicyBaseline::recover_canonical(&valid, Default::default()).unwrap(),
            policy
        );

        policy.callables.callables[0].declared_service_reach =
            crate::record::PackagePolicyServiceReach::Inferred(vec![read]);
        let inferred = policy.canonical_bytes().unwrap();
        assert_eq!(
            PackagePolicyBaseline::recover_canonical(&inferred, Default::default()).unwrap(),
            policy
        );
        policy.callables.callables[0].declared_service_reach =
            crate::record::PackagePolicyServiceReach::Declared(vec![]);
        assert!(policy.validate_canonical_structure().is_err());
        let invalid = policy.canonical_bytes().unwrap();
        assert_eq!(
            PackagePolicyBaseline::recover_canonical(&invalid, Default::default()),
            Err(crate::encoding::PackagePolicyRecoveryError::InvalidValue)
        );
    }

    #[test]
    fn boundary_grants_retain_exact_methods_without_a_published_plan() {
        use crate::record::{PackagePolicyBoundaryGrant, PackagePolicyBoundaryGrantKind};
        let owner = pkg(1);
        let mut policy = baseline(owner, vec![]);
        let grant = |path: &str| PackagePolicyBoundaryGrant {
            issuer: nominal(owner, "build.omg::build"),
            kind: PackagePolicyBoundaryGrantKind::BoundaryRequirement,
            subject: nominal(owner, path),
            application: None,
        };
        policy.selected_providers.boundary_grants = vec![
            grant("main.omg::Bytes::allocate"),
            grant("main.omg::Bytes::release"),
        ];
        let bytes = policy.canonical_bytes().unwrap();
        let recovered =
            PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
        assert_eq!(recovered, policy);
        policy
            .selected_providers
            .boundary_grants
            .push(grant("main.omg::Bytes::release"));
        assert!(policy.validate_canonical_structure().is_err());
        policy.selected_providers.boundary_grants.pop();
        policy.selected_providers.boundary_grants[0].issuer = nominal(pkg(2), "build.omg::build");
        assert!(policy.validate_canonical_structure().is_err());
    }

    #[test]
    fn independent_provider_export_round_trip_and_tampering() {
        let owner = pkg(1);
        let body = callable(owner, "main.omg::Writer::value", vec![], vec![]);
        let export = crate::record::PackagePolicyProviderExport {
            service: service(pkg(2), "api.omg::Output"),
            provider: nominal(owner, "main.omg::Writer"),
            members: vec![("Output::value".into(), body.identity.clone())],
        };
        let mut policy = baseline(owner, vec![body]);
        policy.selected_providers.exports.push(export.clone());
        let mut bytes = policy.canonical_bytes().unwrap();
        let recovered =
            PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
        assert_eq!(recovered, policy);
        assert!(recovered.selected_providers.plans.is_empty());
        let offset = bytes
            .windows(b"Output::value".len())
            .position(|window| window == b"Output::value")
            .unwrap();
        bytes[offset + 8] = b'x';
        assert!(PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).is_err());
        policy.selected_providers.exports.push(export.clone());
        assert!(policy.validate_canonical_structure().is_err());
        policy.selected_providers.exports.pop();
        policy.selected_providers.exports[0].members[0].0 = "Foreign::value".into();
        assert!(policy.validate_canonical_structure().is_err());
        policy.selected_providers.exports[0] = export.clone();
        policy.selected_providers.exports[0]
            .members
            .push(export.members[0].clone());
        assert!(policy.validate_canonical_structure().is_err());
        policy.selected_providers.exports[0].members.clear();
        assert!(policy.validate_canonical_structure().is_err());
        policy.selected_providers.exports[0] = export.clone();
        policy.selected_providers.exports[0].provider.owner =
            PackageReviewNominalOwner::Package(pkg(3));
        assert!(policy.validate_canonical_structure().is_err());
        policy.selected_providers.exports[0] = export;
        policy.callables.callables.clear();
        assert!(policy.validate_canonical_structure().is_err());
    }

    #[test]
    fn semantic_dependencies_monotonic_cursor_and_slack_class_ranges() {
        let owner = pkg(1);
        let dep_pkg = pkg(2);
        let svc_fs = service(dep_pkg, "sys::Fs");
        let svc_net = service(dep_pkg, "sys::Net");

        let c_a = callable(owner, "m::a", vec![svc_fs.clone(), svc_net.clone()], vec![]);
        let c_b = callable(owner, "m::b", vec![], vec![]);
        let c_c = callable(owner, "m::c", vec![svc_net.clone()], vec![]);

        let mut policy = baseline(owner, vec![c_a, c_b, c_c]);
        let mut deps = vec![
            PackagePolicySemanticDependency::Declaration {
                consumer: PackagePolicySemanticDependencyConsumer::Callable(nominal(owner, "m::a")),
                dependency: nominal(dep_pkg, "dep::T1"),
                exposure: PackageReviewSemanticDependencyExposure::PublicInterface,
                kind: PackageReviewSemanticDependencyKind::NominalIdentity,
            },
            PackagePolicySemanticDependency::Declaration {
                consumer: PackagePolicySemanticDependencyConsumer::Callable(nominal(owner, "m::a")),
                dependency: nominal(dep_pkg, "dep::T2"),
                exposure: PackageReviewSemanticDependencyExposure::PrivateImplementation,
                kind: PackageReviewSemanticDependencyKind::Layout,
            },
            PackagePolicySemanticDependency::Declaration {
                consumer: PackagePolicySemanticDependencyConsumer::Callable(nominal(owner, "m::c")),
                dependency: nominal(dep_pkg, "dep::T1"),
                exposure: PackageReviewSemanticDependencyExposure::PublicInterface,
                kind: PackageReviewSemanticDependencyKind::NominalIdentity,
            },
            PackagePolicySemanticDependency::Declaration {
                consumer: PackagePolicySemanticDependencyConsumer::PackageImplementation,
                dependency: nominal(dep_pkg, "dep::T3"),
                exposure: PackageReviewSemanticDependencyExposure::PrivateImplementation,
                kind: PackageReviewSemanticDependencyKind::OwnershipBehavior,
            },
        ];
        deps.sort();
        policy.semantic_dependencies = deps;

        policy.dangerous_capabilities = vec![
            PackageReviewDangerousAuthority {
                class: PackageReviewDangerousAuthorityClass::Filesystem,
                service: svc_fs.clone(),
            },
            PackageReviewDangerousAuthority {
                class: PackageReviewDangerousAuthorityClass::Network,
                service: svc_net.clone(),
            },
        ];
        policy.dangerous_capabilities.sort();
        policy.slack_uses = vec![
            PackageReviewDangerousAuthoritySlack {
                class: PackageReviewDangerousAuthorityClass::Filesystem,
                callable: nominal(owner, "m::a"),
                service: svc_fs,
            },
            PackageReviewDangerousAuthoritySlack {
                class: PackageReviewDangerousAuthorityClass::Network,
                callable: nominal(owner, "m::a"),
                service: svc_net.clone(),
            },
            PackageReviewDangerousAuthoritySlack {
                class: PackageReviewDangerousAuthorityClass::Network,
                callable: nominal(owner, "m::c"),
                service: svc_net,
            },
        ];
        policy.slack_uses.sort();

        assert!(policy.validate_canonical_structure().is_ok());
        assert_eq!(policy.validated_semantic_dependencies().unwrap().len(), 4);

        // Unsorted callables fallback must still succeed when all consumers exist.
        policy.callables.callables.reverse();
        assert_eq!(policy.validated_semantic_dependencies().unwrap().len(), 4);

        // Missing callable consumer must be rejected in both sorted and unsorted paths.
        policy
            .callables
            .callables
            .sort_by(|left_requirement, right_requirement| {
                left_requirement.identity.cmp(&right_requirement.identity)
            });
        policy
            .semantic_dependencies
            .push(PackagePolicySemanticDependency::Declaration {
                consumer: PackagePolicySemanticDependencyConsumer::Callable(nominal(owner, "m::z")),
                dependency: nominal(dep_pkg, "dep::T1"),
                exposure: PackageReviewSemanticDependencyExposure::PublicInterface,
                kind: PackageReviewSemanticDependencyKind::NominalIdentity,
            });
        policy.semantic_dependencies.sort();
        assert!(policy.validated_semantic_dependencies().is_err());
        policy.callables.callables.reverse();
        assert!(policy.validated_semantic_dependencies().is_err());
    }
}
