// Cross-component structural validation for `PackagePolicyBaseline`, without
// compiler or acceptance reconstruction.
//
// Foreign operator declarations belong to their own package's baseline, so this
// aggregate checks their qualified coordinate and delegates local operator
// demand validation to `boundary_owners::validate_demand`.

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
        self.public_api
            .type_aliases_for_version(self.schema_version)?;
        self.public_api
            .mathematical_definitions_for_version(self.schema_version)?;
        for domain in &self.public_api.domains {
            domain.requirements_for_version(self.schema_version)?;
            domain.access_plan_for_version(self.schema_version)?;
            domain.uses_for_version(self.schema_version)?;
        }
        self.public_api.validate_canonical_structure(self.package)?;
        if self.schema_version < self.callables.minimum_reach_schema() {
            return Err(
                "this package policy version cannot record the callable's service reach dependencies",
            );
        }
        self.callables.validate_canonical_structure()?;
        self.selected_providers.validate_canonical_structure()?;
        if self.schema_version < crate::encoding::BASELINE_WITH_PROVIDER_APPLICATION_GRANTS
            && self.selected_providers.has_application_grants()
        {
            return Err("this package policy version cannot record provider application grants");
        }
        if self.schema_version < crate::encoding::BASELINE_WITH_APPLIED_PROVIDERS
            && self.selected_providers.has_applied_providers()
        {
            return Err("this package policy version cannot record applied providers");
        }
        self.terminal_permissions.validate_canonical_structure()?;
        if self.schema_version < crate::encoding::BASELINE_WITH_NETWORK_AUTHORITY
            && self.terminal_permissions.has_network_authority()
        {
            return Err("this package policy version cannot record physical network authority");
        }
        self.representation.validate_canonical_structure()?;
        self.boundary_applications.validate_canonical_structure(
            self.package,
            self.target,
            &self.selected_providers,
            true,
        )?;
        self.symbolic_demands()?;
        for row in &self.native_bindings {
            if self.schema_version < crate::encoding::BASELINE_WITH_UNUSED_GENERIC_IMPORTS
                && matches!(
                    row.application,
                    crate::record::PackagePolicyNativeApplication::UnusedGeneric { .. }
                )
            {
                return Err("this package policy version cannot record unused generic imports");
            }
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
                _ => {}
            }
        }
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
        let mut audit_cursor = 0usize;
        for authority in &self.dangerous_capabilities {
            authority.service.validate_resolved()?;
            if authority.class == crate::record::PackageReviewDangerousAuthorityClass::ConsumerAudit
            {
                let Ok(offset) =
                    self.service_audits[audit_cursor..].binary_search(&authority.service)
                else {
                    return Err("consumer audit finding has no retained root policy registration");
                };
                audit_cursor += offset + 1;
            }
            let is_exposed = if let Some(services) = &exposed_services {
                services.binary_search(&&authority.service).is_ok()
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
                .is_some_and(|ceiling| ceiling.binary_search(&slack.service).is_ok())
                || !callable
                    .checked_service_reach()
                    .realized()
                    .is_some_and(|realized| realized.binary_search(&slack.service).is_err())
            {
                return Err(
                    "internal compiler error: authority slack does not match the recorded limit and actual reach",
                );
            }
            if self
                .dangerous_capabilities
                .binary_search_by(|authority| {
                    authority
                        .class
                        .cmp(&slack.class)
                        .then_with(|| authority.service.cmp(&slack.service))
                })
                .is_err()
            {
                return Err("authority slack has no matching dangerous capability");
            }
        }
        for request in &self.restricted_build_requests {
            if self.schema_version < crate::encoding::BASELINE_WITH_PATH_PROGRAM_LAUNCH
                && matches!(
                    request.operation,
                    build_consent::RestrictedBuildOperation::ProgramLaunch(_)
                )
            {
                return Err(
                    "this package policy version cannot record path-based program launches",
                );
            }
            if self.schema_version < crate::encoding::BASELINE_WITH_DATAGRAM_REPLIES
                && matches!(
                    request.operation,
                    build_consent::RestrictedBuildOperation::ReceiveDatagram { .. }
                )
            {
                return Err("this package policy version cannot record datagram receives");
            }
            if self.schema_version < crate::encoding::BASELINE_WITH_NETWORK_REQUESTS
                && matches!(
                    request.operation,
                    build_consent::RestrictedBuildOperation::SendDatagram { .. }
                )
            {
                return Err("this package policy version cannot record network requests");
            }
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
                        self.callable(identity, callables_sorted)?;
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
                    if self.schema_version < crate::encoding::BASELINE_WITH_CARRIED_TYPES
                        || !matches!(dependency.owner(), PackageReviewNominalOwner::Package(owner) if owner != self.package)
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
        self.callables
            .callables
            .binary_search_by(|callable| callable.identity.cmp(identity))
            .ok()
            .map(|index| &self.callables.callables[index])
    }

    fn callable(
        &self,
        identity: &PackageReviewNominalIdentity,
        callables_sorted: bool,
    ) -> Result<(), &'static str> {
        let present = if callables_sorted {
            self.find_callable(identity).is_some()
        } else {
            self.callables
                .callables
                .iter()
                .any(|callable| &callable.identity == identity)
        };
        if present {
            Ok(())
        } else {
            Err("package policy relation refers to an absent callable")
        }
    }

    fn symbolic_demands(&self) -> Result<(), &'static str> {
        for demand in &self.boundary_applications.demands {
            let producer = self
                .find_callable(&demand.producer_callable)
                .ok_or("symbolic demand has no exact retained producer callable")?;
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
fn exposes_sorted(
    callable: &PackagePolicyCallable,
    service: &PackageReviewServiceIdentity,
) -> bool {
    callable
        .published_service_reach()
        .is_some_and(|services| services.binary_search(service).is_ok())
        || callable
            .checked_service_reach()
            .realized()
            .is_some_and(|services| services.binary_search(service).is_ok())
        || callable
            .checked_service_reach()
            .concrete()
            .is_some_and(|services| services.binary_search(service).is_ok())
        || callable
            .unresolved_installation_reaches()
            .iter()
            .any(|row| row.upper_bound().binary_search(service).is_ok())
        || callable
            .declared_synchronous_invocations()
            .into_iter()
            .flatten()
            .chain(callable.realized_synchronous_invocations())
            .any(|entry| entry.service() == Some(service))
}
