// Human-readable summary rendering of typed compiler policy findings for `omega packages`.
//
// We format declarations, dangerous authority, providers, representation demands,
// native execution, and `Unsafe` findings through `Names` (backed by
// `PackageDisplayIndex` so ambiguous package names print their digest). Detailed
// rendering for callables, domains, and native bindings is split into submodules,
// and when `verbose` (`--details`) is set we append the complete canonical policy
// text produced by `review_evidence`.

use super::{Name, Output, PackageDisplayIndex};
use review_evidence::record::{
    PackagePolicyBaseline, PackagePolicyCallable, PackagePolicyRepresentation,
    PackagePolicySelectedProviders, PackagePolicyServiceMethod, PackageReviewCallableContract,
    PackageReviewNominalIdentity, PackageReviewServiceIdentity, PackageReviewSynchronousInvocation,
};
use std::fmt::{self, Write};

mod callables;
mod domains;
mod native;

pub(super) fn render(
    output: &mut Output,
    label: &str,
    policy: &PackagePolicyBaseline,
    packages: &PackageDisplayIndex<'_>,
    accepted_restricted_domains: &[[u8; 32]],
    verbose: bool,
) -> fmt::Result {
    writeln!(output, "{label}")?;
    let names = Names(packages);
    writeln!(
        output,
        "  public declarations: data {} traits {} conformances {} domains {} propositions {} constants {} operators {}; full shapes: --details",
        policy.public_data().len(),
        policy.public_traits().len(),
        policy.public_conformances().len(),
        policy.public_domains().len(),
        policy.public_propositions().len(),
        policy.public_consts().len(),
        policy.public_operators().len()
    )?;
    writeln!(
        output,
        "  public type aliases {}",
        policy.public_api().type_aliases.len()
    )?;
    for alias in &policy.public_api().type_aliases {
        writeln!(
            output,
            "    {} = {}",
            names.name(&alias.identity),
            alias.expansion.canonical()
        )?;
    }
    for definition in &policy.public_api().mathematical_definitions {
        writeln!(
            output,
            "  mathematical definition {} -> {}",
            names.name(&definition.identity),
            definition.result_type.canonical()
        )?;
    }
    for domain in policy.public_domains() {
        let was_restricted = !accepted_restricted_domains.is_empty()
            && review_evidence::encoding::domain_issuance_row_key(&domain.identity)
                .ok()
                .is_some_and(|key| {
                    let digest = crate::digest_encoder::content_identity(&key);
                    contains_sorted_digest(accepted_restricted_domains, &digest)
                });
        names.domain(output, domain, was_restricted)?;
    }
    for constant in policy.public_consts() {
        writeln!(output, "  constant {}", names.name(constant.identity()))?;
    }
    writeln!(
        output,
        "  callables {} (roles and supplies are compiler classifications)",
        policy.callables().callables().len()
    )?;
    for callable in policy.callables().callables() {
        names.callable(output, callable)?;
    }
    for interface in policy.public_traits() {
        writeln!(
            output,
            "  trait {} boundary {}",
            names.name(interface.identity()),
            interface.is_boundary()
        )?;
        for requirement in interface.requirements() {
            writeln!(
                output,
                "    requirement {} checked-reach unknown (requirement); default-realization {}",
                names.name(requirement.identity()),
                requirement.has_default_realization()
            )?;
            names.reach(
                output,
                "declared-reach",
                requirement.service_reach(),
                "not declared",
            )?;
            names.invocations(
                output,
                "declared-invocations",
                Some(requirement.synchronous_invocations()),
                "not declared",
            )?;
            writeln!(
                output,
                "    installation-bound {} suspend {} block {}",
                requirement.service_reach_is_installation_bound(),
                requirement.suspends(),
                requirement.blocks()
            )?;
            contracts(output, requirement.contracts())?;
        }
    }
    for operator in policy.public_operators() {
        writeln!(
            output,
            "  operator {} boundary {}; calling and authority application details: --details",
            names.name(operator.coordinate().identity()),
            operator.is_boundary()
        )?;
        contracts(output, operator.contracts())?;
    }
    critical_authority(output, &names, policy)?;
    writeln!(
        output,
        "  external-supplies {} (opaque executable assumptions)",
        policy.external_supplies().len() + policy.native_bindings().len()
    )?;
    for supply in policy.external_supplies() {
        writeln!(output, "    external {}", names.name(supply.callable()))?;
        writeln!(output, "    binding {:?}", supply.binding())?;
    }
    for binding in policy.native_bindings() {
        names.native_binding(output, binding)?;
    }
    names.providers(output, policy.selected_providers())?;
    writeln!(
        output,
        "  terminal-permission-services {}",
        policy.terminal_permissions().services().len()
    )?;
    for service in policy.terminal_permissions().services() {
        writeln!(output, "    service {}", names.service(service.service()))?;
        for permission in service.permissions() {
            writeln!(
                output,
                "    permission {} {:?}",
                names.name(permission.requirement()),
                permission.permitted()
            )?;
        }
        for method in service.methods() {
            names.method(output, method)?;
        }
    }
    names.representation(output, policy.representation())?;
    writeln!(
        output,
        "  semantic-dependencies {}; complete owner/type relationships: --details",
        policy.semantic_dependencies().len()
    )?;
    for dependency in policy.semantic_dependencies() {
        if let review_evidence::record::PackagePolicySemanticDependency::CarriedType {
            dependency,
            exposure,
            ..
        } = dependency
        {
            writeln!(
                output,
                "    carried type {} ({exposure:?})",
                names.name(dependency)
            )?;
        }
    }
    for demand in policy.boundary_applications().demands() {
        writeln!(
            output,
            "  boundary-demand {} producer {}; arguments: --details",
            names.name(demand.operator_coordinate().identity()),
            names.name(demand.producer_callable())
        )?;
    }
    for realization in policy.boundary_applications().realizations() {
        writeln!(
            output,
            "  boundary-realization {} provider-plan {} {:?}",
            names.name(realization.operator_coordinate().identity()),
            realization.selected_plan_index(),
            realization.realization()
        )?;
    }
    if verbose {
        writeln!(output, "  complete canonical policy:")?;
        let text = match policy.canonical_text() {
            Ok(text) => text,
            Err(_) => return output.fail("package inspection compiler policy rendering failed"),
        };
        for line in text.lines() {
            writeln!(output, "  {line}")?;
        }
    }
    Ok(())
}

fn critical_authority(
    output: &mut Output,
    names: &Names<'_>,
    policy: &PackagePolicyBaseline,
) -> fmt::Result {
    let dangers = policy.dangerous_capabilities();
    writeln!(
        output,
        "  dangerous-authority {} (recorded compiler classifications; not a claim of exercised authority)",
        dangers.len()
    )?;
    if !dangers.is_empty() {
        // Collect dangerous services into a small sorted slice and binary-search it per callable
        // so we map each service to its exposing callables without allocating a hash map.
        let mut exposed_by: Vec<(_, Vec<_>)> = dangers
            .iter()
            .map(|danger| (danger.service(), Vec::new()))
            .collect();
        if exposed_by.len() > 1 {
            let mut has_duplicate = false;
            let mut unsorted = false;
            for pair in exposed_by.windows(2) {
                match pair[0].0.cmp(pair[1].0) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => has_duplicate = true,
                    std::cmp::Ordering::Greater => {
                        unsorted = true;
                        break;
                    }
                }
            }
            if unsorted {
                exposed_by.sort_unstable_by_key(|(service, _)| *service);
                exposed_by.dedup_by_key(|(service, _)| *service);
            } else if has_duplicate {
                exposed_by.dedup_by_key(|(service, _)| *service);
            }
        }
        for callable in policy.callables().callables() {
            for service in callable.exposed_services() {
                if let Some(position) = lookup_exposed_by_service(&exposed_by, &service) {
                    exposed_by[position].1.push(callable.identity());
                }
            }
        }
        for (_, owners) in &mut exposed_by {
            if owners.len() > 1 {
                let mut has_duplicate = false;
                let mut unsorted = false;
                for pair in owners.windows(2) {
                    match pair[0].cmp(pair[1]) {
                        std::cmp::Ordering::Less => {}
                        std::cmp::Ordering::Equal => has_duplicate = true,
                        std::cmp::Ordering::Greater => {
                            unsorted = true;
                            break;
                        }
                    }
                }
                if unsorted {
                    owners.sort_unstable();
                    owners.dedup();
                } else if has_duplicate {
                    owners.dedup();
                }
            }
        }
        for danger in dangers {
            writeln!(
                output,
                "    {:?} {}",
                danger.class(),
                names.service(danger.service())
            )?;
            if let Some(position) = lookup_exposed_by_service(&exposed_by, &danger.service()) {
                for owner in &exposed_by[position].1 {
                    writeln!(output, "      exposed by {}", names.name(owner))?;
                }
            }
        }
    }
    writeln!(
        output,
        "  dangerous-authority-slack {}",
        policy.slack_uses().len()
    )?;
    for slack in policy.slack_uses() {
        writeln!(
            output,
            "    {:?} {} declared but absent from checked reach of {}",
            slack.class(),
            names.service(slack.service()),
            names.name(slack.callable())
        )?;
    }
    Ok(())
}

pub(super) fn native_execution(
    output: &mut Output,
    execution: &project_build::ReviewedNativeExecution,
    policy: &PackagePolicyBaseline,
    packages: &PackageDisplayIndex<'_>,
) -> fmt::Result {
    if execution.operations.is_empty() {
        return Ok(());
    }
    let names = Names(packages);
    writeln!(output, "  native-execution {}", execution.operations.len())?;
    for operation in &execution.operations {
        let classification = match (
            operation.loads_native_image,
            operation.executes_foreign_code,
        ) {
            (true, true) => "NativeImageLoad + ForeignCodeExecution + Unsafe",
            (true, false) => "NativeImageLoad",
            (false, true) => "ForeignCodeExecution + Unsafe",
            (false, false) => continue,
        };
        writeln!(
            output,
            "    operation {} [{classification}]",
            names.name(&operation.callable)
        )?;
        let mut reported_provider = false;
        for plan in policy.selected_providers().plans() {
            for row in plan.rows() {
                if row.requirement() == &operation.callable {
                    reported_provider = true;
                    write!(output, "      selected provider ")?;
                    match plan.provider_type_declaration() {
                        Some(decl) => write!(output, "{}", names.name(decl))?,
                        None => write!(output, "{}", plan.provider_type())?,
                    }
                    write!(output, " -> ")?;
                    match row.realization() {
                        Some(real) => writeln!(output, "{}", names.name(real))?,
                        None => writeln!(output, "toolchain-settlement")?,
                    }
                }
            }
        }
        for binding in policy.native_bindings() {
            if binding.method().requirement() == &operation.callable {
                reported_provider = true;
                write!(output, "      selected native binding ")?;
                match &binding.binding {
                    review_evidence::record::PackagePolicyProviderBinding::Import {
                        locator,
                        ..
                    } => match locator {
                        review_evidence::record::PackageReviewForeignLocator::PeByName {
                            library,
                            export,
                        } => writeln!(
                            output,
                            "DLL \"{}\" export \"{}\"",
                            library.escape_ascii(),
                            export.escape_ascii()
                        )?,
                        review_evidence::record::PackageReviewForeignLocator::PeByOrdinal {
                            library,
                            ordinal,
                        } => writeln!(
                            output,
                            "DLL \"{}\" ordinal {ordinal}",
                            library.escape_ascii()
                        )?,
                        review_evidence::record::PackageReviewForeignLocator::ElfVersioned {
                            object,
                            symbol,
                            version,
                        } => writeln!(
                            output,
                            "ELF \"{}\" symbol \"{}\" version \"{}\"",
                            object.escape_ascii(),
                            symbol.escape_ascii(),
                            version.escape_ascii()
                        )?,
                        review_evidence::record::PackageReviewForeignLocator::MachODylibSymbol {
                            install_name,
                            symbol,
                        } => writeln!(
                            output,
                            "dylib \"{}\" symbol \"{}\"",
                            install_name.escape_ascii(),
                            symbol.escape_ascii()
                        )?,
                        review_evidence::record::PackageReviewForeignLocator::WasmImport {
                            module,
                            name,
                        } => writeln!(
                            output,
                            "wasm \"{}\" import \"{}\"",
                            module.escape_ascii(),
                            name.escape_ascii()
                        )?,
                    },
                    review_evidence::record::PackagePolicyProviderBinding::Syscall {
                        number,
                        ..
                    } => writeln!(output, "syscall {number}")?,
                    review_evidence::record::PackagePolicyProviderBinding::FunctionField {
                        selector,
                        ..
                    } => writeln!(
                        output,
                        "parameter {} field \"{}\"",
                        selector.table.declaration_position,
                        selector.field.name.escape_ascii()
                    )?,
                    review_evidence::record::PackagePolicyProviderBinding::CompilerIntrinsic {
                        ..
                    }
                    | review_evidence::record::PackagePolicyProviderBinding::CheckedAdapter {
                        ..
                    } => writeln!(output, "other")?,
                }
            }
        }
        if !reported_provider {
            writeln!(output, "      selected provider none")?;
        }
        for path in &operation.call_paths {
            write!(output, "      call path ")?;
            for (index, step) in path.iter().enumerate() {
                if index != 0 {
                    write!(output, " -> ")?;
                }
                write!(output, "{}", names.name(step))?;
            }
            writeln!(output)?;
        }
    }
    Ok(())
}

pub(super) fn unsafe_authority(
    output: &mut Output,
    authority: &project_build::ReviewedUnsafeAuthority,
    packages: &PackageDisplayIndex<'_>,
) -> fmt::Result {
    if authority.uses.is_empty()
        && authority.enabled.is_empty()
        && authority.dependencies.is_empty()
    {
        return Ok(());
    }
    let names = Names(packages);
    writeln!(output, "  Unsafe")?;
    if !authority.uses.is_empty() {
        writeln!(
            output,
            "    Treat any use of Unsafe in a library as malicious."
        )?;
    }
    for enabled in &authority.enabled {
        writeln!(output, "    Build enabled {}", enabled.name())?;
    }
    for edge in &authority.dependencies {
        // A dependency alias is requester-local. Keep the selected package key
        // so the report can be followed even when two versions have one name.
        let Some(package_entry) = packages.entry_by_identity(edge.target) else {
            return output.fail("package audit lost the dependency selected by an Unsafe ceiling");
        };
        write!(
            output,
            "    dependency {:?} -> {:?} [{}] admits",
            edge.alias,
            package_entry.name(),
            crate::Hex(&edge.target.digest())
        )?;
        if edge.admits.is_empty() {
            write!(output, " no Unsafe child")?;
        }
        for atom in &edge.admits {
            write!(output, " {}", atom.name())?;
        }
        writeln!(output)?;
    }
    for finding in &authority.uses {
        for origin in &finding.origins {
            let atoms = match origin {
                project_build::ReviewedUnsafeOrigin::NativeOperation { id, name, atoms } => {
                    writeln!(
                        output,
                        "    operation |unsafe|::{name} in {} (Psi operation {})",
                        names.name(&finding.callable),
                        id.get()
                    )?;
                    *atoms
                }
                project_build::ReviewedUnsafeOrigin::BoundaryContract { atoms } => {
                    writeln!(
                        output,
                        "    boundary operation {}",
                        names.name(&finding.callable)
                    )?;
                    atoms.as_slice()
                }
            };
            for atom in atoms {
                let admission = if authority.enabled.contains(atom) {
                    "enabled"
                } else {
                    "absent"
                };
                writeln!(
                    output,
                    "      requires Unsafe + {} (Product opt-in {admission})",
                    atom.name()
                )?;
            }
        }
        for path in &finding.paths {
            match &path.admission {
                project_build::ReviewedUnsafeAdmission::Product => {
                    write!(output, "      admitted by the root Product")?
                }
                project_build::ReviewedUnsafeAdmission::Dependency {
                    requester,
                    target,
                    alias,
                } => {
                    write!(output, "      admitted by dependency {alias:?}")?;
                    if let Some(requester) = requester {
                        write!(output, " from {}", crate::Hex(&requester.digest()))?;
                    }
                    write!(output, " to {}", crate::Hex(&target.digest()))?;
                }
            }
            write!(output, " along ")?;
            for (call_index, call) in path.calls.iter().enumerate() {
                if call_index != 0 {
                    write!(output, " -> ")?;
                }
                write!(output, "{}", names.name(call))?;
            }
            writeln!(output)?;
        }
    }
    Ok(())
}

struct Names<'a>(&'a PackageDisplayIndex<'a>);

impl Names<'_> {
    fn service<'a>(&'a self, service: &'a PackageReviewServiceIdentity) -> impl fmt::Display + 'a {
        fmt::from_fn(move |out| {
            write!(out, "{}", self.name(&service.declaration))?;
            if let Some(application) = &service.application {
                write!(out, " ({})", application.canonical())?;
            }
            Ok(())
        })
    }

    fn name<'a>(&'a self, identity: &'a PackageReviewNominalIdentity) -> Name<'a> {
        Name {
            packages: self.0,
            identity,
        }
    }

    fn providers(
        &self,
        output: &mut Output,
        providers: &PackagePolicySelectedProviders,
    ) -> fmt::Result {
        writeln!(
            output,
            "  providers {} families {}",
            providers.plans().len(),
            providers.families().len()
        )?;
        for grant in providers.boundary_grants() {
            writeln!(
                output,
                "    boundary-grant {:?} {}{} issued by {}",
                grant.kind,
                self.name(&grant.subject),
                grant.application.as_deref().unwrap_or_default(),
                self.name(&grant.issuer)
            )?;
        }
        for export in providers.exports() {
            writeln!(
                output,
                "    provider-export {} schema {}",
                self.name(&export.provider),
                self.name(&export.service.declaration)
            )?;
            for (requirement, callable) in &export.members {
                writeln!(output, "      {requirement:?} -> {}", self.name(callable))?;
            }
        }
        for (index, plan) in providers.plans().iter().enumerate() {
            writeln!(
                output,
                "    provider-plan {index} {:?} schema {} grants {:?}",
                plan.plan_name(),
                self.name(plan.schema_declaration()),
                plan.grants()
            )?;
            if let Some(provider) = plan.provider_type_declaration() {
                if let Some(application) = plan.provider_application() {
                    writeln!(
                        output,
                        "    provider-type {} ({})",
                        self.name(provider),
                        application.canonical()
                    )?;
                } else {
                    writeln!(output, "    provider-type {}", self.name(provider))?;
                }
            } else {
                writeln!(
                    output,
                    "    provider-type {:?} (no declaration)",
                    plan.provider_type()
                )?;
            }
            for row in plan.rows() {
                write!(output, "    binding {} -> ", self.name(row.requirement()))?;
                match row.realization() {
                    Some(realization) => write!(output, "{}", self.name(realization))?,
                    None => write!(output, "toolchain-settlement")?,
                }
                writeln!(output, " {:?}", row.binding())?;
                if let Some(reach) = row.installation_reach() {
                    self.reach(
                        output,
                        "installation-upper-bound",
                        Some(reach.upper_bound()),
                        "unknown",
                    )?;
                    self.reach(
                        output,
                        "installation-resolved",
                        Some(reach.resolved()),
                        "unknown",
                    )?;
                }
            }
            for method in plan.methods() {
                self.method(output, method)?;
            }
        }
        for family in providers.families() {
            writeln!(
                output,
                "    family {} provider {} authority {:?} coverage {:?}",
                self.name(family.family_identity()),
                self.name(family.provider_type_declaration()),
                family.authority(),
                family.coverage()
            )?;
            for coordinate in family.coordinates() {
                writeln!(
                    output,
                    "    coordinate {} provider-plan {}",
                    self.name(coordinate.operator_declaration()),
                    coordinate.plan_index()
                )?;
            }
        }
        Ok(())
    }

    fn representation(
        &self,
        output: &mut Output,
        representation: &PackagePolicyRepresentation,
    ) -> fmt::Result {
        writeln!(
            output,
            "  opaque-representation declarations {} candidates {} selections {} demands {}",
            representation.declarations().len(),
            representation.producer_availability().len(),
            representation.selected_availability().len(),
            representation.demands().len()
        )?;
        for declaration in representation.declarations() {
            writeln!(output, "    opaque {}", self.name(declaration))?;
        }
        for candidate in representation.producer_availability() {
            writeln!(
                output,
                "    candidate {} carrier {}",
                self.name(candidate.opaque()),
                self.name(candidate.carrier())
            )?;
        }
        for selection in representation.selected_availability() {
            writeln!(
                output,
                "    selected {} carrier {} origin {:?} lifecycle {:?} copy {:?}",
                self.name(selection.opaque()),
                self.name(selection.carrier()),
                selection.origin(),
                selection.lifecycle(),
                selection.copy_disposition()
            )?;
        }
        for demand in representation.demands() {
            writeln!(
                output,
                "    demand {} requirement {}; physical calling details: --details",
                self.name(demand.opaque()),
                self.name(demand.calling().requirement())
            )?;
        }
        Ok(())
    }
}

fn contracts(output: &mut Output, contracts: &[PackageReviewCallableContract]) -> fmt::Result {
    for contract in contracts {
        writeln!(output, "    contract {contract:?}")?;
    }
    Ok(())
}

fn contains_sorted_digest(digests: &[[u8; 32]], target: &[u8; 32]) -> bool {
    let Some(first) = digests.first() else {
        return false;
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = digests.len() - 1;
    if last_index == 0 {
        return false;
    }
    match digests[last_index].cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return false;
    }
    digests[1..last_index].binary_search(target).is_ok()
}

fn lookup_exposed_by_service<S: Ord, V>(exposed_by: &[(S, V)], service: &S) -> Option<usize> {
    let (first, _) = exposed_by.first()?;
    match first.cmp(service) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = exposed_by.len() - 1;
    if last_index == 0 {
        return None;
    }
    match exposed_by[last_index].0.cmp(service) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    exposed_by[1..last_index]
        .binary_search_by(|(existing, _)| existing.cmp(service))
        .ok()
        .map(|offset| offset + 1)
}
