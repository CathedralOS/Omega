// Summary rendering for public domain issuance routes, access plans, and boundary/service usage findings.
use super::{Names, Output};
use review_evidence::record::{
    PackagePolicyDomainShape, PackageReviewDomainAccessCallerRule,
    PackageReviewDomainAccessExposure, PackageReviewDomainAccessPlan,
    PackageReviewDomainAccessRegion, PackageReviewDomainEstablishmentRoute,
    PackageReviewDomainExternalRead, PackageReviewDomainObservationDemand,
    PackageReviewDomainRequirements, PackageReviewDomainUsePosition,
};
use std::fmt::{self, Write};

impl Names<'_> {
    pub(super) fn domain(
        &self,
        output: &mut Output,
        domain: &PackagePolicyDomainShape,
        was_restricted: bool,
    ) -> fmt::Result {
        writeln!(output, "  domain {}", self.name(&domain.identity))?;
        let is_restricted = domain.has_restricted_issuance();
        let atoms = match &domain.requirements {
            PackageReviewDomainRequirements::Alias(atoms)
            | PackageReviewDomainRequirements::Inherited(atoms) => atoms,
        };
        let direct = domain.issuance();
        if is_restricted {
            writeln!(output, "    restricted issuance")?;
            if direct.is_some() {
                self.domain_issuance(output, "      ", direct)?;
            }
        } else {
            writeln!(output, "    unrestricted issuance")?;
        }
        if let Some(plan) = &domain.access_plan {
            self.domain_access_plan(output, "    ", plan)?;
        }
        for atom in atoms {
            write!(output, "    requires {}", self.name(&atom.declaration))?;
            if !atom.arguments.is_empty() {
                write!(output, "<")?;
                for (ordinal, argument) in atom.arguments.iter().enumerate() {
                    if ordinal != 0 {
                        write!(output, ", ")?;
                    }
                    write!(output, "{}", argument.canonical())?;
                }
                write!(output, ">")?;
            }
            writeln!(output)?;
            self.domain_issuance(output, "      ", atom.issuance.as_deref())?;
            if let Some(plan) = &atom.access_plan {
                self.domain_access_plan(output, "      ", plan)?;
            }
        }
        let mut has_boundary_or_service = false;
        for use_site in domain.uses() {
            let position = match use_site.position {
                PackageReviewDomainUsePosition::Parameter => "parameter",
                PackageReviewDomainUsePosition::Result => "result",
                PackageReviewDomainUsePosition::Field => "field",
                PackageReviewDomainUsePosition::Predicate => "predicate",
            };
            if use_site.at_boundary_or_service {
                has_boundary_or_service = true;
                writeln!(
                    output,
                    "    used in {position} of {} [boundary/service]",
                    self.name(&use_site.owner)
                )?;
            } else {
                writeln!(
                    output,
                    "    used in {position} of {}",
                    self.name(&use_site.owner)
                )?;
            }
        }
        // Surface two review-relevant regressions directly in the summary: unrestricted issuance
        // exposed on a boundary/service interface, and loosening a previously restricted domain.
        if !is_restricted && has_boundary_or_service {
            writeln!(
                output,
                "    finding: unrestricted issuance at boundary or service interface"
            )?;
        }
        if was_restricted && !is_restricted {
            writeln!(
                output,
                "    finding: issuance changed from restricted to unrestricted"
            )?;
        }
        Ok(())
    }

    fn domain_access_plan(
        &self,
        output: &mut Output,
        indent: &str,
        plan: &PackageReviewDomainAccessPlan,
    ) -> fmt::Result {
        writeln!(output, "{indent}access policy {}", self.name(&plan.policy))?;
        for (axis, rules) in [("readers", &plan.readers), ("writers", &plan.writers)] {
            for rule in rules {
                self.domain_access_caller_rule(output, indent, axis, rule)?;
            }
        }
        for row in &plan.consumers {
            writeln!(output, "{indent}  consumers")?;
            if row.is_empty() {
                writeln!(output, "{indent}    none")?;
            } else {
                for caller in row {
                    self.domain_access_caller(output, indent, caller)?;
                }
            }
        }
        if let Some(cleanup) = &plan.auto_cleanup {
            writeln!(output, "{indent}  auto_cleanup")?;
            self.domain_access_caller(output, indent, cleanup)?;
        }
        for observation in &plan.observations {
            write!(output, "{indent}  observe ")?;
            if let Some(case_name) = &observation.case_name {
                write!(output, "{case_name}.")?;
            }
            write!(output, "{}: ", observation.field_name)?;
            match &observation.demand {
                None => writeln!(output, "inaccessible")?,
                Some(PackageReviewDomainObservationDemand::Stable {
                    read,
                    take,
                    write,
                    swap,
                    exposure,
                }) => writeln!(
                    output,
                    "stable(read={read}, take={take}, write={write}, swap={swap}, {})",
                    exposure_label(*exposure)
                )?,
                Some(PackageReviewDomainObservationDemand::External {
                    read,
                    write,
                    exposure,
                }) => {
                    let read = match read {
                        PackageReviewDomainExternalRead::None => "none",
                        PackageReviewDomainExternalRead::Read => "read",
                        PackageReviewDomainExternalRead::Take => "take",
                    };
                    writeln!(
                        output,
                        "external(read={read}, write={write}, {})",
                        exposure_label(*exposure)
                    )?;
                }
                Some(PackageReviewDomainObservationDemand::Atomic { exposure, .. }) => {
                    writeln!(output, "atomic({})", exposure_label(*exposure))?;
                }
            }
        }
        Ok(())
    }

    fn domain_access_caller_rule(
        &self,
        output: &mut Output,
        indent: &str,
        axis: &str,
        rule: &PackageReviewDomainAccessCallerRule,
    ) -> fmt::Result {
        write!(output, "{indent}  {axis} on ")?;
        match &rule.region {
            PackageReviewDomainAccessRegion::Subject => writeln!(output, "subject")?,
            PackageReviewDomainAccessRegion::Field {
                case_name: Some(case_name),
                field_name,
            } => writeln!(output, "{case_name}.{field_name}")?,
            PackageReviewDomainAccessRegion::Field {
                case_name: None,
                field_name,
            } => writeln!(output, "{field_name}")?,
        }
        if rule.callers.is_empty() {
            return writeln!(output, "{indent}    none");
        }
        for caller in &rule.callers {
            self.domain_access_caller(output, indent, caller)?;
        }
        Ok(())
    }

    fn domain_access_caller(
        &self,
        output: &mut Output,
        indent: &str,
        caller: &review_evidence::record::PackageReviewDomainAccessCaller,
    ) -> fmt::Result {
        match &caller.route {
            PackageReviewDomainEstablishmentRoute::CheckedRequirement {
                requirement_identity,
                ..
            } => write!(
                output,
                "{indent}    checked requirement {}",
                self.name(requirement_identity)
            )?,
            PackageReviewDomainEstablishmentRoute::BoundaryRequirement {
                requirement_identity,
                ..
            } => write!(
                output,
                "{indent}    boundary requirement {}",
                self.name(requirement_identity)
            )?,
            PackageReviewDomainEstablishmentRoute::ExactMachine { machine_identity } => write!(
                output,
                "{indent}    machine {}",
                self.name(machine_identity)
            )?,
        }
        match &caller.application {
            Some(application) => writeln!(output, " ({application})"),
            None => writeln!(output),
        }
    }

    fn domain_issuance(
        &self,
        output: &mut Output,
        indent: &str,
        routes: Option<&[PackageReviewDomainEstablishmentRoute]>,
    ) -> fmt::Result {
        match routes {
            None => writeln!(output, "{indent}unrestricted issuance"),
            Some([]) => writeln!(output, "{indent}no permitted issuer"),
            Some(routes) => {
                writeln!(output, "{indent}issuance requires one of")?;
                for route in routes {
                    match route {
                        PackageReviewDomainEstablishmentRoute::CheckedRequirement {
                            requirement_identity,
                            ..
                        } => writeln!(
                            output,
                            "{indent}  checked requirement {}",
                            self.name(requirement_identity)
                        )?,
                        PackageReviewDomainEstablishmentRoute::BoundaryRequirement {
                            requirement_identity,
                            ..
                        } => writeln!(
                            output,
                            "{indent}  boundary requirement {}",
                            self.name(requirement_identity)
                        )?,
                        PackageReviewDomainEstablishmentRoute::ExactMachine {
                            machine_identity,
                        } => writeln!(output, "{indent}  machine {}", self.name(machine_identity))?,
                    }
                }
                Ok(())
            }
        }
    }
}

fn exposure_label(exposure: PackageReviewDomainAccessExposure) -> &'static str {
    match exposure {
        PackageReviewDomainAccessExposure::Exported => "exported",
        PackageReviewDomainAccessExposure::BindingPrivate => "binding_private",
    }
}
