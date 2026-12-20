// Summary rendering for callable authority, service reach, synchronous invocations, and checked termination/crash behavior.
use review_evidence::record::{
    PackagePolicyInferredCrash, PackagePolicyTermination, PackageReviewCrashCause,
};
use std::fmt::Write;

use super::{
    Names, Output, PackagePolicyCallable, PackagePolicyServiceMethod, PackageReviewServiceIdentity,
    PackageReviewSynchronousInvocation, contracts, fmt,
};
fn declared_effect(effect: Option<bool>) -> &'static str {
    match effect {
        None => "not declared",
        Some(true) => "true",
        Some(false) => "false",
    }
}

fn termination(value: Option<&PackagePolicyTermination>) -> String {
    match value {
        None => "not declared".to_owned(),
        Some(PackagePolicyTermination::NoGuarantee) => "no guarantee".to_owned(),
        Some(PackagePolicyTermination::Terminates { premises }) if premises.is_empty() => {
            "terminates".to_owned()
        }
        Some(PackagePolicyTermination::Terminates { premises }) => {
            format!(
                "terminates with {} progress premises (--details)",
                premises.len()
            )
        }
    }
}

#[test]
fn policy_summary_distinguishes_missing_and_negative_claims() {
    assert_eq!(declared_effect(None), "not declared");
    assert_eq!(declared_effect(Some(false)), "false");
    assert_eq!(termination(None), "not declared");
    assert_eq!(
        termination(Some(&PackagePolicyTermination::NoGuarantee)),
        "no guarantee"
    );
    assert_eq!(
        termination(Some(&PackagePolicyTermination::Terminates {
            premises: Vec::new()
        })),
        "terminates"
    );
}

fn crash_cause(cause: PackageReviewCrashCause) -> &'static str {
    match cause {
        PackageReviewCrashCause::Trap => "trap",
        PackageReviewCrashCause::Abort => "abort",
    }
}

impl Names<'_> {
    pub(super) fn callable(
        &self,
        output: &mut Output,
        callable: &PackagePolicyCallable,
    ) -> fmt::Result {
        writeln!(
            output,
            "  callable {} role {:?} supply {:?}",
            self.name(callable.identity()),
            callable.role(),
            callable.supply()
        )?;
        self.reach(
            output,
            "declared-reach",
            callable.declared_service_reach(),
            "not declared",
        )?;
        self.reach(
            output,
            "checked-reach",
            callable.checked_service_reach().realized(),
            "unknown (no checked body)",
        )?;
        self.reach(
            output,
            "concrete-reach",
            callable.checked_service_reach().concrete(),
            "unknown (no checked body)",
        )?;
        self.invocations(
            output,
            "declared-invocations",
            callable.declared_synchronous_invocations(),
            "not declared",
        )?;
        // Callables without a checked body (such as opaque boundary declarations) have no
        // analyzed effects, termination, or inferred crash summary, so we render those as unknown.
        let checked = callable.checked_service_reach().realized().is_some();
        self.invocations(
            output,
            "checked-invocations",
            checked.then_some(callable.realized_synchronous_invocations()),
            "unknown (no checked body)",
        )?;
        writeln!(
            output,
            "    declared-effects suspend {} block {}",
            declared_effect(callable.declared_may_suspend()),
            declared_effect(callable.declared_may_block())
        )?;
        if checked {
            writeln!(
                output,
                "    checked-effects suspend {} block {}",
                callable.checked_may_suspend(),
                callable.checked_may_block()
            )?;
            writeln!(
                output,
                "    checked-termination {}",
                termination(Some(callable.checked_termination()))
            )?;
            write!(output, "    checked-crash")?;
            match callable.checked_crash().inferred() {
                PackagePolicyInferredCrash::Unknown => write!(output, " unknown")?,
                PackagePolicyInferredCrash::Complete { causes } => {
                    if causes.is_empty() {
                        write!(output, " none")?;
                    }
                    for &cause in causes {
                        write!(output, " {}", crash_cause(cause))?;
                    }
                }
            }
            writeln!(output)?;
        } else {
            writeln!(output, "    checked-effects unknown (no checked body)")?;
            writeln!(output, "    checked-termination unknown (no checked body)")?;
            writeln!(output, "    checked-crash unknown (no checked body)")?;
        }
        writeln!(
            output,
            "    declared-termination {}",
            termination(callable.declared_termination())
        )?;
        write!(
            output,
            "    published-crash interface {:?} routes",
            callable.checked_crash().interface()
        )?;
        if callable.checked_crash().published().is_empty() {
            write!(output, " none")?;
        }
        for route in callable.checked_crash().published() {
            write!(
                output,
                " {} ({} alternatives, --details)",
                crash_cause(route.cause()),
                route.alternative_guards().len()
            )?;
        }
        writeln!(output)?;
        for (label, flows) in [
            ("capability-flow", callable.capability_flows()),
            (
                "reachable-capability-flow",
                callable.reachable_capability_flows(),
            ),
        ] {
            for flow in flows {
                writeln!(
                    output,
                    "    {label} {:?} {}",
                    flow.kind(),
                    self.name(flow.capability())
                )?;
            }
        }
        for installation in callable.unresolved_installation_reaches() {
            writeln!(
                output,
                "    unresolved-installation {}",
                self.name(installation.requirement())
            )?;
            self.reach(
                output,
                "installation-upper-bound",
                Some(installation.upper_bound()),
                "unknown",
            )?;
        }
        contracts(output, callable.contracts())
    }

    pub(super) fn reach(
        &self,
        output: &mut Output,
        label: &str,
        identities: Option<&[PackageReviewServiceIdentity]>,
        absent: &str,
    ) -> fmt::Result {
        write!(output, "    {label} ")?;
        match identities {
            None => write!(output, "{absent}")?,
            Some([]) => write!(output, "[]")?,
            Some(identities) => {
                for (index, identity) in identities.iter().enumerate() {
                    if index != 0 {
                        write!(output, ", ")?;
                    }
                    write!(output, "{}", self.service(identity))?;
                }
            }
        }
        writeln!(output)
    }

    pub(super) fn invocations(
        &self,
        output: &mut Output,
        label: &str,
        invocations: Option<&[PackageReviewSynchronousInvocation]>,
        absent: &str,
    ) -> fmt::Result {
        write!(output, "    {label} ")?;
        match invocations {
            None => write!(output, "{absent}")?,
            Some([]) => write!(output, "[]")?,
            Some(invocations) => {
                for (index, invocation) in invocations.iter().enumerate() {
                    if index != 0 {
                        write!(output, ", ")?;
                    }
                    match invocation {
                        PackageReviewSynchronousInvocation::Parameter(ordinal) => {
                            write!(output, "parameter {ordinal}")?
                        }
                        PackageReviewSynchronousInvocation::ProjectedParameter {
                            parameter,
                            path,
                        } => write!(
                            output,
                            "parameter {parameter}{}",
                            semantic_vocabulary::display_invocation_path(path)
                        )?,
                        PackageReviewSynchronousInvocation::Service(service) => {
                            write!(output, "{}", self.service(service))?
                        }
                    }
                }
            }
        }
        writeln!(output)
    }

    pub(super) fn method(
        &self,
        output: &mut Output,
        method: &PackagePolicyServiceMethod,
    ) -> fmt::Result {
        writeln!(
            output,
            "    method {:?} {} suspend {} block {}",
            method.name(),
            self.name(method.requirement()),
            method.may_suspend(),
            method.may_block()
        )?;
        self.reach(
            output,
            "service-authority-reach",
            Some(method.authority().service_reach()),
            "unknown",
        )?;
        self.invocations(
            output,
            "service-authority-invocations",
            Some(method.authority().synchronous_invocations()),
            "unknown",
        )?;
        writeln!(
            output,
            "    entry-claims {:?} result-claims {:?}; progress-premises {} (--details)",
            method.entry_claims(),
            method.result_claims(),
            method.authority().progress_premises().len()
        )
    }
}
