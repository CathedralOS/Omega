/*
    We describe a restricted build request that the consuming project has not
    granted. Review compiles are observational: private snapshot/staging builds
    run without restricted authority, and a non-exempt request stops before
    execution and remains available for a decision. The command reports each
    stopped request with its package, checked context, normalized request
    meaning and dependency path.

    Root execution consumes the matching reviewed section for every selected
    deployment after immutable source acquisition and compiler identity checks.
*/

use semantic_vocabulary::PackageKeyIdentity;

use crate::Hex;
use crate::lock::PackageCheckedContext;
use crate::resolution::graph::DependencyRequestPath;
use package_compilation::build_execution::RestrictedBuildRequest;
use review_evidence::encoding::restricted_build_request_acceptance_text;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UngrantedRestrictedBuildRequest {
    package: PackageKeyIdentity,
    context: PackageCheckedContext,
    request_meaning: String,
    call_path: Option<String>,
    request_path: Option<DependencyRequestPath>,
}

impl UngrantedRestrictedBuildRequest {
    pub(crate) fn project(
        package: PackageKeyIdentity,
        context: PackageCheckedContext,
        request_path: Option<DependencyRequestPath>,
        request: &RestrictedBuildRequest,
    ) -> Result<Self, review_evidence::encoding::PackageReviewEncodingError> {
        let request = request.clone().for_target(Some(context.target()));
        let request_meaning =
            restricted_build_request_acceptance_text(package, context.target(), &request)?;
        Ok(Self {
            package,
            context,
            request_meaning,
            call_path: request.call_path().map(str::to_owned),
            request_path,
        })
    }
}

impl std::fmt::Display for UngrantedRestrictedBuildRequest {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(
            formatter,
            "package {}… {} {} occurrence requests:\n    {}",
            Hex(&self.package.digest()[..4]),
            self.context.purpose().name(),
            self.context.target().identity().as_str(),
            self.request_meaning
        )?;
        if let Some(path) = &self.call_path {
            writeln!(formatter, "    call path: {}", path.escape_debug())?;
        }
        if let Some(profile) = self.context.build_execution_profile() {
            writeln!(formatter, "    build host {}", profile.identity().as_str())?;
        }
        match &self.request_path {
            Some(path) => {
                write!(formatter, "    path ")?;
                write!(formatter, "{}", Hex(&path.root().identity().digest()))?;
                for step in path.steps() {
                    write!(formatter, " -> {:?} ", step.alias().as_str())?;
                    write!(formatter, "{}", Hex(&step.target().identity().digest()))?;
                }
                Ok(())
            }
            None => write!(formatter, "    path none"),
        }
    }
}

/// A shared root Build executes once for its requested deployments. Every
/// participating deployment must have accepted the complete normalized row
/// for this exact occurrence, source and evaluator.
pub(crate) struct OccurrenceBuildGrants {
    pub(crate) subject: package_compilation::RestrictedBuildSubject,
    pub(crate) phase: Option<crate::transaction::restricted_build::BuildPhaseGrants>,
    deployments: Vec<(PackageKeyIdentity, PackageCheckedContext, Vec<String>)>,
}

impl OccurrenceBuildGrants {
    pub(crate) fn for_phase(phase: crate::transaction::restricted_build::BuildPhaseGrants) -> Self {
        Self {
            subject: package_compilation::RestrictedBuildSubject::Root,
            phase: Some(phase),
            deployments: Vec::new(),
        }
    }

    pub(crate) fn for_source(
        sections: &[&crate::lock::PackageLockTarget],
        acquired: &crate::resolution::source::AcquiredBuildSource,
        host: target::TargetProfile,
        purpose: Option<package_compilation::build_declarations::DependencyPurpose>,
    ) -> Option<Self> {
        use review_evidence::record::PackagePolicyRowKind;
        let mut name: Option<&str> = None;
        if sections.is_empty() {
            return None;
        }
        let origin = acquired.acquisition_origin();
        let mut deployments = Vec::with_capacity(sections.len());
        for section in sections {
            let source = section.source();
            let candidates = if purpose.is_some() {
                source.packages()
            } else {
                std::slice::from_ref(source.root().selected())
            };
            let mut matching = candidates.iter().filter(|candidate| {
                candidate.key().source_lineage() == origin.lineage
                    && candidate.resolution() == origin.resolution
                    && source.package_navigation(candidate.key()) == Some(origin.navigation)
            });
            let key = matching.next()?.key();
            if matching.next().is_some() || name.is_some_and(|n| n != key.name().as_str()) {
                return None;
            }
            name = Some(key.name().as_str());
            let package = key.identity();
            let context = PackageCheckedContext::new(
                purpose
                    .unwrap_or(package_compilation::build_declarations::DependencyPurpose::Product),
                section.target(),
                Some(host),
            );
            let occurrence = section
                .occurrences()
                .iter()
                .find(|row| row.acceptance().package() == package && row.context() == context)?;
            let mut rows: Vec<String> = occurrence
                .acceptance()
                .rows()
                .iter()
                .filter(|row| row.kind() == PackagePolicyRowKind::RestrictedBuildRequest)
                .map(|row| row.canonical_text().to_owned())
                .collect();
            if rows.len() > 1 {
                rows.sort_unstable();
                rows.dedup();
            }
            deployments.push((package, context, rows));
        }
        Some(Self {
            subject: package_compilation::RestrictedBuildSubject::Root,
            phase: None,
            deployments,
        })
    }
}

impl package_compilation::build_execution::RestrictedBuildGrants for OccurrenceBuildGrants {
    fn subject(&self) -> Option<package_compilation::RestrictedBuildSubject> {
        Some(self.subject.clone())
    }

    fn admits(
        &mut self,
        site: &package_compilation::build_execution::RestrictedBuildSite,
        request: &RestrictedBuildRequest,
    ) -> Result<bool, Vec<diagnostics::Diagnostic>> {
        if let Some(phase) = self.phase.as_mut()
            && phase.admits(site, request)?
        {
            return Ok(true);
        }
        for (package, context, accepted) in &self.deployments {
            let targeted = request.clone().for_target(Some(context.target()));
            let request_meaning =
                restricted_build_request_acceptance_text(*package, context.target(), &targeted)
                    .map_err(|error| {
                        vec![
                            diagnostics::Diagnostic::error(error.to_string()).with_refusal_kind(
                                diagnostics::PackageRefusalKind::PackageReviewInvalid,
                            ),
                        ]
                    })?;
            if !contains_accepted_request(accepted, &request_meaning) {
                return Ok(false);
            }
        }
        Ok(!self.deployments.is_empty())
    }
}

fn contains_accepted_request(accepted: &[String], target: &str) -> bool {
    let Some(first) = accepted.first() else {
        return false;
    };
    match first.as_str().cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = accepted.len() - 1;
    if last_index == 0 {
        return false;
    }
    match accepted[last_index].as_str().cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return false;
    }
    accepted[1..last_index]
        .binary_search_by(|entry| entry.as_str().cmp(target))
        .is_ok()
}
