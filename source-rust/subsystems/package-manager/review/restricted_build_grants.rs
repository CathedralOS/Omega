// Restricted build grant projection and enforcement for ungranted review requests and shared root build execution.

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
    deployments: Vec<(PackageKeyIdentity, PackageCheckedContext, Vec<String>)>, // Each inner Vec is sorted and deduped canonical request text.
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
            // Fail closed if the acquired source matches more than one package
            // in a section or disagrees on package name across deployments.
            let key = matching.next()?.key();
            if matching.next().is_some() || name.is_some_and(|n| n != key.name().as_str()) {
                return None;
            }
            name = Some(key.name().as_str());
            let package = key.identity();
            let checked_purpose = purpose
                .unwrap_or(package_compilation::build_declarations::DependencyPurpose::Product);
            let checked_target = if checked_purpose.is_product() {
                section.target()
            } else {
                host
            };
            let context = PackageCheckedContext::new(checked_purpose, checked_target, Some(host));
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

// Relies on `accepted` being sorted and deduplicated in `for_source`; checks
// endpoints first to short-circuit common 1-2 entry lists and out-of-range keys.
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declarations::dependencies::read::DependencyProjections;
    use crate::declarations::{PackageKey, PackageName};
    use crate::lock::{PackageLock, PackageLockRecoveryLimits};
    use crate::resolution::graph::reconcile::{
        PackageSourceClosureLimits, SourceClosureStep, begin_source_closure,
    };
    use crate::resolution::graph::{
        CanonicalSourceClosureSubject, CanonicalSourceClosureSubjectLimits,
        PackageRootSourceRequest,
    };
    use crate::resolution::source::{
        AcquiredBuildSource, PackageSourceCustody, PackageSourceMaterialization,
        PackageSourceSelectionEvidence,
    };
    use build_consent::source_acquisition::{ExternalSourceContext, LocalSourceLimits};
    use package_compilation::build_declarations::{
        BuildDeclarationKind, BuildDependencySource, BuildRequest, DependencyPurpose, ProjectName,
    };
    use package_compilation::build_execution::{
        BuildNetworkPeer, DatagramAccess, RestrictedBuildBounds, RestrictedBuildGrants,
        RestrictedBuildSite,
    };
    use review_evidence::record::PACKAGE_POLICY_ROW_VERSION;
    use semantic_vocabulary::dependency_reach::DependencyReach;
    use target::TargetProfile;

    fn append_section(out: &mut String, name: &str, body: &str) {
        out.push_str(&format!("{name} {}\n", body.len()));
        out.push_str(body);
        if !body.ends_with('\n') {
            out.push('\n');
        }
    }

    fn format_occurrence_acceptance(
        package: PackageKeyIdentity,
        target: TargetProfile,
        requests: &[RestrictedBuildRequest],
    ) -> String {
        let mut rows: Vec<([u8; 32], String)> = requests
            .iter()
            .map(|request| {
                let targeted = request.clone().for_target(Some(target));
                let meaning =
                    restricted_build_request_acceptance_text(package, target, &targeted).unwrap();
                let key = crate::digest_encoder::content_identity(meaning.as_bytes());
                (key, meaning)
            })
            .collect();
        rows.sort_unstable_by_key(|(key, _)| *key);
        let mut text = format!(
            "acceptance_schema {}\nrows {}\n",
            PACKAGE_POLICY_ROW_VERSION,
            rows.len()
        );
        for (key, meaning) in rows {
            text.push_str("row restricted_build_request\n");
            text.push_str(&format!("key {}\n", Hex(&key)));
            append_section(&mut text, "meaning", &meaning);
        }
        text.push_str("end_acceptance\n");
        text
    }

    fn format_empty_compilation(
        package: PackageKeyIdentity,
        context: PackageCheckedContext,
    ) -> String {
        let compiler = [0x42u8; 32];
        let execution = context
            .build_execution_profile()
            .map(|profile| profile.identity().as_str())
            .unwrap_or("none");
        format!(
            "compiler {}\npackage {}\npurpose {}\ntarget {}\nexecution {}\nbindings 0\nend_compilation\n",
            Hex(&compiler),
            Hex(&package.digest()),
            context.purpose().name(),
            context.target().identity().as_str(),
            execution,
        )
    }

    fn udp_request(port: u16, host: TargetProfile) -> RestrictedBuildRequest {
        let peer =
            BuildNetworkPeer::new(std::net::SocketAddr::from(([127, 0, 0, 1], port)), 512).unwrap();
        RestrictedBuildRequest::for_udp(
            DatagramAccess::Send,
            peer,
            "Build::configure".to_owned(),
            RestrictedBuildBounds::from_retained(None, None, Vec::new(), false),
            Some(host),
        )
    }

    #[test]
    fn cross_target_build_dependency_grants_match_host_checked_context() {
        let host = TargetProfile::MacosArm64;
        let deployment_target = TargetProfile::LinuxX64;
        let context = ExternalSourceContext::derive(b"cross-target-build-grants-test");
        let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../tests/fixtures/build/pass");

        let root_acquired = AcquiredBuildSource::capture_local(
            &fixtures.join("separate_build_product_imports_exit"),
            LocalSourceLimits::default(),
            context.clone(),
        )
        .unwrap();
        let dep_acquired = AcquiredBuildSource::capture_local(
            &fixtures.join("executed_dependency_source_library"),
            LocalSourceLimits::default(),
            context.clone(),
        )
        .unwrap();

        let root_origin = root_acquired.acquisition_origin();
        let dep_origin = dep_acquired.acquisition_origin();
        let dep_path = dep_acquired
            .source_capture()
            .canonical_live_root()
            .to_str()
            .unwrap()
            .to_owned();

        let build_dep_request = BuildRequest::Dependency {
            purpose: DependencyPurpose::Build,
            max_reach: DependencyReach::default(),
            alias: Some(ProjectName::parse("helper_tool").unwrap()),
            source: BuildDependencySource::Path(dep_path),
        };
        let root_custody = PackageSourceCustody::from_resolved_parts(
            PackageKey::new(
                PackageName::parse("demo_root").unwrap(),
                root_origin.lineage.clone(),
            ),
            BuildDeclarationKind::Application,
            root_origin.resolution.clone(),
            PackageSourceMaterialization::from_local(root_acquired.source_capture().normalized()),
            root_acquired
                .source_capture()
                .canonical_live_root()
                .to_path_buf(),
            root_origin.navigation.clone(),
            PackageSourceSelectionEvidence::Root,
            root_origin.limits,
            DependencyProjections::from_executed_requests(std::iter::once(&build_dep_request))
                .unwrap(),
        );
        let dep_custody = PackageSourceCustody::from_resolved_parts(
            PackageKey::new(
                PackageName::parse("helper_tool").unwrap(),
                dep_origin.lineage.clone(),
            ),
            BuildDeclarationKind::Package,
            dep_origin.resolution.clone(),
            PackageSourceMaterialization::from_local(dep_acquired.source_capture().normalized()),
            dep_acquired
                .source_capture()
                .canonical_live_root()
                .to_path_buf(),
            dep_origin.navigation.clone(),
            PackageSourceSelectionEvidence::Root,
            dep_origin.limits,
            DependencyProjections::from_executed_requests(std::iter::empty()).unwrap(),
        );

        let step = begin_source_closure::<String>(
            PackageRootSourceRequest::ExternalLocal {
                requested_root: root_acquired
                    .source_capture()
                    .canonical_live_root()
                    .to_path_buf(),
                source_context: context,
            },
            root_custody,
            PackageSourceClosureLimits::default(),
        )
        .unwrap();
        let SourceClosureStep::Request(pending) = step else {
            panic!("expected pending Build dependency resolution");
        };
        assert_eq!(pending.purpose(), DependencyPurpose::Build);
        let SourceClosureStep::Complete(closure) = pending.complete::<String>(dep_custody).unwrap()
        else {
            panic!("expected closure to complete after Build dependency resolution");
        };

        let subject = CanonicalSourceClosureSubject::from_resolved(
            &closure.for_exact_target(deployment_target),
            CanonicalSourceClosureSubjectLimits::default(),
        )
        .unwrap();
        let source_text = subject
            .canonical_text(CanonicalSourceClosureSubjectLimits::default())
            .unwrap();

        let accepted_root_request = udp_request(9101, host);
        let ungranted_root_request = udp_request(9102, host);
        let accepted_build_request = udp_request(9201, host);
        let ungranted_build_request = udp_request(9202, host);

        let mut lock_text = String::from("omega_lock 4\ntargets 1\n");
        lock_text.push_str(&format!(
            "target {}\n",
            deployment_target.identity().as_str()
        ));
        append_section(&mut lock_text, "source", &source_text);
        lock_text.push_str(&format!("occurrences {}\n", subject.packages().len()));

        for (index, package) in subject.packages().iter().enumerate() {
            let package_id = package.key().identity();
            let is_root = package.key() == subject.root().selected().key();
            let (purpose, checked_target, requests): (
                DependencyPurpose,
                TargetProfile,
                &[RestrictedBuildRequest],
            ) = if is_root {
                (
                    DependencyPurpose::Product,
                    deployment_target,
                    std::slice::from_ref(&accepted_root_request),
                )
            } else {
                (
                    DependencyPurpose::Build,
                    host,
                    std::slice::from_ref(&accepted_build_request),
                )
            };
            let checked_context = PackageCheckedContext::new(purpose, checked_target, Some(host));
            lock_text.push_str(&format!(
                "occurrence {index} {} {} {}\n",
                purpose.name(),
                host.identity().as_str(),
                checked_target.identity().as_str()
            ));
            let acceptance = format_occurrence_acceptance(package_id, checked_target, requests);
            append_section(&mut lock_text, "acceptance", &acceptance);
            let compilation = format_empty_compilation(package_id, checked_context);
            append_section(&mut lock_text, "compilation", &compilation);
        }

        let decisions_text = format!(
            "omega-policy-decisions 2\nsource {}\nbaseline none\ncomparison {}\ndecisions 0\nend\n",
            Hex(subject.fingerprint().as_bytes()),
            Hex(&[0x11u8; 32]),
        );
        append_section(&mut lock_text, "decisions", &decisions_text);
        lock_text.push_str("end_target\nend\n");

        let lock = PackageLock::recover_text(&lock_text, PackageLockRecoveryLimits::default())
            .expect("cross-target lockfile with Build occurrence must validate");
        let section = lock.target(deployment_target).unwrap();
        let site = RestrictedBuildSite {
            subject: None,
            program: [0x22u8; 32],
            entry: "Build::configure".to_owned(),
        };

        // Cross-target Build dependency must resolve against `(Build, host, Some(host))`.
        let mut build_grants = OccurrenceBuildGrants::for_source(
            &[section],
            &dep_acquired,
            host,
            Some(DependencyPurpose::Build),
        )
        .expect("cross-target Build dependency must find its host-checked lock occurrence");
        assert!(build_grants.admits(&site, &accepted_build_request).unwrap());
        assert!(
            !build_grants
                .admits(&site, &ungranted_build_request)
                .unwrap()
        );

        // Wrong build host must fail closed.
        assert!(
            OccurrenceBuildGrants::for_source(
                &[section],
                &dep_acquired,
                TargetProfile::WindowsX64,
                Some(DependencyPurpose::Build),
            )
            .is_none()
        );

        // Root Product occurrence continues to resolve against `(Product, section.target(), Some(host))`.
        let mut root_grants =
            OccurrenceBuildGrants::for_source(&[section], &root_acquired, host, None)
                .expect("root Product occurrence must find its target-checked lock occurrence");
        assert!(root_grants.admits(&site, &accepted_root_request).unwrap());
        assert!(!root_grants.admits(&site, &ungranted_root_request).unwrap());
    }
}
