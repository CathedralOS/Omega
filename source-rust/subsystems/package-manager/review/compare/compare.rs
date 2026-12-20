// Mechanism (Notes Last Updated: 2026-12-17)
//
// We compare one complete fresh `CompilerIssuedPackageReviewSet` against an
// accepted `PackageLockTarget` baseline (or an explicit empty initial baseline)
// via `compare_package_policy_changes`, producing a normalized
// `PackagePolicyChangeSet` without reacquiring old sources or re-running the
// compiler.
//
// Comparison validates and projects candidate rows (`projection.rs`), walks the
// sorted union of baseline and candidate packages per purpose (`assembly.rs`,
// `merge.rs`), binds both inert policy rows and fresh issuer provenance into
// domain-separated BLAKE3 `PackagePolicyChangeFingerprint`s (`fingerprints.rs`),
// derives shortest canonical dependency paths (`paths.rs`), and detects
// root-role contract breaks (`ReviewOnlyRootRoleChange`) and requester-local
// source replacements (`replacements.rs`) under aggregate `Budget` ceilings
// (`limits.rs`).

// Scope Boundary
//
// This module computes deterministic policy diffs and decision subjects from
// already-checked reviews and retained lock baselines. It does not execute
// Builds, render editable review documents, or resolve user accept/reject
// choices (`review/decision`).

mod assembly;
mod fingerprints;
mod limits;
mod merge;
mod paths;
mod projection;
mod replacements;

pub(crate) use limits::PackagePolicyChangeLimits;
pub(crate) use replacements::{PackagePolicyReplacementSite, PackagePolicySourceReplacement};

use crate::declarations::BuildDeclarationKind;
use crate::declarations::PackageKey;
use crate::declarations::dependencies::DependencyPurpose;
use crate::lock::PackageLockTarget;
use crate::lock::{PackageAcceptanceRow, PackageCheckedContext, PackageOccurrenceRosterError};
use crate::resolution::graph::{
    CanonicalSourceClosureSubject, CanonicalSourceClosureSubjectError,
    CanonicalSourceClosureSubjectFingerprint, ExactTargetPackageSourceClosure,
};
use crate::review::CompilerIssuedPackageReviewSet;
use crate::review::timings;
use build_consent::source_acquisition::ImmutableSourceResolution;
use limits::Budget;
use package_compilation::build_execution::RestrictedBuildRequest;
use review_evidence::encoding::PackageReviewEncodingError;
use review_evidence::record::PackagePolicyRowKind;
use semantic_vocabulary::PackageKeyIdentity;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ReviewOnlyRootRoleContract {
    DependencyCompatibility,
    ApplicationActivation,
    SharedLibraryExports,
}

impl ReviewOnlyRootRoleContract {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DependencyCompatibility => "dependency-compatibility",
            Self::ApplicationActivation => "application-activation",
            Self::SharedLibraryExports => "shared-library-exports",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ReviewOnlyRootRoleChange {
    root: PackageKey,
    baseline_role: BuildDeclarationKind,
    candidate_role: BuildDeclarationKind,
    broken_contract: ReviewOnlyRootRoleContract,
}

impl ReviewOnlyRootRoleChange {
    pub fn root(&self) -> &PackageKey {
        &self.root
    }

    pub const fn baseline_role(&self) -> BuildDeclarationKind {
        self.baseline_role
    }

    pub const fn candidate_role(&self) -> BuildDeclarationKind {
        self.candidate_role
    }

    pub const fn broken_contract(&self) -> ReviewOnlyRootRoleContract {
        self.broken_contract
    }
}

#[derive(Debug)]
pub(crate) enum PackagePolicyChangeError {
    TargetMismatch,
    CandidateReview {
        package: Option<Box<PackageKey>>,
        reason: &'static str,
    },
    SourceSubject(CanonicalSourceClosureSubjectError),
    Projection {
        package: Box<PackageKey>,
        error: PackageReviewEncodingError,
    },
    InvalidSourcePath {
        package: Box<PackageKey>,
    },
    OccurrenceRoster,
    LimitExceeded {
        resource: &'static str,
        maximum: usize,
    },
    AllocationFailed,
}

impl fmt::Display for PackagePolicyChangeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TargetMismatch => {
                formatter.write_str("normalized policy comparison requires one exact target")
            }
            Self::CandidateReview { package, reason } => write!(
                formatter,
                "invalid fresh candidate review {package:?}: {reason}"
            ),
            Self::SourceSubject(error) => {
                write!(formatter, "invalid candidate source subject: {error}")
            }
            Self::Projection { package, error } => write!(
                formatter,
                "cannot project normalized policy rows for {package:?}: {error}"
            ),
            Self::InvalidSourcePath { package } => write!(
                formatter,
                "source subject has no bounded path to {package:?}"
            ),
            Self::OccurrenceRoster => {
                formatter.write_str("source subject does not yield a complete occurrence roster")
            }
            Self::LimitExceeded { resource, maximum } => write!(
                formatter,
                "normalized policy comparison exceeds {resource} limit {maximum}"
            ),
            Self::AllocationFailed => {
                formatter.write_str("normalized policy comparison allocation failed")
            }
        }
    }
}

impl std::error::Error for PackagePolicyChangeError {}

impl From<PackageOccurrenceRosterError> for PackagePolicyChangeError {
    fn from(error: PackageOccurrenceRosterError) -> Self {
        match error {
            PackageOccurrenceRosterError::AllocationFailed => Self::AllocationFailed,
            PackageOccurrenceRosterError::UnknownPackage
            | PackageOccurrenceRosterError::UnreachablePackage => Self::OccurrenceRoster,
        }
    }
}

pub(crate) fn compare_package_policy_changes(
    accepted: Option<&PackageLockTarget>,
    candidate: &CompilerIssuedPackageReviewSet,
    candidate_sources: &ExactTargetPackageSourceClosure<'_>,
    limits: PackagePolicyChangeLimits,
) -> Result<PackagePolicyChangeSet, PackagePolicyChangeError> {
    let _stage = timings::stage("policy_change_comparison");
    let mut budget = Budget::new(limits);
    if accepted.is_some_and(|old| old.target() != candidate_sources.target_profile()) {
        return Err(PackagePolicyChangeError::TargetMismatch);
    }
    let source =
        CanonicalSourceClosureSubject::from_resolved(candidate_sources, budget.subject_limits())
            .map_err(PackagePolicyChangeError::SourceSubject)?;
    let (reviews, candidate_roster) =
        projection::candidate(candidate, candidate_sources, &source, &mut budget)?;
    budget.context(source.canonical_bytes().len())?;
    if let Some(old) = accepted {
        budget.context(old.source().canonical_bytes().len())?;
    }
    let mut context = fingerprints::context(accepted, &source);
    let (mut packages, package_identities) = assembly::packages(
        accepted,
        &source,
        &candidate_roster,
        &reviews,
        &mut budget,
        &mut context,
    )?;
    let fingerprint = PackagePolicyChangeFingerprint(context.finalize().into());
    for (package, key_identity) in packages.iter_mut().zip(package_identities) {
        fingerprints::finish_package(fingerprint, package, key_identity);
    }
    let root_key_changed = accepted
        .is_some_and(|old| old.source().root().selected().key() != source.root().selected().key());
    let root_changed = root_key_changed
        || accepted.is_some_and(|old| old.source().root_role() != source.root_role());
    let source_subject_changed = accepted.is_some_and(|old| {
        old.source().fingerprint() != source.fingerprint()
            && !old.source().same_source_graph(&source)
    });
    let root_role_change = if root_key_changed {
        None
    } else {
        accepted
            .map(|old| role_change(old.source(), &source, &mut budget))
            .transpose()?
            .flatten()
    };
    let source_replacements = replacements::compare(
        accepted.map(PackageLockTarget::source),
        &source,
        fingerprint,
        &mut budget,
    )?;
    Ok(PackagePolicyChangeSet {
        baseline_source_subject: accepted.map(|old| old.source().fingerprint().clone()),
        candidate_source_subject: source.fingerprint().clone(),
        fingerprint,
        root_changed,
        source_subject_changed,
        root_role_change,
        source_replacements,
        packages,
    })
}

fn broken_root_role_contract(
    old_role: BuildDeclarationKind,
    new_role: BuildDeclarationKind,
) -> Option<ReviewOnlyRootRoleContract> {
    if old_role == new_role {
        return None;
    }
    match (old_role, new_role) {
        (
            BuildDeclarationKind::Package,
            BuildDeclarationKind::Application | BuildDeclarationKind::SharedLibrary,
        ) => Some(ReviewOnlyRootRoleContract::DependencyCompatibility),
        (
            BuildDeclarationKind::Application,
            BuildDeclarationKind::Package | BuildDeclarationKind::SharedLibrary,
        ) => Some(ReviewOnlyRootRoleContract::ApplicationActivation),
        (
            BuildDeclarationKind::SharedLibrary,
            BuildDeclarationKind::Package | BuildDeclarationKind::Application,
        ) => Some(ReviewOnlyRootRoleContract::SharedLibraryExports),
        (BuildDeclarationKind::Workspace, _)
        | (_, BuildDeclarationKind::Workspace)
        | (BuildDeclarationKind::Package, BuildDeclarationKind::Package)
        | (BuildDeclarationKind::Application, BuildDeclarationKind::Application)
        | (BuildDeclarationKind::SharedLibrary, BuildDeclarationKind::SharedLibrary) => None,
    }
}

fn role_change(
    old: &CanonicalSourceClosureSubject,
    new: &CanonicalSourceClosureSubject,
    budget: &mut Budget,
) -> Result<Option<ReviewOnlyRootRoleChange>, PackagePolicyChangeError> {
    if old.root().selected().key() != new.root().selected().key() {
        return Ok(None);
    }
    let Some(broken_contract) = broken_root_role_contract(old.root_role(), new.root_role()) else {
        return Ok(None);
    };
    budget.key(old.root().selected().key())?;
    Ok(Some(ReviewOnlyRootRoleChange {
        root: old.root().selected().key().clone(),
        baseline_role: old.root_role(),
        candidate_role: new.root_role(),
        broken_contract,
    }))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum PackagePolicyChangeKind {
    Added,
    Removed,
    Changed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct PackagePolicyChangeFingerprint([u8; 32]);
impl PackagePolicyChangeFingerprint {
    pub const fn digest(self) -> [u8; 32] {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackagePolicyRowChange {
    baseline_context: Option<PackageCheckedContext>, // Present iff `baseline` is `Some`.
    candidate_context: Option<PackageCheckedContext>, // Present iff `candidate` is `Some`.
    baseline: Option<PackageAcceptanceRow>,
    candidate: Option<PackageAcceptanceRow>,
    change: PackagePolicyChangeKind,
    requires_decision: bool,
    audit_recommended: bool,
    fingerprint: PackagePolicyChangeFingerprint, // Populated in `fingerprints::finish_package` after the comparison context finalizes.
}
impl PackagePolicyRowChange {
    pub const fn baseline_context(&self) -> Option<PackageCheckedContext> {
        self.baseline_context
    }
    pub const fn candidate_context(&self) -> Option<PackageCheckedContext> {
        self.candidate_context
    }
    fn row(&self) -> &PackageAcceptanceRow {
        self.candidate
            .as_ref()
            .or(self.baseline.as_ref())
            .expect("delta contains one row")
    }
    pub fn kind(&self) -> PackagePolicyRowKind {
        self.row().kind()
    }
    pub const fn change(&self) -> PackagePolicyChangeKind {
        self.change
    }
    pub const fn baseline(&self) -> Option<&PackageAcceptanceRow> {
        self.baseline.as_ref()
    }
    pub const fn candidate(&self) -> Option<&PackageAcceptanceRow> {
        self.candidate.as_ref()
    }
    pub const fn requires_decision(&self) -> bool {
        self.requires_decision
    }
    pub const fn audit_recommended(&self) -> bool {
        self.audit_recommended
    }
    pub const fn fingerprint(&self) -> PackagePolicyChangeFingerprint {
        self.fingerprint
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackagePolicyDependencyPath {
    root: PackageKeyIdentity,
    steps: Vec<PackagePolicyDependencyPathStep>,
}
impl PackagePolicyDependencyPath {
    pub const fn root(&self) -> PackageKeyIdentity {
        self.root
    }
    pub fn steps(&self) -> &[PackagePolicyDependencyPathStep] {
        &self.steps
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackagePolicyDependencyPathStep {
    requester: PackageKeyIdentity,
    purpose: DependencyPurpose,
    dependency_index: usize,
    alias: String,
    target: PackageKeyIdentity,
}
impl PackagePolicyDependencyPathStep {
    pub const fn dependency_index(&self) -> usize {
        self.dependency_index
    }
    pub fn alias(&self) -> &str {
        &self.alias
    }
    pub const fn target(&self) -> PackageKeyIdentity {
        self.target
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackagePolicyPackageChange {
    key: PackageKey,
    baseline_resolution: Option<ImmutableSourceResolution>,
    candidate_resolution: Option<ImmutableSourceResolution>,
    baseline_path: Option<PackagePolicyDependencyPath>,
    candidate_path: Option<PackagePolicyDependencyPath>,
    restricted_build_requests: Vec<RestrictedBuildRequest>, // Normalized restricted build-host requests surfaced beside product-authority rows.
    baseline_occurrence_contexts: Vec<PackageCheckedContext>, // Occurrences the accepted baseline consented to.
    candidate_occurrence_contexts: Vec<PackageCheckedContext>, // Occurrences the candidate review answers for.
    source_changed: bool,
    source_association_changed: bool,
    audit_recommended: bool,
    rows: Vec<PackagePolicyRowChange>,
    fingerprint: PackagePolicyChangeFingerprint,
}
impl PackagePolicyPackageChange {
    pub const fn key(&self) -> &PackageKey {
        &self.key
    }
    pub const fn baseline_resolution(&self) -> Option<&ImmutableSourceResolution> {
        self.baseline_resolution.as_ref()
    }
    pub const fn candidate_resolution(&self) -> Option<&ImmutableSourceResolution> {
        self.candidate_resolution.as_ref()
    }
    pub const fn baseline_path(&self) -> Option<&PackagePolicyDependencyPath> {
        self.baseline_path.as_ref()
    }
    pub const fn candidate_path(&self) -> Option<&PackagePolicyDependencyPath> {
        self.candidate_path.as_ref()
    }
    pub const fn source_changed(&self) -> bool {
        self.source_changed
    }
    pub const fn source_association_changed(&self) -> bool {
        self.source_association_changed
    }
    pub fn restricted_build_requests(&self) -> &[RestrictedBuildRequest] {
        &self.restricted_build_requests
    }
    pub(crate) fn baseline_occurrence_contexts(&self) -> &[PackageCheckedContext] {
        &self.baseline_occurrence_contexts
    }
    pub(crate) fn candidate_occurrence_contexts(&self) -> &[PackageCheckedContext] {
        &self.candidate_occurrence_contexts
    }
    pub(crate) fn occurrence_contexts_changed(&self) -> bool {
        self.baseline_occurrence_contexts != self.candidate_occurrence_contexts
    }
    pub const fn audit_recommended(&self) -> bool {
        self.audit_recommended
    }
    pub fn rows(&self) -> &[PackagePolicyRowChange] {
        &self.rows
    }
    pub fn requires_decision(&self) -> bool {
        self.rows
            .iter()
            .any(PackagePolicyRowChange::requires_decision)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackagePolicyChangeSet {
    baseline_source_subject: Option<CanonicalSourceClosureSubjectFingerprint>,
    candidate_source_subject: CanonicalSourceClosureSubjectFingerprint,
    fingerprint: PackagePolicyChangeFingerprint, // Domain-separated BLAKE3 over both source subjects, all occurrences, and issuer provenance.
    root_changed: bool,
    source_subject_changed: bool,
    root_role_change: Option<ReviewOnlyRootRoleChange>, // Only emitted when the root key is unchanged but its package/application/shared-library role changed.
    source_replacements: Vec<PackagePolicySourceReplacement>,
    packages: Vec<PackagePolicyPackageChange>,
}
impl PackagePolicyChangeSet {
    pub const fn baseline_source_subject(
        &self,
    ) -> Option<&CanonicalSourceClosureSubjectFingerprint> {
        self.baseline_source_subject.as_ref()
    }
    pub const fn candidate_source_subject(&self) -> &CanonicalSourceClosureSubjectFingerprint {
        &self.candidate_source_subject
    }
    pub const fn fingerprint(&self) -> PackagePolicyChangeFingerprint {
        self.fingerprint
    }
    pub const fn root_role_change(&self) -> Option<&ReviewOnlyRootRoleChange> {
        self.root_role_change.as_ref()
    }
    pub fn packages(&self) -> &[PackagePolicyPackageChange] {
        &self.packages
    }
    pub fn requires_decision(&self) -> bool {
        self.root_role_change.is_some()
            || !self.source_replacements.is_empty()
            || self
                .packages
                .iter()
                .any(PackagePolicyPackageChange::requires_decision)
    }
    pub(crate) fn audit_recommended(&self) -> bool {
        self.source_subject_changed
            || self
                .packages
                .iter()
                .any(PackagePolicyPackageChange::audit_recommended)
    }

    pub(crate) fn source_replacements(&self) -> &[PackagePolicySourceReplacement] {
        &self.source_replacements
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declarations::PackageName;
    use crate::declarations::dependencies::read::DependencyProjections;
    use crate::resolution::graph::reconcile::{
        PackageSourceClosureLimits, SourceClosureStep, begin_source_closure,
    };
    use crate::resolution::graph::{CanonicalSourceClosureSubjectLimits, PackageRootSourceRequest};
    use crate::resolution::source::{
        PackageSourceCustody, PackageSourceMaterialization, PackageSourceNavigation,
        PackageSourceSelectionEvidence,
    };
    use build_consent::source_acquisition::{
        ExternalLocalLineage, ExternalSourceContext, LocalSourceLimits, SourceContentDigest,
        SourceLineage,
    };
    use target::TargetProfile;

    fn root_subject(name: &str, role: BuildDeclarationKind) -> CanonicalSourceClosureSubject {
        let context = ExternalSourceContext::derive(b"root-role-change-test");
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../tests/fixtures/build/pass/separate_build_product_imports_exit");
        let acquired = crate::resolution::source::AcquiredBuildSource::capture_local(
            &root,
            LocalSourceLimits::default(),
            context.clone(),
        )
        .unwrap();
        let captured = acquired.source_capture();
        let lineage = SourceLineage::ExternalLocal(
            ExternalLocalLineage::from_canonical_path(
                captured.canonical_live_root().to_str().unwrap().to_owned(),
                context.clone(),
            )
            .unwrap(),
        );
        let key = PackageKey::new(PackageName::parse(name).unwrap(), lineage);
        let resolution = ImmutableSourceResolution::external_local(SourceContentDigest::derive(
            captured.normalized().content_identity.as_bytes(),
        ));
        let custody = PackageSourceCustody::from_resolved_parts(
            key,
            role,
            resolution,
            PackageSourceMaterialization::from_local(captured.normalized()),
            captured.canonical_live_root().to_path_buf(),
            PackageSourceNavigation::Root,
            PackageSourceSelectionEvidence::Root,
            LocalSourceLimits::default(),
            DependencyProjections::from_executed_requests(std::iter::empty()).unwrap(),
        );
        let SourceClosureStep::Complete(closure) = begin_source_closure::<String>(
            PackageRootSourceRequest::ExternalLocal {
                requested_root: captured.canonical_live_root().to_path_buf(),
                source_context: context,
            },
            custody,
            PackageSourceClosureLimits::default(),
        )
        .unwrap() else {
            panic!("single-root closure must complete immediately");
        };
        let target = TargetProfile::LinuxX64;
        CanonicalSourceClosureSubject::from_resolved(
            &closure.for_exact_target(target),
            CanonicalSourceClosureSubjectLimits::default(),
        )
        .unwrap()
    }

    #[test]
    fn root_role_changes_require_decisions_for_all_shared_library_transitions() {
        let roles = [
            BuildDeclarationKind::Package,
            BuildDeclarationKind::Application,
            BuildDeclarationKind::SharedLibrary,
        ];
        for role in roles {
            assert_eq!(broken_root_role_contract(role, role), None);
        }
        assert_eq!(
            broken_root_role_contract(
                BuildDeclarationKind::Package,
                BuildDeclarationKind::Application,
            ),
            Some(ReviewOnlyRootRoleContract::DependencyCompatibility)
        );
        assert_eq!(
            broken_root_role_contract(
                BuildDeclarationKind::Package,
                BuildDeclarationKind::SharedLibrary,
            ),
            Some(ReviewOnlyRootRoleContract::DependencyCompatibility)
        );
        assert_eq!(
            broken_root_role_contract(
                BuildDeclarationKind::Application,
                BuildDeclarationKind::Package,
            ),
            Some(ReviewOnlyRootRoleContract::ApplicationActivation)
        );
        assert_eq!(
            broken_root_role_contract(
                BuildDeclarationKind::Application,
                BuildDeclarationKind::SharedLibrary,
            ),
            Some(ReviewOnlyRootRoleContract::ApplicationActivation)
        );
        assert_eq!(
            broken_root_role_contract(
                BuildDeclarationKind::SharedLibrary,
                BuildDeclarationKind::Package,
            ),
            Some(ReviewOnlyRootRoleContract::SharedLibraryExports)
        );
        assert_eq!(
            broken_root_role_contract(
                BuildDeclarationKind::SharedLibrary,
                BuildDeclarationKind::Application,
            ),
            Some(ReviewOnlyRootRoleContract::SharedLibraryExports)
        );
        assert_eq!(
            ReviewOnlyRootRoleContract::SharedLibraryExports.as_str(),
            "shared-library-exports"
        );
        assert_eq!(
            broken_root_role_contract(
                BuildDeclarationKind::Workspace,
                BuildDeclarationKind::SharedLibrary,
            ),
            None
        );

        let package_root = root_subject("demo_root", BuildDeclarationKind::Package);
        let app_root = root_subject("demo_root", BuildDeclarationKind::Application);
        let shared_root = root_subject("demo_root", BuildDeclarationKind::SharedLibrary);
        let other_shared = root_subject("other_root", BuildDeclarationKind::SharedLibrary);

        let mut budget = Budget::new(PackagePolicyChangeLimits::default());

        // Same root key + role transition involving SharedLibrary produces a blocking finding.
        let pkg_to_shared = role_change(&package_root, &shared_root, &mut budget)
            .unwrap()
            .expect("Package -> SharedLibrary must require a root-role decision");
        assert_eq!(
            pkg_to_shared.broken_contract(),
            ReviewOnlyRootRoleContract::DependencyCompatibility
        );
        assert_eq!(pkg_to_shared.baseline_role(), BuildDeclarationKind::Package);
        assert_eq!(
            pkg_to_shared.candidate_role(),
            BuildDeclarationKind::SharedLibrary
        );

        let app_to_shared = role_change(&app_root, &shared_root, &mut budget)
            .unwrap()
            .expect("Application -> SharedLibrary must require a root-role decision");
        assert_eq!(
            app_to_shared.broken_contract(),
            ReviewOnlyRootRoleContract::ApplicationActivation
        );

        let shared_to_pkg = role_change(&shared_root, &package_root, &mut budget)
            .unwrap()
            .expect("SharedLibrary -> Package must require a root-role decision");
        assert_eq!(
            shared_to_pkg.broken_contract(),
            ReviewOnlyRootRoleContract::SharedLibraryExports
        );

        let shared_to_app = role_change(&shared_root, &app_root, &mut budget)
            .unwrap()
            .expect("SharedLibrary -> Application must require a root-role decision");
        assert_eq!(
            shared_to_app.broken_contract(),
            ReviewOnlyRootRoleContract::SharedLibraryExports
        );

        // Unchanged role or changed root key yields no root-role change.
        assert_eq!(
            role_change(&shared_root, &shared_root, &mut budget).unwrap(),
            None
        );
        assert_eq!(
            role_change(&package_root, &other_shared, &mut budget).unwrap(),
            None
        );
    }
}
