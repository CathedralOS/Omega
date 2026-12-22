// Observational project package inspection (`omega packages`).
//
// We drive inspection through a strict two-phase transaction:
// `PackageInspectionTransaction::prepare` reads `(build.omg, omega.lock)` upfront
// and selects the ordered target list, then `PreparedPackageInspection` acquires
// the shared source graph once across all admitted targets, tags it with an
// `Arc<InspectionIdentity>` token so sources from another inspection cannot be
// mixed in, steps through each target in order via `review_target` while staying
// under `MAXIMUM_REPORT_BYTES`, and re-reads `(build.omg, omega.lock)` at `finish`
// to reject concurrent edits that happened while inspection ran.
//
// Scope boundary: this module is strictly observational. It never recovers
// pending publications, alters proposal or lock files, refreshes Git selectors,
// or resolves review decisions (`requires_decision` is reported only).

use crate::dependencies::LOCAL_PROJECT_CONTEXT;
use package_compilation::build_execution::{BuildSnapshotCapture, BuildSnapshotRequest};
#[path = "report/report.rs"]
mod report;
mod sources;

use crate::build_session::{PackageBuildSession, PackageSourceBindings};
use crate::lock::{PackageLock, PackageLockRecoveryLimits, PackageLockTarget};
use crate::lockfile::publication::{PackagePublicationLimits, ProjectFileInspection};
use crate::resolution::graph::{
    CanonicalRootSourceRequest, GitDependencyPins, GitResolutionOptions, PackageRootSourceRequest,
};
use crate::resolution::source::{AcquiredBuildSource, BuildSourceAcquisitions};
use crate::transaction::CommandStorage;
use build_consent::source_acquisition::SourceResolver;
use build_consent::source_acquisition::git::resolution::GitExactRevisionAcquisition;
use build_consent::source_acquisition::{ExternalSourceContext, LocalSourceLimits};
pub use sources::PackageInspectionSources;
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use target::TargetProfile;

#[derive(Debug, Clone)]
pub struct PackageInspectionOptions {
    pub programs: package_compilation::build_execution::BuildProgramInvocation,
    pub network: package_compilation::build_execution::BuildNetworkInvocation,
    pub project_root: PathBuf,
    pub targets: Vec<TargetProfile>, // empty selects every accepted target, or the host for an unlocked project
    pub details: bool, // include full compiler-owned normalized policy after the readable summary
    pub offline: bool, // restrict Git acquisition to cached exact pins, without selector refresh
    pub build_inputs: Option<package_compilation::BuildSourceCaptureRequest>, // caller-selected immutable root inputs relative to the project source root
    pub build_directories: platform_custody::directory_mappings::DirectoryMappings, // caller-mapped Build directories
}

#[derive(Debug)]
pub struct PackageInspectionOutcome {
    pub report: String,
    pub complete: bool, // false means at least one target has no fresh compiler findings
    pub requires_decision: bool, // inspection reports required changes but never resolves their decisions
}

// Audit is a package command too: retain its existing typed failure owner
// instead of reducing review/consent errors to strings at this boundary.
pub type PackageInspectionError = crate::PackageCommandError;

fn failure(error: impl fmt::Display) -> PackageInspectionError {
    PackageInspectionError::from(error.to_string())
}

pub struct PackageInspectionTransaction {
    files: ProjectFileInspection,
    options: PackageInspectionOptions,
}

impl PackageInspectionTransaction {
    pub fn open(options: PackageInspectionOptions) -> Result<Self, PackageInspectionError> {
        let files =
            ProjectFileInspection::open(&options.project_root, PackagePublicationLimits::default())
                .map_err(failure)?;
        Ok(Self { files, options })
    }

    pub fn project_root(&self) -> &Path {
        self.files.project_root()
    }

    pub fn prepare<'inspection>(
        &'inspection self,
        storage: Option<&'inspection SourceResolver>,
    ) -> Result<PreparedPackageInspection<'inspection>, PackageInspectionError> {
        let before = self.files.read_pair().map_err(failure)?;
        let accepted = before
            .1
            .as_deref()
            .map(|bytes| {
                let text = std::str::from_utf8(bytes).map_err(failure)?;
                PackageLock::recover_text(text, PackageLockRecoveryLimits::default())
                    .map_err(failure)
            })
            .transpose()?;
        let targets = select_targets(self.options.targets.clone(), accepted.as_ref())?;
        let storage = CommandStorage::open(storage, self.project_root()).map_err(failure);
        let build_directories = self.options.build_directories.clone();
        let build_snapshot = match (
            self.options.build_inputs.clone(),
            !build_directories.is_empty(),
        ) {
            (Some(inputs), true) => Some(
                BuildSnapshotRequest::scoped(Vec::new(), inputs)
                    .with_directories(build_directories),
            ),
            (Some(inputs), false) => Some(BuildSnapshotRequest::scoped(Vec::new(), inputs)),
            (None, true) => Some(
                BuildSnapshotRequest::for_activation(false).with_directories(build_directories),
            ),
            (None, false) => None,
        };
        Ok(PreparedPackageInspection {
            identity: Arc::new(InspectionIdentity),
            transaction: self,
            before,
            accepted,
            targets,
            storage,
            build_snapshot,
            completed_targets: 0,
            outcome: PackageInspectionOutcome {
                report: String::new(),
                complete: true,
                requires_decision: false,
            },
        })
    }
}

pub struct PreparedPackageInspection<'inspection> {
    identity: Arc<InspectionIdentity>, // Pointer-compared against `PackageInspectionSources` to prevent cross-session mixups.
    transaction: &'inspection PackageInspectionTransaction,
    before: (Vec<u8>, Option<Vec<u8>>), // Snapshot of `(build.omg, omega.lock)` bytes verified unchanged in `finish`.
    accepted: Option<PackageLock>,
    targets: Vec<TargetProfile>, // Ordered, deduplicated targets that `review_target` must visit sequentially.
    storage: Result<CommandStorage<'inspection>, PackageInspectionError>,
    build_snapshot: Option<BuildSnapshotRequest>,
    completed_targets: usize, // Cursor into `targets`; must reach `targets.len()` before `finish`.
    outcome: PackageInspectionOutcome,
}

struct InspectionIdentity;

const MAXIMUM_REPORT_BYTES: usize = 64 * 1024 * 1024;

impl PreparedPackageInspection<'_> {
    pub fn targets(&self) -> &[TargetProfile] {
        &self.targets
    }

    pub fn acquire_root(&self) -> Result<AcquiredBuildSource, PackageInspectionError> {
        let entire = build_consent::source_acquisition::SourceCaptureRequest::entire_tree();
        let discovered;
        let selected = match self
            .build_snapshot
            .as_ref()
            .map(|snapshot| snapshot.capture())
        {
            Some(BuildSnapshotCapture::Scoped(selected)) => selected,
            Some(
                BuildSnapshotCapture::PackageInventory | BuildSnapshotCapture::RequiredSources,
            ) => &entire,
            None => {
                discovered = crate::dependencies::discover_package_command_source_request(
                    self.transaction.project_root(),
                    Path::new("build.omg"),
                    None,
                );
                &discovered
            }
        };
        let acquired = AcquiredBuildSource::capture_selected_local(
            self.transaction.project_root(),
            LocalSourceLimits::default(),
            ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
            selected,
        )
        .map_err(failure)?;
        acquired
            .require_compilation_source(Path::new("build.omg"))
            .map_err(failure)?;
        Ok(acquired)
    }

    pub fn build_snapshot(&self) -> Option<&BuildSnapshotRequest> {
        self.build_snapshot.as_ref()
    }

    pub fn source_acquisitions(
        &self,
    ) -> Result<BuildSourceAcquisitions<'_>, PackageInspectionError> {
        let storage = self.storage.as_ref().map_err(failure)?.resolver();
        let source = self
            .accepted
            .as_ref()
            .and_then(|lock| lock.targets().first())
            .map(PackageLockTarget::source);
        let context = ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT);
        if let Some(source) = source
            && !matches!(
                source.root().request(),
                CanonicalRootSourceRequest::ExternalLocal {
                    requested_root,
                    source_context,
                } if requested_root
                    == self
                        .transaction
                        .project_root()
                        .as_os_str()
                        .as_encoded_bytes()
                    && source_context == &context
            )
        {
            return Err(failure(
                "accepted inspection pins belong to another root request",
            ));
        }
        let acquisition = if self.transaction.options.offline {
            GitExactRevisionAcquisition::Offline
        } else {
            GitExactRevisionAcquisition::AllowFetch
        };
        let pins = source
            .map(|source| GitDependencyPins::new(source, &[], acquisition))
            .transpose()
            .map_err(failure)?;
        let mut acquisitions = BuildSourceAcquisitions::new(
            storage,
            GitResolutionOptions {
                pins,
                offline: self.transaction.options.offline,
            },
            self.root_request(),
        );
        acquisitions
            .select_reviewed_root(self.accepted.as_ref(), &self.targets)
            .map_err(failure)?;
        if let Some(source) = source {
            acquisitions.require_locked_graph(source);
        }
        Ok(acquisitions)
    }

    fn root_request(&self) -> PackageRootSourceRequest {
        PackageRootSourceRequest::ExternalLocal {
            requested_root: self.transaction.project_root().to_path_buf(),
            source_context: ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
        }
    }

    pub fn complete_source_resolution(
        &self,
        resolved: crate::project::ResolvedPackageProject,
    ) -> Result<PackageInspectionSources, PackageInspectionError> {
        let closure = resolved.sources.into_source_closure();
        if closure.source_requests().root().request() != &self.root_request() {
            return Err(failure(
                "executed inspection sources belong to another project",
            ));
        }
        Ok(PackageInspectionSources {
            builds: resolved.builds,
            closure,
            identity: Arc::clone(&self.identity),
        })
    }

    pub fn review_target(
        &mut self,
        target: TargetProfile,
        sources: Result<&PackageInspectionSources, &PackageInspectionError>,
        session: &mut PackageBuildSession,
        source_bindings: &mut PackageSourceBindings,
    ) -> Result<(), PackageInspectionError> {
        if self.targets.get(self.completed_targets) != Some(&target) {
            return Err(failure(
                "inspection target does not match the next admitted target",
            ));
        }
        if let Ok(sources) = sources
            && !Arc::ptr_eq(&sources.identity, &self.identity)
        {
            return Err(failure("resolved sources belong to another inspection"));
        }
        let baseline = self.accepted.as_ref().and_then(|lock| lock.target(target));
        let fresh = match sources {
            Ok(sources) => sources::review(
                sources,
                target,
                baseline,
                self.build_snapshot.as_ref(),
                session,
                source_bindings,
            ),
            Err(error) => Err(failure(error)),
        };
        let available = match &fresh {
            Ok((source, reviews, changes)) => {
                self.outcome.requires_decision |= changes.requires_decision();
                Some((source, reviews, changes))
            }
            Err(_) => {
                self.outcome.complete = false;
                None
            }
        };
        let unavailable = fresh.as_ref().err().map(ToString::to_string);
        let section = report::render(
            target,
            baseline,
            available,
            unavailable.as_deref(),
            MAXIMUM_REPORT_BYTES.saturating_sub(self.outcome.report.len()),
            self.transaction.options.details,
        )
        .map_err(failure)?;
        self.outcome
            .report
            .try_reserve(section.len())
            .map_err(failure)?;
        self.outcome.report.push_str(&section);
        self.completed_targets += 1;
        Ok(())
    }

    pub fn finish(self) -> Result<PackageInspectionOutcome, PackageInspectionError> {
        if self.completed_targets != self.targets.len() {
            return Err(failure(
                "inspection requires findings for every admitted target",
            ));
        }
        let after = self.transaction.files.read_pair().map_err(failure)?;
        if after != self.before {
            return Err(failure(
                "project build.omg or omega.lock changed during inspection; rerun the command",
            ));
        }
        Ok(self.outcome)
    }
}

fn select_targets(
    mut requested: Vec<TargetProfile>,
    accepted: Option<&PackageLock>,
) -> Result<Vec<TargetProfile>, PackageInspectionError> {
    if requested.is_empty() {
        return match accepted {
            Some(lock) => Ok(lock
                .targets()
                .iter()
                .map(PackageLockTarget::target)
                .collect()),
            None => match TargetProfile::host_if_supported() {
                Some(host) => Ok(vec![host]),
                None => Err(failure(
                    "no inspection target was requested and this host has no catalogued \
                     Omega deployment profile; name an exact target with --target",
                )),
            },
        };
    }
    if requested.len() > 1 {
        let mut unsorted = false;
        for pair in requested.windows(2) {
            match pair[0].identity().as_str().cmp(pair[1].identity().as_str()) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    return Err(failure("duplicate inspection target"));
                }
                std::cmp::Ordering::Greater => {
                    unsorted = true;
                    break;
                }
            }
        }
        if unsorted {
            requested.sort_unstable_by_key(|target| target.identity().as_str());
            if requested.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(failure("duplicate inspection target"));
            }
        }
    }
    for target in &requested {
        if accepted.is_some_and(|lock| lock.target(*target).is_none()) {
            return Err(failure(format!(
                "omega.lock has no accepted target {}; use omega packages update --target {} for fresh review; no selector was refreshed",
                target.target_name(),
                target.target_name()
            )));
        }
    }
    Ok(requested)
}
