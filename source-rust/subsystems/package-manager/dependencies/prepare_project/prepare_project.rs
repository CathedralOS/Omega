// We prepare one local `build.omg` project for package-aware compilation. The
// source closure is shared across requested product targets: an accepted
// lock's target sections pin the same immutable source subject, and an
// unlocked graph resolves the same way for any product target. Only the
// accepted policy section that arms each target's restricted-request
// checkpoint stays per-target.
//
// Beginning preparation recovers pending file transactions and validates
// accepted target policy and compiler identity before opening source storage.
// A deleted `build.omg` during a pending transaction is a recovery conflict,
// not permission to bypass package preparation as standalone. A single-target
// request refuses immediately when its accepted section is missing or
// unreadable; multi-target requests retain the error on that target's row so
// sibling targets can still compile. Completing source resolution re-reads
// `build.omg` and `omega.lock` to reject concurrent edits and routes the entry
// through invocation-owned source inputs. When a lock is present,
// `source_acquisitions` holds every Build activation and dependency request to
// the lock's exact sources so an edited or switched Build never runs effects
// ahead of a stale-lock refusal.

// Scope boundary: beginning preparation never parses `Build` declarations,
// invokes a compiler, or grants restricted execution. It only establishes
// transaction custody, per-target policy rows, and lazy source storage.

// Unit tests for lifecycle, transaction exclusion, import-scoped capture, and
// lock recovery gating live in `tests.rs`.

use crate::lock::{PackageLock, PackageLockRecoveryLimits, PackageLockTarget};
use crate::lockfile::publication::{
    PackageFileTransaction, PackagePublicationError, PackagePublicationLimits, ProjectFiles,
};
use crate::resolution::graph::{
    CanonicalRootSourceRequest, GitDependencyPins, GitResolutionOptions, PackageRootSourceRequest,
    ResolvedPackageSourceClosure,
};
use crate::resolution::source::{AcquiredBuildSource, BuildSourceAcquisitions};
use build_consent::source_acquisition::PrimaryGitChoices;
use build_consent::source_acquisition::git::resolution::GitExactRevisionAcquisition;
use build_consent::source_acquisition::{
    ExternalSourceContext, LocalSourceLimits, SourceResolveError, SourceResolver,
};
use package_compilation::PackageCompilationInputError;
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use target::TargetProfile;

#[cfg(test)]
mod tests;

pub const LOCAL_PROJECT_CONTEXT: &[u8] = b"omega-local-project-v1";

pub struct PreparedLocalProject {
    accepted: Option<PackageLock>,
    entry_path: PathBuf, // Entry path inside the resolved snapshot root, not the live checkout.
    source_closure: Arc<ResolvedPackageSourceClosure>,
    targets: Vec<PreparedProjectTarget>, // Non-empty; per-target policy errors stay on their row for multi-target runs.
}

pub(crate) struct LazyProjectStorage {
    canonical_root: PathBuf, // Excluded from controlled Git roots when `SourceResolver` initializes lazily.
    cell: std::sync::OnceLock<Result<SourceResolver, SourceResolveError>>,
}

impl LazyProjectStorage {
    pub(crate) fn lazy(canonical_root: PathBuf) -> Self {
        Self {
            canonical_root,
            cell: std::sync::OnceLock::new(),
        }
    }

    pub(crate) fn ready(storage: SourceResolver) -> Self {
        let cell = std::sync::OnceLock::new();
        let _ = cell.set(Ok(storage));
        Self {
            canonical_root: PathBuf::new(),
            cell,
        }
    }

    pub(crate) fn get(&self) -> Result<&SourceResolver, String> {
        self.cell
            .get_or_init(|| local_project_storage(&self.canonical_root))
            .as_ref()
            .map_err(|error| format!("cannot open private source resolver storage: {error}"))
    }
}

pub struct LocalProjectPreparation {
    transaction: Option<(PackageFileTransaction, ProjectFiles)>, // Held open until `complete` to detect concurrent edits.
    accepted: Option<PackageLock>,
    targets: Vec<PreparedProjectTarget>, // Non-empty; single-target errors already returned in `begin_*`.
    canonical_root: PathBuf,
    entry_relative: PathBuf, // Relative to `canonical_root`.
    storage: LazyProjectStorage,
    offline: bool,
}

pub(super) struct PreparedProjectTarget {
    pub(super) profile: TargetProfile,
    pub(super) accepted: Result<(), PrepareLocalProjectError>,
}

fn require_section(
    lock: &PackageLock,
    profile: TargetProfile,
) -> Result<&PackageLockTarget, String> {
    lock.target(profile).ok_or_else(|| {
        format!(
            "no accepted section for exact target {}",
            profile.target_name()
        )
    })
}

impl PreparedLocalProject {
    pub fn entry_path(&self) -> &Path {
        &self.entry_path
    }

    pub fn root_package(&self) -> semantic_vocabulary::PackageKeyIdentity {
        self.source_closure.graph().root().identity()
    }

    /// After Build, verification can also consult sections for unrequested bound entries.
    pub(crate) fn policy_targets(&self) -> impl Iterator<Item = TargetProfile> + '_ {
        let reviewed = self.accepted.iter().flat_map(|lock| lock.targets());
        self.targets.iter().map(|row| row.profile).chain(
            reviewed
                .map(PackageLockTarget::target)
                .filter(|target| !self.targets.iter().any(|row| row.profile == *target)),
        )
    }

    /// Validate the reviewed section against this invocation's source closure and compiler.
    pub fn accepted_deployment(
        &self,
        profile: TargetProfile,
    ) -> Result<Option<AcceptedDeployment<'_>>, String> {
        if !self.targets.iter().any(|row| row.profile == profile) {
            return Err(format!(
                "project was not prepared for {}",
                profile.target_name()
            ));
        }
        self.deployment_validator()(profile)
    }

    /// All accepted sections in one post-Build target loop share a fresh compiler
    /// identity. Unlocked and missing sections need no library capture.
    pub(crate) fn deployment_validator<'project>(
        &'project self,
    ) -> impl FnMut(TargetProfile) -> Result<Option<AcceptedDeployment<'project>>, String> {
        let mut compiler = None;
        move |profile| {
            let requested = self.targets.iter().find(|row| row.profile == profile);
            if let Some(row) = requested {
                row.accepted.as_ref().map_err(ToString::to_string)?;
            }
            let Some(lock) = &self.accepted else {
                return Ok(None);
            };
            let section = require_section(lock, profile)?;
            super::accepted_compilation_identity::require_current_acceptance(
                &self.source_closure.for_exact_target(profile),
                section,
                compiler
                    .get_or_insert_with(super::compiler_input_identity)
                    .clone()?,
            )?;
            Ok(Some(AcceptedDeployment {
                root: self.root_package(),
                section,
            }))
        }
    }
}

#[derive(Clone, Copy)]
pub struct AcceptedDeployment<'section> {
    root: semantic_vocabulary::PackageKeyIdentity,
    section: &'section PackageLockTarget,
}

impl AcceptedDeployment<'_> {
    pub fn root_permissions(
        self,
    ) -> Result<review_evidence::permission_acceptance::TerminalPermissionAcceptance, String> {
        let context = crate::lockfile::PackageCheckedContext::new(
            crate::declarations::dependencies::DependencyPurpose::Product,
            self.section.target(),
            self.section.execution_profile(),
        );
        self.section
            .occurrences()
            .iter()
            .find(|row| row.acceptance().package() == self.root && row.context() == context)
            .map(|row| row.acceptance().terminal_permissions())
            .ok_or_else(|| {
                "locked target has no accepted root Product occurrence; run omega packages update"
                    .to_owned()
            })
    }

    pub fn bind_compilation_inputs(
        self,
        inputs: package_compilation::PackageCompilationInputs,
        target: TargetProfile,
        build_host: TargetProfile,
    ) -> Result<package_compilation::PackageCompilationInputs, String> {
        let context = crate::lockfile::PackageCheckedContext::new(
            inputs.compilation_purpose(),
            target,
            Some(build_host),
        );
        let row = self.section.occurrences().iter().find(|row| {
            row.acceptance().package() == inputs.root() && row.context() == context
        }).map(|row| row.compilation()).ok_or_else(|| {
            format!("locked {} section has no accepted compilation for the requested package, purpose, target and Build host", self.section.target().target_name())
        })?;
        inputs
            .with_accepted_semantic_bindings(row.semantic_bindings().to_vec())
            .map_err(|errors| {
                format!("cannot admit the locked occurrence's semantic bindings: {errors:?}")
            })
    }
}

#[derive(Debug)]
pub enum PrepareLocalProjectError {
    Acquisition(crate::resolution::source::BuildSourceAcquisitionError),
    SourceJoin(String),
    NestedBuildActivationRequired {
        package: crate::declarations::PackageKey,
    },
    EntryOutsideProject {
        entry: PathBuf,
        project_root: PathBuf,
    },
    Storage(SourceResolveError),
    MissingRootCustody,
    CompilerInputs(Vec<PackageCompilationInputError>),
    Publication(PackagePublicationError),
    Locked(String),
}

impl fmt::Display for PrepareLocalProjectError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Acquisition(error) => error.fmt(formatter),
            Self::SourceJoin(reason) => write!(
                formatter,
                "cannot complete project source preparation: {reason}"
            ),
            Self::NestedBuildActivationRequired { package } => write!(
                formatter,
                "package `{}` requires nested build activation; this direct compiler route does not execute dependency builds (use ordinary --check or compilation)",
                package.name().as_str()
            ),
            Self::Locked(detail) => write!(
                formatter,
                "cannot prepare accepted omega.lock: {detail}; run omega packages update for fresh review (restore a compatible lock or explicitly remove an unsupported lock first); no selector was refreshed"
            ),
            Self::Publication(error) => error.fmt(formatter),
            Self::EntryOutsideProject {
                entry,
                project_root,
            } => write!(
                formatter,
                "entry source {} is outside its selected project root {}",
                entry.display(),
                project_root.display(),
            ),
            Self::Storage(error) => {
                write!(
                    formatter,
                    "cannot open private source resolver storage: {error}"
                )
            }
            Self::MissingRootCustody => {
                formatter.write_str("resolved package closure lost its root source custody")
            }
            Self::CompilerInputs(errors) => {
                write!(
                    formatter,
                    "cannot construct compiler package graph: {errors:?}"
                )
            }
        }
    }
}

impl std::error::Error for PrepareLocalProjectError {}

pub fn begin_local_project_preparation(
    entry_path: &Path,
    targets: &[TargetProfile],
    offline: bool,
) -> Result<LocalProjectPreparation, PrepareLocalProjectError> {
    begin_local_project_preparation_inner(
        entry_path,
        targets,
        offline,
        None::<fn(&Path) -> Result<SourceResolver, SourceResolveError>>,
    )
}

fn local_project_storage(root: &Path) -> Result<SourceResolver, SourceResolveError> {
    SourceResolver::for_current_user(PrimaryGitChoices {
        excluded_controlled_roots: std::slice::from_ref(&root.to_path_buf()),
        ..PrimaryGitChoices::default()
    })
}

#[cfg(test)]
fn begin_local_project_preparation_in_storage(
    entry_path: &Path,
    targets: &[TargetProfile],
    offline: bool,
    open_storage: impl FnOnce(&Path) -> Result<SourceResolver, SourceResolveError>,
) -> Result<LocalProjectPreparation, PrepareLocalProjectError> {
    begin_local_project_preparation_inner(entry_path, targets, offline, Some(open_storage))
}

fn begin_local_project_preparation_inner(
    entry_path: &Path,
    targets: &[TargetProfile],
    offline: bool,
    open_storage: Option<impl FnOnce(&Path) -> Result<SourceResolver, SourceResolveError>>,
) -> Result<LocalProjectPreparation, PrepareLocalProjectError> {
    if targets.is_empty() {
        return Err(PrepareLocalProjectError::Locked(
            "local project preparation needs at least one requested target".to_owned(),
        ));
    }
    let project_root = entry_path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let mut transaction =
        PackageFileTransaction::open_if_present(&project_root, PackagePublicationLimits::default())
            .map_err(PrepareLocalProjectError::Publication)?;
    if transaction.is_none() {
        match std::fs::symlink_metadata(project_root.join("omega.lock")) {
            Ok(_) => {
                transaction = Some(
                    PackageFileTransaction::open(
                        &project_root,
                        PackagePublicationLimits::default(),
                    )
                    .map_err(PrepareLocalProjectError::Publication)?,
                );
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(PrepareLocalProjectError::Locked(error.to_string())),
        }
    }
    let transaction = transaction
        .map(|mut guard| {
            guard.recover()?;
            let baseline = guard.read_files()?;
            Ok((guard, baseline))
        })
        .transpose()
        .map_err(PrepareLocalProjectError::Publication)?;
    let accepted = transaction
        .as_ref()
        .and_then(|(_, files)| files.lock.as_deref())
        .map(|bytes| {
            let text = std::str::from_utf8(bytes)
                .map_err(|error| PrepareLocalProjectError::Locked(error.to_string()))?;
            PackageLock::recover_text(text, PackageLockRecoveryLimits::default())
                .map_err(|error| PrepareLocalProjectError::Locked(error.to_string()))
        })
        .transpose()?;
    let compiler = accepted
        .as_ref()
        .map(|_| super::compiler_input_identity())
        .transpose()
        .map_err(PrepareLocalProjectError::Locked)?;
    let prepared_targets = targets
        .iter()
        .map(|profile| {
            let section = match accepted.as_ref() {
                Some(lock) => require_section(lock, *profile)
                    .and_then(|section| {
                        super::accepted_compilation_identity::require_current_compiler(
                            section,
                            compiler.expect("a recovered lock has a compiler identity"),
                        )
                    })
                    .map_err(PrepareLocalProjectError::Locked),
                None => Ok(()),
            };
            PreparedProjectTarget {
                profile: *profile,
                accepted: section,
            }
        })
        .collect::<Vec<_>>();
    let mut prepared_targets = prepared_targets;
    if let [single] = prepared_targets.as_mut_slice()
        && single.accepted.is_err()
    {
        return Err(std::mem::replace(&mut single.accepted, Ok(())).unwrap_err());
    }
    let entry_relative = if entry_path.is_relative() && project_root == Path::new(".") {
        entry_path.to_path_buf()
    } else {
        entry_path
            .strip_prefix(&project_root)
            .map(Path::to_path_buf)
            .map_err(|_| PrepareLocalProjectError::EntryOutsideProject {
                entry: entry_path.to_path_buf(),
                project_root: project_root.clone(),
            })?
    };
    let canonical_project_root =
        match build_consent::source_acquisition::capture::canonicalize_in_workspace(&project_root)
            .map_err(PrepareLocalProjectError::Storage)?
        {
            Some(path) => path,
            None => project_root.canonicalize().map_err(|error| {
                PrepareLocalProjectError::Storage(SourceResolveError::Io {
                    path: project_root.clone(),
                    message: error.to_string(),
                })
            })?,
        };
    let storage = match open_storage {
        Some(open) => LazyProjectStorage::ready(
            open(&canonical_project_root).map_err(PrepareLocalProjectError::Storage)?,
        ),
        None => LazyProjectStorage::lazy(canonical_project_root.clone()),
    };
    Ok(LocalProjectPreparation {
        transaction,
        accepted,
        targets: prepared_targets,
        canonical_root: canonical_project_root,
        entry_relative,
        storage,
        offline,
    })
}

impl LocalProjectPreparation {
    /// An explicitly staged entry takes its complete authority from the invocation.
    pub(crate) fn for_staged_entry(
        entry: &Path,
        profiles: &[TargetProfile],
        offline: bool,
    ) -> Result<Self, PrepareLocalProjectError> {
        let root = entry
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let canonical_root =
            match build_consent::source_acquisition::capture::canonicalize_in_workspace(root)
                .map_err(PrepareLocalProjectError::Storage)?
            {
                Some(path) => path,
                None => root.canonicalize().map_err(|error| {
                    PrepareLocalProjectError::Storage(SourceResolveError::Io {
                        path: root.to_owned(),
                        message: error.to_string(),
                    })
                })?,
            };
        let name =
            entry
                .file_name()
                .ok_or_else(|| PrepareLocalProjectError::EntryOutsideProject {
                    entry: entry.to_owned(),
                    project_root: canonical_root.clone(),
                })?;
        Self::unlocked(canonical_root, PathBuf::from(name), profiles, offline)
    }

    /// Each workspace member starts as its own subject with the source issued by the catalog.
    /// A version 4 lock accepts a single package. Member-local locks cannot authorize a sibling.
    pub(crate) fn for_unlocked_member(
        source: &AcquiredBuildSource,
        profiles: &[TargetProfile],
        offline: bool,
    ) -> Result<Self, PrepareLocalProjectError> {
        let canonical_root = source.source_capture().canonical_live_root().to_path_buf();
        Self::unlocked(
            canonical_root,
            PathBuf::from("build.omg"),
            profiles,
            offline,
        )
    }

    fn unlocked(
        canonical_root: PathBuf,
        entry_relative: PathBuf,
        profiles: &[TargetProfile],
        offline: bool,
    ) -> Result<Self, PrepareLocalProjectError> {
        if profiles.is_empty() {
            return Err(PrepareLocalProjectError::Locked(
                "local project preparation needs at least one requested target".into(),
            ));
        }
        let storage = LazyProjectStorage::lazy(canonical_root.clone());
        Ok(Self {
            transaction: None,
            accepted: None,
            targets: profiles
                .iter()
                .map(|&profile| PreparedProjectTarget {
                    profile,
                    accepted: Ok(()),
                })
                .collect(),
            canonical_root,
            entry_relative,
            storage,
            offline,
        })
    }

    fn require_current_files(&self) -> Result<(), PrepareLocalProjectError> {
        if let Some((transaction, baseline)) = &self.transaction {
            let current = transaction
                .read_files()
                .map_err(PrepareLocalProjectError::Publication)?;
            if current.build != baseline.build {
                return Err(PrepareLocalProjectError::Publication(
                    PackagePublicationError::ConcurrentEdit { file: "build.omg" },
                ));
            }
            if current.lock != baseline.lock {
                return Err(PrepareLocalProjectError::Publication(
                    PackagePublicationError::ConcurrentEdit { file: "omega.lock" },
                ));
            }
        }
        Ok(())
    }

    /// A batch with no admissible deployment must report its individual errors before running Build.
    pub fn requested_target_errors(
        &self,
    ) -> impl Iterator<Item = (TargetProfile, &PrepareLocalProjectError)> {
        self.targets.iter().filter_map(|row| {
            row.accepted
                .as_ref()
                .err()
                .map(|error| (row.profile, error))
        })
    }

    pub fn require_unlocked_anonymous(&self) -> Result<(), PrepareLocalProjectError> {
        if self.accepted.is_some() {
            return Err(PrepareLocalProjectError::Locked(
                "the accepted package lock requires its named root Build declaration".into(),
            ));
        }
        self.require_current_files()
    }

    pub(crate) fn has_accepted_lock(&self) -> bool {
        self.accepted.is_some()
    }

    pub fn entry_path(&self) -> PathBuf {
        self.canonical_root.join(&self.entry_relative)
    }

    pub fn acquire_root(&self) -> Result<AcquiredBuildSource, PrepareLocalProjectError> {
        let request =
            discover_local_source_request(&self.canonical_root, &self.entry_relative, None);
        self.acquire_selected_root(&request)
    }

    pub fn acquire_selected_root(
        &self,
        selected: &build_consent::source_acquisition::SourceCaptureRequest,
    ) -> Result<AcquiredBuildSource, PrepareLocalProjectError> {
        let acquired = AcquiredBuildSource::capture_selected_local(
            &self.canonical_root,
            LocalSourceLimits::default(),
            ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
            selected,
        )
        .map_err(PrepareLocalProjectError::Acquisition)?;
        acquired
            .require_compilation_source(&self.entry_relative)
            .map_err(PrepareLocalProjectError::Acquisition)?;
        Ok(acquired)
    }

    pub fn source_acquisitions(
        &self,
    ) -> Result<BuildSourceAcquisitions<'_>, PrepareLocalProjectError> {
        let source = self
            .accepted
            .as_ref()
            .and_then(|lock| lock.targets().first())
            .map(|target| target.source());
        if let Some(source) = source {
            let matches_root = matches!(source.root().request(), CanonicalRootSourceRequest::ExternalLocal { requested_root, source_context }
                if requested_root == self.canonical_root.as_os_str().as_encoded_bytes()
                    && source_context == &ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT));
            if !matches_root {
                return Err(PrepareLocalProjectError::Locked(
                    "accepted Git pins belong to another root request".into(),
                ));
            }
        }
        if self.targets.iter().all(|target| target.accepted.is_err()) {
            return Err(PrepareLocalProjectError::Locked(
                "no requested deployment has current accepted policy".into(),
            ));
        }
        let acquisition = if self.offline {
            GitExactRevisionAcquisition::Offline
        } else {
            GitExactRevisionAcquisition::AllowFetch
        };
        let pins = source
            .map(|source| GitDependencyPins::new(source, &[], acquisition))
            .transpose()
            .map_err(|error| PrepareLocalProjectError::Locked(error.to_string()))?;
        let mut acquisitions =
            crate::resolution::source::BuildSourceAcquisitions::with_lazy_storage(
                &self.storage,
                GitResolutionOptions {
                    pins,
                    offline: self.offline,
                },
                PackageRootSourceRequest::ExternalLocal {
                    requested_root: self.canonical_root.clone(),
                    source_context: ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
                },
            );
        if let (Some(lock), Some(source)) = (&self.accepted, source) {
            acquisitions.require_locked_activations(source);
            acquisitions.root_policies = self
                .targets
                .iter()
                .filter(|row| row.accepted.is_ok())
                .map(|row| require_section(lock, row.profile))
                .collect::<Result<_, _>>()
                .map_err(PrepareLocalProjectError::Locked)?;
        }
        Ok(acquisitions)
    }

    pub fn complete_source_resolution(
        self,
        resolved: crate::resolution::source::ResolvedBuildSources,
    ) -> Result<PreparedLocalProject, PrepareLocalProjectError> {
        self.complete(resolved.closure)
    }

    fn complete(
        self,
        closure: impl Into<Arc<ResolvedPackageSourceClosure>>,
    ) -> Result<PreparedLocalProject, PrepareLocalProjectError> {
        let closure = closure.into();
        let expected = PackageRootSourceRequest::ExternalLocal {
            requested_root: self.canonical_root.clone(),
            source_context: ExternalSourceContext::derive(LOCAL_PROJECT_CONTEXT),
        };
        if closure.source_requests().root().request() != &expected {
            return Err(PrepareLocalProjectError::SourceJoin(
                "resolved graph belongs to another project acquisition".into(),
            ));
        }
        self.require_current_files()?;
        let source_root = closure
            .source_root(closure.graph().root())
            .ok_or(PrepareLocalProjectError::MissingRootCustody)?;
        let prepared_entry = source_root.join(self.entry_relative);
        Ok(PreparedLocalProject {
            entry_path: prepared_entry,
            source_closure: closure,
            targets: self.targets,
            accepted: self.accepted,
        })
    }
}

pub(crate) fn discover_package_command_source_request(
    project_root: &Path,
    entry_relative: &Path,
    entry_override: Option<&str>,
) -> build_consent::source_acquisition::SourceCaptureRequest {
    let owned_text;
    let entry_text: Option<&str> = match entry_override {
        Some(text) => Some(text),
        None => match build_consent::source_acquisition::capture::reads::discovery_text(
            &project_root.join(entry_relative),
        ) {
            Ok(content) => {
                owned_text = content;
                Some(&owned_text)
            }
            Err(_) => None,
        },
    };
    if entry_text.is_some_and(|text| {
        text.contains("BuildProduct::Package") || text.contains("BuildProduct::Workspace")
    }) {
        return build_consent::source_acquisition::SourceCaptureRequest::entire_tree();
    }
    discover_local_source_request(project_root, entry_relative, entry_text)
}

fn discover_local_source_request(
    project_root: &Path,
    entry_relative: &Path,
    entry_override: Option<&str>,
) -> build_consent::source_acquisition::SourceCaptureRequest {
    use build_consent::source_acquisition::selection::source_snapshot_path_is_canonical;
    use build_consent::source_acquisition::{SourceCaptureObligation, SourceCaptureRequest};
    use std::collections::VecDeque;

    let entry_relative_text = entry_relative.to_string_lossy().replace('\\', "/");
    if !source_snapshot_path_is_canonical(entry_relative_text.as_bytes(), false) {
        return SourceCaptureRequest::entire_tree();
    }

    let mut selected: Vec<(Vec<u8>, SourceCaptureObligation)> = Vec::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let lookup_selected = |entries: &[(Vec<u8>, SourceCaptureObligation)],
                           path: &[u8]|
     -> Result<usize, usize> {
        let Some((last, _)) = entries.last() else {
            return Err(0);
        };
        let last_index = entries.len() - 1;
        match last.as_slice().cmp(path) {
            std::cmp::Ordering::Less => return Err(entries.len()),
            std::cmp::Ordering::Equal => return Ok(last_index),
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 0 {
            return Err(0);
        }
        match entries[0].0.as_slice().cmp(path) {
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Less => {}
        }
        if last_index == 1 {
            return Err(1);
        }
        match entries[1..last_index].binary_search_by(|(existing, _)| existing.as_slice().cmp(path))
        {
            Ok(offset) => Ok(offset + 1),
            Err(offset) => Err(offset + 1),
        }
    };
    let insert_selected = |entries: &mut Vec<(Vec<u8>, SourceCaptureObligation)>,
                           path: &[u8],
                           obligation: SourceCaptureObligation|
     -> bool {
        match lookup_selected(entries, path) {
            Ok(_) => false,
            Err(insert_position) => {
                if insert_position == entries.len() {
                    entries.push((path.to_vec(), obligation));
                } else {
                    entries.insert(insert_position, (path.to_vec(), obligation));
                }
                true
            }
        }
    };

    insert_selected(
        &mut selected,
        entry_relative_text.as_bytes(),
        SourceCaptureObligation::Required,
    );
    queue.push_back(entry_relative_text.clone());

    let mut reader =
        build_consent::source_acquisition::capture::reads::LocalDiscoveryReader::new(project_root);

    if entry_relative_text != "build.omg" && reader.is_regular_file("build.omg") {
        insert_selected(
            &mut selected,
            b"build.omg",
            SourceCaptureObligation::Optional,
        );
        queue.push_back("build.omg".to_owned());
    }

    if entry_relative_text != "main.omg" && reader.is_regular_file("main.omg") {
        insert_selected(
            &mut selected,
            b"main.omg",
            SourceCaptureObligation::Optional,
        );
        queue.push_back("main.omg".to_owned());
    }

    let mut is_workspace = false;
    let mut token_scratch = source_syntax::tokens::TokenScratch::default();
    let mut local_imports = Vec::new();
    while !queue.is_empty() {
        let wave: Vec<String> = queue.drain(..).collect();
        let mut to_read_positions: Vec<usize> = Vec::new();
        let mut to_read_paths: Vec<String> = Vec::new();
        for (index, relative_path) in wave.iter().enumerate() {
            if *relative_path == entry_relative_text && entry_override.is_some() {
                continue;
            }
            to_read_positions.push(index);
            to_read_paths.push(relative_path.clone());
        }
        let mut wave_contents: Vec<Option<build_consent::source_acquisition::capture::SlabStr>> =
            vec![None; wave.len()];
        if !to_read_paths.is_empty() {
            let read_results = reader.read_wave(&to_read_paths);
            for (position, content) in to_read_positions.into_iter().zip(read_results) {
                wave_contents[position] = content;
            }
        }
        for (relative_path, content) in wave.into_iter().zip(wave_contents) {
            let text: &str = if relative_path == entry_relative_text
                && let Some(override_text) = entry_override
            {
                override_text
            } else {
                let Some(ref owned) = content else {
                    continue;
                };
                owned.as_ref()
            };
            if relative_path == entry_relative_text && text.contains("BuildProduct::Workspace") {
                is_workspace = true;
                break;
            }
            if source_syntax::scan_local_use_imports_reusing(
                text,
                &mut token_scratch,
                &mut local_imports,
            ) {
                for import_path in local_imports.drain(..) {
                    if source_snapshot_path_is_canonical(import_path.as_bytes(), false)
                        && insert_selected(
                            &mut selected,
                            import_path.as_bytes(),
                            SourceCaptureObligation::Optional,
                        )
                    {
                        queue.push_back(import_path);
                    }
                }
            }
            // Also pick up quoted relative `.omg` paths referenced in build entries
            // (e.g. `BuildProduct::InterpretedBuild { entry: "configure.omg" }`).
            for segment in text.split('"').skip(1).step_by(2) {
                if segment.ends_with(".omg")
                    && source_snapshot_path_is_canonical(segment.as_bytes(), false)
                    && let Err(insert_position) = lookup_selected(&selected, segment.as_bytes())
                    && reader.is_regular_file(segment)
                {
                    let entry = (
                        segment.as_bytes().to_vec(),
                        SourceCaptureObligation::Optional,
                    );
                    if insert_position == selected.len() {
                        selected.push(entry);
                    } else {
                        selected.insert(insert_position, entry);
                    }
                    queue.push_back(segment.to_owned());
                }
            }
        }
        if is_workspace {
            break;
        }
    }

    if is_workspace {
        return SourceCaptureRequest::entire_tree();
    }

    SourceCaptureRequest::new(selected).unwrap_or_else(|_| SourceCaptureRequest::entire_tree())
}
