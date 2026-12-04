/*
We establish package-source identity and acquire hostile local and Git sources
into immutable, capability-custodied snapshots.

`identity` names immutable package sources (`SourceLineage`,
`ImmutableSourceResolution`, and canonical digests), `tree` owns source-neutral
capability-relative traversal and content hashing, and `local` and `git` acquire
hostile source trees under shared `snapshot` and `custody` machinery. We stop at
immutable source custody; package declarations, dependency graph construction,
review, and admission belong to `package-manager`.
*/

/*
Hostile source trees on a developer machine or remote Git transport can mutate
mid-read, traverse symlinks outside the package root, or tamper with shared cache
directories. By routing every acquisition through capability-rooted directory
handles, bounded process execution, and read-only published snapshots verified
against domain-separated digests, we ensure downstream compilation and review
consume a fixed byte-for-byte source tree.
*/

/*
- Capability-rooted directory custody: `custody`, `storage`, `SourceResolver`
- Source lineage and object digests: `identity`
- Bounded tree capture and hashing: `tree`, `snapshot`
- Local and Git acquisition pipelines: `local`, `git`, `observations`
*/

#![forbid(unsafe_code)]
#![cfg_attr(windows, feature(windows_by_handle))]

pub mod capture;
mod custody;
pub(crate) use ::wire::digest_encoder;
mod error;
pub mod git;
pub(crate) mod identity;
mod limits;
#[path = "local/local.rs"]
pub mod local;
mod observations;
pub mod selection;
mod snapshot;
pub mod storage;
pub mod tree;

pub use error::SourceResolveError;
pub use git::request::{GitSourceRequest, GitSourceRequestError, GitTransportProfile};
pub use git::workspace::{GitWorkspaceDeclaration, GitWorkspaceDeclarationLimits};
pub use identity::{
    ExternalLocalLineage, ExternalSourceContext, GitCommitId, GitObjectIdAlgorithm, GitTransport,
    GitTreeId, IdentityError, ImmutableSourceResolution, SourceContentDigest, SourceLineage,
    SourceRelativePath, WorkspaceLineageIdentity, WorkspaceMemberLineage,
};
pub use limits::LocalSourceLimits;
pub use local::resolution_observations::{ResolvedLocalSnapshot, ResolvedLocalSource};
pub use local::resolve_local_source;
pub use observations::resolved::{GitAcquisitionPin, ResolvedGitSource};
pub use selection::{SourceCaptureObligation, SourceCaptureRequest};

#[cfg(test)]
mod test_support;

/*
Source-resolution session retaining private storage custody and selecting the
host Git executable once.

Git quarantine, local snapshots, publication stages, and locks remain
descendants of the retained root (`git-sources`, `workspace-members`, and
`external-local-sources`). Git selection belongs to the session rather than its
directories so local-only resolution remains available when no host Git
executable is present. `for_current_user` fails closed without a temporary
directory fallback; `for_hardened_base` exists only for tests to place an
isolated custody boundary. On Windows, `verify_path_identity` reconciles the
parent root before and after verifying direct child lane identities.
*/

use crate::custody::tree::CacheCustodyKind;
use crate::git::executable::selection::{PrimaryGitSelection, resolver_package_controlled_roots};
use crate::storage::{RetainedStorageLane, RetainedStorageRoot, current_user_cache_base};
use std::path::{Path, PathBuf};

const GIT_SOURCES: &str = "git-sources";
const WORKSPACE_MEMBERS: &str = "workspace-members";
const EXTERNAL_LOCAL_SOURCES: &str = "external-local-sources";

#[derive(Debug)]
pub struct SourceResolver {
    root: RetainedStorageRoot,
    git_sources: RetainedStorageLane,
    workspace_members: RetainedStorageLane,
    external_local_sources: RetainedStorageLane,
    primary_git: Option<PrimaryGitSelection>,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct PrimaryGitChoices<'a> {
    pub explicit_git: Option<&'a Path>, // Explicit operator-selected Git executable.
    pub excluded_controlled_roots: &'a [PathBuf], // Operator-known controlled roots excluded from auto-selection.
}

impl SourceResolver {
    pub fn for_current_user(choices: PrimaryGitChoices<'_>) -> Result<Self, SourceResolveError> {
        let base = current_user_cache_base()?;
        Self::create_beneath(&base, choices)
    }

    #[cfg(test)]
    pub(crate) fn for_hardened_base(
        base: impl AsRef<Path>,
        choices: PrimaryGitChoices<'_>,
    ) -> Result<Self, SourceResolveError> {
        Self::create_beneath(base.as_ref(), choices)
    }

    #[cfg(test)]
    pub(crate) fn root(&self) -> &Path {
        self.root.path()
    }

    pub fn git_sources(&self) -> &RetainedStorageLane {
        &self.git_sources
    }

    pub fn workspace_members(&self) -> &RetainedStorageLane {
        &self.workspace_members
    }

    pub fn external_local_sources(&self) -> &RetainedStorageLane {
        &self.external_local_sources
    }

    pub fn primary_git(&self) -> Result<&PrimaryGitSelection, SourceResolveError> {
        self.primary_git
            .as_ref()
            .ok_or(SourceResolveError::GitExecutableUnavailable)
    }

    pub fn verify_path_identity(&self) -> Result<(), SourceResolveError> {
        self.root.verify_path_identity()?;
        for lane in [
            &self.git_sources,
            &self.workspace_members,
            &self.external_local_sources,
        ] {
            #[cfg(windows)]
            lane.verify_direct_child_identity(&self.root)?;
            #[cfg(not(windows))]
            lane.verify_path_identity()?;
        }
        #[cfg(windows)]
        self.root.verify_path_identity()?;
        Ok(())
    }

    fn create_beneath(
        base: &Path,
        choices: PrimaryGitChoices<'_>,
    ) -> Result<Self, SourceResolveError> {
        let PrimaryGitChoices {
            explicit_git: explicit_primary_git,
            excluded_controlled_roots: excluded_primary_git_roots,
        } = choices;
        let root = RetainedStorageRoot::create_beneath(base)?;
        let mut excluded_roots = resolver_package_controlled_roots(&[root.path()])?;
        excluded_roots
            .try_reserve_exact(excluded_primary_git_roots.len())
            .map_err(|_| SourceResolveError::PrivateStorageUnavailable {
                message: "primary Git exclusion set exceeds host capacity".to_owned(),
            })?;
        for excluded in excluded_primary_git_roots {
            if !excluded.is_absolute() {
                return Err(SourceResolveError::PrivateStorageUnavailable {
                    message: format!(
                        "primary Git exclusion root `{}` is not absolute",
                        excluded.display()
                    ),
                });
            }
            excluded_roots.push(excluded.clone());
        }
        let primary_git =
            PrimaryGitSelection::capture_optional(explicit_primary_git, &excluded_roots)?;

        let git_sources = root.create_lane(GIT_SOURCES, CacheCustodyKind::Git)?;
        let workspace_members =
            root.create_lane(WORKSPACE_MEMBERS, CacheCustodyKind::LocalSnapshot)?;
        let external_local_sources =
            root.create_lane(EXTERNAL_LOCAL_SOURCES, CacheCustodyKind::LocalSnapshot)?;
        root.verify_path_identity()?;
        Ok(Self {
            root,
            git_sources,
            workspace_members,
            external_local_sources,
            primary_git,
        })
    }
}

fn take_u64(bytes: &mut &[u8]) -> Option<u64> {
    let value = u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?);
    *bytes = &bytes[8..];
    Some(value)
}

fn take_framed_bytes<'a>(bytes: &mut &'a [u8]) -> Option<&'a [u8]> {
    let length = usize::try_from(take_u64(bytes)?).ok()?;
    let value = bytes.get(..length)?;
    *bytes = &bytes[length..];
    Some(value)
}

#[cfg(test)]
mod tests {
    use super::PrimaryGitChoices;
    use super::{PathBuf, SourceResolver};
    use std::time::{SystemTime, UNIX_EPOCH};

    fn isolated_base(name: &str) -> PathBuf {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        std::env::temp_dir().join(format!(
            "omega-private-resolver-{name}-{}-{stamp}",
            std::process::id()
        ))
    }

    #[test]
    #[cfg(windows)]
    fn sibling_walk_accepts_deep_retained_roots_on_each_fresh_operation() {
        let base = isolated_base("sibling-deep");
        let nested = base.join("one/two/three/four/five");
        std::fs::create_dir_all(&nested).unwrap();
        let storage =
            SourceResolver::for_hardened_base(&nested, PrimaryGitChoices::default()).unwrap();
        storage.verify_path_identity().unwrap();
        storage.verify_path_identity().unwrap();
        drop(storage);
        assert!(base.starts_with(std::env::temp_dir()));
        std::fs::remove_dir_all(base).unwrap();
    }

    #[test]
    #[cfg(windows)]
    fn sibling_walk_checks_all_three_lane_roots() {
        for lane_index in 0..3 {
            let base = isolated_base("sibling-foreign-lane");
            let foreign_base = isolated_base("sibling-other-parent");
            std::fs::create_dir_all(&base).unwrap();
            std::fs::create_dir_all(&foreign_base).unwrap();
            let mut storage =
                SourceResolver::for_hardened_base(&base, PrimaryGitChoices::default()).unwrap();
            let mut foreign =
                SourceResolver::for_hardened_base(&foreign_base, PrimaryGitChoices::default())
                    .unwrap();
            let (lane, other) = match lane_index {
                0 => (&mut storage.git_sources, &mut foreign.git_sources),
                1 => (
                    &mut storage.workspace_members,
                    &mut foreign.workspace_members,
                ),
                _ => (
                    &mut storage.external_local_sources,
                    &mut foreign.external_local_sources,
                ),
            };
            std::mem::swap(lane, other);
            let error = storage.verify_path_identity().unwrap_err();
            assert!(
                error.to_string().contains("outside its retained parent"),
                "{lane_index}: {error}"
            );
            drop(storage);
            drop(foreign);
            assert!(base.starts_with(std::env::temp_dir()));
            assert!(foreign_base.starts_with(std::env::temp_dir()));
            std::fs::remove_dir_all(base).unwrap();
            std::fs::remove_dir_all(foreign_base).unwrap();
        }
    }

    #[test]
    #[cfg_attr(
        windows,
        ignore = "Windows prevents replacement while the retained storage-root handle is open"
    )]
    fn retained_private_root_rejects_path_replacement() {
        let base = isolated_base("replacement");
        crate::test_support::create_private_dir_all(&base).expect("create isolated cache base");
        let storage = SourceResolver::create_beneath(&base, PrimaryGitChoices::default())
            .expect("production private-root constructor");
        let retained = storage.root().with_extension("retained");
        std::fs::rename(storage.root(), &retained).expect("move retained root");
        crate::test_support::create_private_dir(storage.root()).expect("replace root pathname");
        let error = storage
            .verify_path_identity()
            .expect_err("replacement must not satisfy retained storage custody");
        assert!(error.to_string().contains("no longer identifies"));

        let _ = std::fs::remove_dir_all(storage.root());
        drop(storage);
        let _ = std::fs::remove_dir_all(base);
    }

    #[test]
    #[cfg_attr(
        windows,
        ignore = "Windows prevents replacement while the retained storage-lane handle is open"
    )]
    fn retained_private_lane_rejects_path_replacement() {
        for lane_name in ["git-sources", "workspace-members", "external-local-sources"] {
            let base = isolated_base(&format!("lane-replacement-{lane_name}"));
            crate::test_support::create_private_dir_all(&base).expect("create isolated cache base");
            let storage = SourceResolver::create_beneath(&base, PrimaryGitChoices::default())
                .expect("production private-root constructor");
            let lane = match lane_name {
                "git-sources" => storage.git_sources(),
                "workspace-members" => storage.workspace_members(),
                _ => storage.external_local_sources(),
            }
            .path()
            .to_path_buf();
            let retained = lane.with_extension("retained");
            std::fs::rename(&lane, &retained).expect("move retained lane");
            crate::test_support::create_private_dir(&lane).expect("replace lane pathname");
            let error = storage
                .verify_path_identity()
                .expect_err("replacement must not satisfy retained lane custody");
            assert!(
                error.to_string().contains("no longer identifies"),
                "{lane_name}: {error}"
            );

            drop(storage);
            let _ = std::fs::remove_dir_all(base);
        }
    }

    // Custody refuses a group- or world-writable ancestor, so a cache base the
    // resolver creates itself must be private whatever the host's umask. With
    // `create_dir_all` it was 0755 under umask 022 and 0775 under umask 002,
    // and the second made every later resolution refuse its own cache.
    #[test]
    #[cfg(unix)]
    fn a_cache_base_the_resolver_creates_is_private_to_its_user() {
        use std::os::unix::fs::PermissionsExt;

        let base = isolated_base("created-base").join("nested");
        let storage = SourceResolver::create_beneath(&base, PrimaryGitChoices::default())
            .expect("create a missing cache base");
        for directory in [base.parent().expect("base parent"), base.as_path()] {
            let mode = std::fs::metadata(directory)
                .expect("read created base mode")
                .permissions()
                .mode();
            assert_eq!(mode & 0o777, 0o700, "{}", directory.display());
        }
        drop(storage);
        let _ = std::fs::remove_dir_all(base.parent().expect("base parent"));
    }
}
