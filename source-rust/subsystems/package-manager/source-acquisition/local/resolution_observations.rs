// Value types for captured local sources, published local snapshots, and
// resolver-issued resolution observations in the `local` module.

use crate::source_acquisition::capture::{CapturedSourceNode, CapturedSourceTree, SlabStr};
use crate::source_acquisition::limits::CANONICAL_DIRECTORY_MODE;
use crate::source_acquisition::tree::ResolvedSourceTree;
use crate::source_acquisition::tree::capture::canonical_relative_path_bytes;
use crate::source_acquisition::tree::identity::SourceIdentityHasher;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Clone)]
pub struct CapturedLocalSource {
    pub(crate) requested_root: PathBuf, // Provenance and routing spelling only; never permission to reopen the live checkout.
    pub(crate) normalized: ResolvedSourceTree, // Canonical root, counts, and content identity of the captured tree.
    pub(crate) tree: Arc<CapturedSourceTree>,  // Invocation-owned in-memory source tree.
    pub(crate) selection_identity: [u8; 32], // Caller inventory commitment, independent of physical root lineage.
}

impl PartialEq for CapturedLocalSource {
    fn eq(&self, other: &Self) -> bool {
        self.selection_identity == other.selection_identity
            && self.normalized == other.normalized
            && self.requested_root == other.requested_root
            && (Arc::ptr_eq(&self.tree, &other.tree) || self.tree == other.tree)
    }
}

impl Eq for CapturedLocalSource {}

impl record_storage::Record for CapturedLocalSource {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.requested_root.write(output)?;
            self.normalized.write(output)?;
            self.tree.write(output)?;
            self.selection_identity.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let requested_root = PathBuf::read(input)?;
            let normalized = ResolvedSourceTree::read(input)?;
            let tree = Arc::<CapturedSourceTree>::read(input)?;
            let selection_identity = <[u8; 32]>::read(input)?;
            verify_captured_local_source_commitment(&normalized, &tree)
                .map_err(|reason| input.error(reason))?;
            Ok(Self {
                requested_root,
                normalized,
                tree,
                selection_identity,
            })
        })
    }
}

fn symlink_stays_within_root(link_path: &Path, target: &Path) -> bool {
    let raw_bytes = target.as_os_str().as_encoded_bytes();
    if raw_bytes.is_empty() || raw_bytes.contains(&0) || target.is_absolute() {
        return false;
    }
    let mut depth = link_path
        .parent()
        .map_or(0usize, |parent| parent.components().count());
    for component in target.components() {
        match component {
            Component::Prefix(_) | Component::RootDir => return false,
            Component::CurDir => {}
            Component::ParentDir => {
                let Some(next) = depth.checked_sub(1) else {
                    return false;
                };
                depth = next;
            }
            Component::Normal(_) => {
                depth = depth.saturating_add(1);
            }
        }
    }
    true
}

fn verify_captured_local_source_commitment(
    normalized: &ResolvedSourceTree,
    tree: &CapturedSourceTree,
) -> Result<(), &'static str> {
    let mut entries: Vec<(Vec<u8>, &Path, &CapturedSourceNode)> = tree
        .entries()
        .map(|(path, node)| (canonical_relative_path_bytes(path), path, node))
        .collect();
    if !entries.is_sorted_by(|left, right| left.0 <= right.0) {
        entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    }
    let mut identity = SourceIdentityHasher::new(entries.len());
    let mut file_count = 0usize;
    for (relative_bytes, path, node) in &entries {
        match node {
            CapturedSourceNode::Directory => {
                identity.add_directory(relative_bytes, CANONICAL_DIRECTORY_MODE);
            }
            CapturedSourceNode::File { bytes, executable } => {
                identity
                    .add_file(relative_bytes, *executable, bytes)
                    .map_err(|_| "captured local source byte total overflowed")?;
                file_count += 1;
            }
            CapturedSourceNode::Symlink { target } => {
                if !symlink_stays_within_root(path, target) {
                    return Err("captured local source symlink escapes root");
                }
                identity.add_symlink(relative_bytes, target.as_os_str().as_encoded_bytes());
                file_count += 1;
            }
        }
    }
    let (byte_count, content_identity) = identity.finish();
    if normalized.file_count != file_count
        || normalized.byte_count != byte_count
        || normalized.content_identity != content_identity
    {
        return Err("captured local source metadata disagrees with captured tree");
    }
    Ok(())
}

impl CapturedLocalSource {
    pub const fn selection_identity(&self) -> &[u8; 32] {
        &self.selection_identity
    }

    pub fn requested_root(&self) -> &Path {
        &self.requested_root
    }
    pub fn canonical_live_root(&self) -> &Path {
        &self.normalized.root
    }
    pub fn normalized(&self) -> &ResolvedSourceTree {
        &self.normalized
    }
    pub fn tree(&self) -> &Arc<crate::source_acquisition::capture::CapturedSourceTree> {
        &self.tree
    }
    pub fn is_entire_tree_selection(&self) -> bool {
        self.selection_identity == super::entire_tree_selection_identity()
    }
}

#[derive(Debug, Clone)]
pub struct BundledLibrarySnapshot {
    pub normalized: ResolvedSourceTree,
    pub catalog_text: SlabStr,
    pub initial_member: Option<(String, CapturedLocalSource)>,
}

pub use crate::source_acquisition::tree::{
    ResolvedLocalSource, VerifiedPackageSourceEntry, VerifiedPackageSourceEntryKind,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalSourceResolutionObservation {
    pub(super) schema_version: u32, // Matches `LOCAL_RESOLUTION_OBSERVATION_SCHEMA_VERSION`.
    pub(super) identity: String, // Hex digest binding request, canonical root, publication, limits, custody, and rehash.
    pub(super) custody_identity: String, // Origin-and-content custody address from `LocalSnapshotAddress`.
}

impl LocalSourceResolutionObservation {
    pub const fn schema_version(&self) -> u32 {
        self.schema_version
    }

    pub fn identity(&self) -> &str {
        &self.identity
    }

    #[cfg(test)]
    pub(crate) fn custody_identity(&self) -> &str {
        &self.custody_identity
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedLocalSnapshot {
    requested_root: PathBuf, // Caller-supplied path spelling before canonicalization.
    canonical_live_root: PathBuf, // Canonical live checkout root bound into the snapshot address.
    snapshot_root: PathBuf, // Read-only materialized `source/` root inside the publication directory.
    normalized: ResolvedSourceTree, // Final exact-tree rehash and counts of `snapshot_root`.
    resolution_observation: LocalSourceResolutionObservation, // Resolver-issued provenance binding all paths and checks.
}

impl ResolvedLocalSnapshot {
    pub(super) fn from_issued_parts(
        requested_root: PathBuf,
        canonical_live_root: PathBuf,
        snapshot_root: PathBuf,
        normalized: ResolvedSourceTree,
        resolution_observation: LocalSourceResolutionObservation,
    ) -> Self {
        Self {
            requested_root,
            canonical_live_root,
            snapshot_root,
            normalized,
            resolution_observation,
        }
    }

    pub fn requested_root(&self) -> &Path {
        &self.requested_root
    }

    pub fn canonical_live_root(&self) -> &Path {
        &self.canonical_live_root
    }

    pub fn snapshot_root(&self) -> &Path {
        &self.snapshot_root
    }

    pub const fn normalized(&self) -> &ResolvedSourceTree {
        &self.normalized
    }

    pub const fn resolution_observation(&self) -> &LocalSourceResolutionObservation {
        &self.resolution_observation
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(record_storage::Record)]
    struct RawCapturedLocalSource {
        requested_root: PathBuf,
        normalized: ResolvedSourceTree,
        tree: Arc<CapturedSourceTree>,
        selection_identity: [u8; 32],
    }

    #[test]
    fn captured_local_source_decode_preserves_wire_layout_and_verifies_commitment() {
        let root = PathBuf::from("/workspace/pkg");
        let valid = CapturedLocalSource::from_frozen_entries(
            root.clone(),
            [
                (PathBuf::from("a"), CapturedSourceNode::Directory),
                (
                    PathBuf::from("a/b.omg"),
                    CapturedSourceNode::File {
                        bytes: crate::source_acquisition::capture::SlabBytes::from(
                            b"inside".as_slice(),
                        ),
                        executable: false,
                    },
                ),
                // `a-b.omg` sorts after `a/b.omg` in `PathBuf` order (`a` < `a-b.omg`)
                // but before `a/b.omg` in canonical byte order (`'-'` < `'/'`).
                (
                    PathBuf::from("a-b.omg"),
                    CapturedSourceNode::File {
                        bytes: crate::source_acquisition::capture::SlabBytes::from(
                            b"dash".as_slice(),
                        ),
                        executable: true,
                    },
                ),
                (
                    PathBuf::from("a/link.omg"),
                    CapturedSourceNode::Symlink {
                        target: PathBuf::from("../a-b.omg"),
                    },
                ),
            ],
        )
        .unwrap();

        let encoded = record_storage::encode(&valid, Default::default()).unwrap();
        let raw_matching = RawCapturedLocalSource {
            requested_root: valid.requested_root.clone(),
            normalized: valid.normalized.clone(),
            tree: Arc::clone(&valid.tree),
            selection_identity: valid.selection_identity,
        };
        assert_eq!(
            encoded,
            record_storage::encode(&raw_matching, Default::default()).unwrap(),
            "manual Record impl must preserve exact wire framing"
        );
        let decoded: CapturedLocalSource =
            record_storage::decode(&encoded, Default::default()).unwrap();
        assert_eq!(decoded, valid);

        // Forging content_identity, file_count, or byte_count must be rejected.
        let forged_hash = RawCapturedLocalSource {
            normalized: ResolvedSourceTree {
                content_identity:
                    "sha256:0000000000000000000000000000000000000000000000000000000000000000".into(),
                ..valid.normalized.clone()
            },
            ..raw_matching
        };
        let bytes = record_storage::encode(&forged_hash, Default::default()).unwrap();
        assert!(record_storage::decode::<CapturedLocalSource>(&bytes, Default::default()).is_err());

        let forged_count = RawCapturedLocalSource {
            requested_root: valid.requested_root.clone(),
            normalized: ResolvedSourceTree {
                file_count: valid.normalized.file_count + 1,
                ..valid.normalized.clone()
            },
            tree: Arc::clone(&valid.tree),
            selection_identity: valid.selection_identity,
        };
        let bytes = record_storage::encode(&forged_count, Default::default()).unwrap();
        assert!(record_storage::decode::<CapturedLocalSource>(&bytes, Default::default()).is_err());

        let forged_bytes = RawCapturedLocalSource {
            requested_root: valid.requested_root.clone(),
            normalized: ResolvedSourceTree {
                byte_count: valid.normalized.byte_count + 1,
                ..valid.normalized.clone()
            },
            tree: Arc::clone(&valid.tree),
            selection_identity: valid.selection_identity,
        };
        let bytes = record_storage::encode(&forged_bytes, Default::default()).unwrap();
        assert!(record_storage::decode::<CapturedLocalSource>(&bytes, Default::default()).is_err());

        // Even with a self-consistent recomputed hash, escaping or absolute symlinks must be rejected.
        #[cfg(unix)]
        let absolute_target = PathBuf::from("/etc/passwd");
        #[cfg(windows)]
        let absolute_target = PathBuf::from(r"C:\Windows\win.ini");
        for bad_target in [PathBuf::from("../escape"), absolute_target] {
            let tree = Arc::new(
                CapturedSourceTree::new([(
                    PathBuf::from("evil"),
                    CapturedSourceNode::Symlink {
                        target: bad_target.clone(),
                    },
                )])
                .unwrap(),
            );
            let mut hasher = SourceIdentityHasher::new(1);
            hasher.add_symlink(b"evil", bad_target.as_os_str().as_encoded_bytes());
            let (byte_count, content_identity) = hasher.finish();
            let raw = RawCapturedLocalSource {
                requested_root: root.clone(),
                normalized: ResolvedSourceTree {
                    root: root.clone(),
                    file_count: 1,
                    byte_count,
                    content_identity,
                },
                tree,
                selection_identity: valid.selection_identity,
            };
            let bytes = record_storage::encode(&raw, Default::default()).unwrap();
            assert!(
                record_storage::decode::<CapturedLocalSource>(&bytes, Default::default()).is_err(),
                "escaping symlink target {} must be rejected on decode",
                bad_target.display()
            );
        }
    }
}
