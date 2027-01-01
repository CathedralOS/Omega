//! Reuse immutable bundled Builds, handoffs and checked reviews within a package session.

use super::{
    AcquiredBuildSource, PackageCommandError, SettledRegistration, SettledSource, SourceHost,
};
use crate::resolution::graph::PackageRootSourceRequest;
use crate::review::BundledReviewRecord;
use build_consent::source_acquisition::{ImmutableSourceResolution, SourceLineage};
use package_compilation::build_declarations::{BuildDeclaration, BuildRequest, DependencyPurpose};
use package_compilation::{PackageBuildEntries, PackageBuildHandoff, PackageCompilationInputs};
use project_build::build_evaluation_result::EvaluatedBuild;
use std::sync::Arc;
use target::TargetProfile;
use wire::digest_encoder::DomainDigestEncoder;

const KEY_DOMAIN: &[u8] = b"omega-bundled-build-store-v3\0";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct StoredBundledChild {
    pub(super) package_name: String,
    pub(super) purpose: DependencyPurpose,
    pub(super) store_key: [u8; 32], // BLAKE3 key for the session's bundled Build.
}

/// Flat LIFO stack of active bundled-child frames reusing a single contiguous
/// backing buffer across nested bundled package evaluations.
#[derive(Default)]
pub(super) struct BundledChildStack {
    items: Vec<StoredBundledChild>, // Contiguous storage for all active frames, deduplicated per frame.
    frame_starts: Vec<u32>,         // Start offset of each nested Build frame into `items`.
}

impl BundledChildStack {
    pub(super) fn push_frame(&mut self) {
        self.frame_starts
            .push(u32::try_from(self.items.len()).expect("active bundled child stack exceeds u32"));
    }

    pub(super) fn pop_frame(&mut self) -> Vec<StoredBundledChild> {
        let Some(start) = self.frame_starts.pop() else {
            return Vec::new();
        };
        let start = start as usize;
        if start >= self.items.len() {
            return Vec::new();
        }
        self.items.drain(start..).collect()
    }

    pub(super) fn has_active_frame(&self) -> bool {
        !self.frame_starts.is_empty()
    }

    pub(super) fn merge_into_top_frame(
        &mut self,
        transitive_children: &[StoredBundledChild],
        self_child: StoredBundledChild,
    ) {
        let Some(&start) = self.frame_starts.last() else {
            return;
        };
        let start = start as usize;
        let frame_len = self.items.len().saturating_sub(start);
        let total_entries = frame_len + transitive_children.len() + 1;
        // Switch from linear scan to a scratch open-addressed table once a frame
        // grows past 9 entries so deep bundled graphs stay linear in entry count.
        if total_entries > 9 {
            let bucket_count = (total_entries * 2).next_power_of_two().max(16);
            let mask = bucket_count - 1;
            let mut buckets = vec![usize::MAX; bucket_count];
            for offset in 0..frame_len {
                let key = &self.items[start + offset].store_key;
                let mut slot = digest_bucket_seed(key) & mask;
                loop {
                    let occupied = buckets[slot];
                    if occupied == usize::MAX {
                        buckets[slot] = offset;
                        break;
                    }
                    if self.items[start + occupied].store_key == *key {
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
            }
            for child in transitive_children {
                let mut slot = digest_bucket_seed(&child.store_key) & mask;
                loop {
                    let occupied = buckets[slot];
                    if occupied == usize::MAX {
                        buckets[slot] = self.items.len() - start;
                        self.items.push(child.clone());
                        break;
                    }
                    if self.items[start + occupied].store_key == child.store_key {
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
            }
            let mut slot = digest_bucket_seed(&self_child.store_key) & mask;
            loop {
                let occupied = buckets[slot];
                if occupied == usize::MAX {
                    self.items.push(self_child);
                    break;
                }
                if self.items[start + occupied].store_key == self_child.store_key {
                    break;
                }
                slot = (slot + 1) & mask;
            }
        } else {
            for child in transitive_children {
                if !self.items[start..]
                    .iter()
                    .any(|existing| existing.store_key == child.store_key)
                {
                    self.items.push(child.clone());
                }
            }
            if !self.items[start..]
                .iter()
                .any(|existing| existing.store_key == self_child.store_key)
            {
                self.items.push(self_child);
            }
        }
    }
}

fn digest_bucket_seed(digest: &[u8; 32]) -> usize {
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&digest[..8]);
    u64::from_le_bytes(bytes) as usize
}

#[derive(Clone)]
pub(super) struct BundledStoreRecord {
    pub(super) declaration: BuildDeclaration,
    pub(super) build_entries: PackageBuildEntries,
    pub(super) source_requests: Vec<BuildRequest>,
    pub(super) evaluated: EvaluatedBuild,
    pub(super) inputs: PackageCompilationInputs,
    pub(super) stored_handoffs: Arc<
        [(
            (DependencyPurpose, TargetProfile, [u8; 32]),
            PackageBuildHandoff,
        )],
    >,
    pub(super) transitive_children: Arc<[StoredBundledChild]>,
}

/// One open-addressed index for the invocation's domain-separated BLAKE3 keys.
/// Slots hold only a typed digest and an index into the corresponding dense
/// column. Growing the index never moves a Build or a checked review.
#[derive(Default)]
pub(crate) struct BundledStore {
    slots: Vec<Option<(BundledKey, usize)>>,
    builds: Vec<BundledStoreRecord>,
    reviews: Vec<BundledReviewRecord>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BundledKey {
    Build([u8; 32]),
    Review([u8; 32]),
}

impl BundledStore {
    fn slot(&self, key: BundledKey) -> usize {
        let mask = self.slots.len() - 1;
        let digest = match &key {
            BundledKey::Build(digest) | BundledKey::Review(digest) => digest,
        };
        let mut slot = digest_bucket_seed(digest) & mask;
        while self.slots[slot].is_some_and(|(stored, _)| stored != key) {
            slot = (slot + 1) & mask;
        }
        slot
    }

    fn row(&self, key: BundledKey) -> Option<usize> {
        if self.slots.is_empty() {
            return None;
        }
        self.slots[self.slot(key)].map(|(_, row)| row)
    }

    // Rows never leave the invocation. Keeping half of the slots vacant
    // ensures that probes always terminate without tombstones.
    fn index(&mut self, key: BundledKey, row: usize) {
        if self.builds.len() + self.reviews.len() >= self.slots.len() / 2 {
            let capacity = (self.slots.len() * 2).max(16);
            let prior = std::mem::replace(&mut self.slots, vec![None; capacity]);
            for (stored, retained) in prior.into_iter().flatten() {
                let slot = self.slot(stored);
                self.slots[slot] = Some((stored, retained));
            }
        }
        let slot = self.slot(key);
        self.slots[slot] = Some((key, row));
    }

    pub(super) fn has_builds(&self) -> bool {
        !self.builds.is_empty()
    }

    pub(super) fn build(&self, digest: &[u8; 32]) -> Option<&BundledStoreRecord> {
        self.builds.get(self.row(BundledKey::Build(*digest))?)
    }

    pub(super) fn retain_build(&mut self, digest: [u8; 32], build: BundledStoreRecord) {
        let key = BundledKey::Build(digest);
        if let Some(row) = self.row(key) {
            self.builds[row] = build;
        } else {
            self.index(key, self.builds.len());
            self.builds.push(build);
        }
    }

    pub(crate) fn review(&self, digest: &[u8; 32]) -> Option<&BundledReviewRecord> {
        self.reviews.get(self.row(BundledKey::Review(*digest))?)
    }

    pub(crate) fn retain_review(&mut self, digest: [u8; 32], review: BundledReviewRecord) {
        let key = BundledKey::Review(digest);
        if let Some(row) = self.row(key) {
            self.reviews[row] = review;
        } else {
            self.index(key, self.reviews.len());
            self.reviews.push(review);
        }
    }
}

pub(super) fn backing_is_empty(
    backing: &project_build::build_execution::DependencyBacking,
) -> bool {
    backing.frozen.is_none()
        && backing.programs.is_empty()
        && backing.directories.is_empty()
        && backing.delegated_filesystem.is_none()
        && backing.network.is_none()
}

pub(super) fn is_eligible_bundled_child(
    child: &AcquiredBuildSource,
    backing: &project_build::build_execution::DependencyBacking,
) -> bool {
    matches!(
        child.root_request(),
        PackageRootSourceRequest::Bundled { .. }
    ) && matches!(child.lineage(), SourceLineage::Bundled { .. })
        && matches!(
            child.resolution(),
            ImmutableSourceResolution::Bundled { .. }
        )
        && child.successor_capture().is_none()
        && backing_is_empty(backing)
}

pub(super) fn restore_bundled_into_host(
    host: &mut SourceHost<'_, '_>,
    child: &AcquiredBuildSource,
    purpose: DependencyPurpose,
    key: [u8; 32],
    backing: &project_build::build_execution::DependencyBacking,
    toolchain_identity: &str,
    toolchain_root: &std::path::Path,
) -> Result<Option<usize>, PackageCommandError> {
    let Some(record) = host.session.bundled.build(&key) else {
        return Ok(None);
    };
    if record.evaluated.configuration.project_declaration.as_ref() != Some(&record.declaration) {
        return Ok(None);
    }
    // Stage every transitive grandchild before mutating `host.settled` so any
    // validation mismatch falls back cleanly without leaving partial state.
    let mut pending_grandchildren: Vec<SettledSource> = Vec::new();
    for grandchild in record.transitive_children.iter() {
        if grandchild.store_key == key {
            return Ok(None);
        }
        if host
            .settled
            .iter()
            .any(|settled| settled.bundled_store_key == Some(grandchild.store_key))
            || pending_grandchildren
                .iter()
                .any(|settled| settled.bundled_store_key == Some(grandchild.store_key))
        {
            continue;
        }
        let Ok(gc_acquired) = host
            .acquisitions
            .acquire_bundled_package(&grandchild.package_name, child.limits())
        else {
            return Ok(None);
        };
        let gc_backing = project_build::build_execution::DependencyBacking::default();
        let Some(expected_gc_key) = compute_bundled_store_key(
            &gc_acquired,
            grandchild.purpose,
            host.profile,
            host.profile,
            &host.target_profiles,
            host.staged,
            toolchain_identity,
            toolchain_root,
            &gc_backing,
        ) else {
            return Ok(None);
        };
        if expected_gc_key != grandchild.store_key {
            return Ok(None);
        }
        let Some(gc_record) = host.session.bundled.build(&grandchild.store_key) else {
            return Ok(None);
        };
        if gc_record
            .evaluated
            .configuration
            .project_declaration
            .as_ref()
            != Some(&gc_record.declaration)
        {
            return Ok(None);
        }
        let Ok(gc_declared) = gc_acquired.declare_restored_bundled_build(
            &gc_record.declaration,
            gc_record.build_entries.clone(),
            &gc_record.source_requests,
        ) else {
            return Ok(None);
        };
        if gc_declared.identity() != gc_record.inputs.root() {
            return Ok(None);
        }
        let gc_settled = project_build::SettledDependency::from_restored_bundled(
            gc_record.evaluated.clone(),
            gc_record.inputs.clone(),
        );
        pending_grandchildren.push(SettledSource {
            registrations: vec![SettledRegistration {
                network: None,
                granted_programs: Default::default(),
                directories: Default::default(),
                delegated_filesystem: None,
                required_programs: Default::default(),
            }],
            source: gc_acquired,
            declaration: gc_declared,
            build: gc_settled,
            graph: None,
            stored_handoffs: gc_record.stored_handoffs.clone(),
            bundled_store_key: Some(grandchild.store_key),
            transitive_bundled_children: gc_record.transitive_children.clone(),
        });
    }
    let Ok(declared) = child.declare_restored_bundled_build(
        &record.declaration,
        record.build_entries.clone(),
        &record.source_requests,
    ) else {
        return Ok(None);
    };
    if declared.identity() != record.inputs.root() {
        return Ok(None);
    }
    let settled = project_build::SettledDependency::from_restored_bundled(
        record.evaluated.clone(),
        record.inputs.clone(),
    );
    let transitive_children = Arc::clone(&record.transitive_children);
    let restored = SettledSource {
        registrations: vec![SettledRegistration {
            network: backing.network.clone(),
            granted_programs: backing.programs.clone(),
            directories: backing.directories.clone(),
            delegated_filesystem: backing.delegated_filesystem.clone(),
            required_programs: Default::default(),
        }],
        source: child.clone(),
        declaration: declared,
        build: settled,
        graph: None,
        stored_handoffs: record.stored_handoffs.clone(),
        bundled_store_key: Some(key),
        transitive_bundled_children: Arc::clone(&transitive_children),
    };
    for pending in pending_grandchildren {
        host.remember_settled(pending)?;
    }
    let restored_source_index = host.remember_settled(restored)?;
    if host.active_bundled_children.has_active_frame() {
        let child_name = if let PackageRootSourceRequest::Bundled { name } = child.root_request() {
            name.as_str().to_owned()
        } else {
            host.settled[restored_source_index]
                .declaration
                .package_name()
                .to_owned()
        };
        host.active_bundled_children.merge_into_top_frame(
            &transitive_children,
            StoredBundledChild {
                package_name: child_name,
                purpose,
                store_key: key,
            },
        );
    }
    Ok(Some(restored_source_index))
}

pub(super) fn compute_bundled_store_key(
    child: &AcquiredBuildSource,
    purpose: DependencyPurpose,
    host_profile: TargetProfile,
    build_host_profile: TargetProfile,
    target_profiles: &[TargetProfile],
    staged: bool,
    toolchain_identity: &str,
    toolchain_root: &std::path::Path,
    backing: &project_build::build_execution::DependencyBacking,
) -> Option<[u8; 32]> {
    if !is_eligible_bundled_child(child, backing) {
        return None;
    }
    let PackageRootSourceRequest::Bundled { name } = child.root_request() else {
        return None;
    };
    let SourceLineage::Bundled { library, directory } = child.lineage() else {
        return None;
    };
    let ImmutableSourceResolution::Bundled { content } = child.resolution() else {
        return None;
    };
    let already_canonical = target_profiles.len() <= 1
        || target_profiles
            .windows(2)
            .all(|pair| pair[0].target_name() < pair[1].target_name());
    let mut owned_targets;
    let canonical_targets: &[TargetProfile] = if already_canonical {
        target_profiles
    } else {
        owned_targets = target_profiles.to_vec();
        owned_targets.sort_unstable_by_key(|target| target.target_name());
        owned_targets.dedup();
        &owned_targets
    };

    let mut hasher = DomainDigestEncoder::new(KEY_DOMAIN);
    hasher.bytes(&compiler_identity::compiler_identity());
    hasher.bytes(host_profile.target_name().as_bytes());
    hasher.bytes(build_host_profile.target_name().as_bytes());
    hasher.bytes(toolchain_identity.as_bytes());
    hasher.bytes(toolchain_root.as_os_str().as_encoded_bytes());
    hasher.bytes(name.as_str().as_bytes());
    hasher.bytes(&crate::lock::hex::encode_hex_digest(library.digest()));
    hasher.bytes(directory.as_str().as_bytes());
    hasher.bytes(&crate::lock::hex::encode_hex_digest(content.digest()));
    hasher.bytes(
        child
            .source_capture()
            .normalized()
            .content_identity
            .as_bytes(),
    );
    hasher.bytes(
        child
            .source_capture()
            .canonical_live_root()
            .as_os_str()
            .as_encoded_bytes(),
    );
    hasher.u64(canonical_targets.len() as u64);
    for target in canonical_targets {
        hasher.bytes(target.target_name().as_bytes());
    }
    hasher.u64(match purpose {
        DependencyPurpose::Product => 1,
        DependencyPurpose::Build => 2,
    });
    hasher.bool(staged);
    let limits = child.limits();
    hasher.u64(limits.max_bytes);
    hasher.u64(limits.max_entries as u64);
    hasher.u64(limits.max_depth as u64);
    hasher.bool(backing.directories.is_empty());
    hasher.bool(backing.programs.is_empty());
    hasher.bool(backing.delegated_filesystem.is_none());
    hasher.bool(backing.network.is_none());
    hasher.bool(backing.frozen.is_none());
    hasher.raw(&child.source_capture().tree().tree_digest());
    Some(hasher.finish())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capture_commitment_distinguishes_contents_paths_modes_and_boundaries() {
        use build_consent::source_acquisition::capture::{
            CapturedSourceNode, CapturedSourceTree, SlabBytes,
        };
        let digest = |path: &str, bytes: &[u8], executable: bool| {
            let tree = CapturedSourceTree::new([(
                path.into(),
                CapturedSourceNode::File {
                    bytes: SlabBytes::from(bytes),
                    executable,
                },
            )])
            .unwrap();
            let mut hasher = DomainDigestEncoder::new(KEY_DOMAIN);
            hasher.raw(&tree.tree_digest());
            hasher.finish()
        };
        let original = digest("file", b"abc", false);
        assert_eq!(original, digest("file", b"abc", false));
        assert_ne!(original, digest("file", b"abd", false));
        assert_ne!(original, digest("filea", b"bc", false));
        assert_ne!(original, digest("file", b"abc", true));
    }

    fn child(tag: u8) -> StoredBundledChild {
        let mut store_key = [0u8; 32];
        store_key[0] = tag;
        store_key[31] = tag;
        StoredBundledChild {
            package_name: format!("pkg_{tag}"),
            purpose: DependencyPurpose::Product,
            store_key,
        }
    }

    #[test]
    fn nested_frames_deduplicate_in_both_linear_and_hash_paths() {
        let mut stack = BundledChildStack::default();
        assert!(!stack.has_active_frame());
        assert!(stack.pop_frame().is_empty());

        // Outer frame with linear dedup (<= 9 entries).
        stack.push_frame();
        assert!(stack.has_active_frame());
        stack.merge_into_top_frame(&[child(1), child(2)], child(3));
        stack.merge_into_top_frame(&[child(2)], child(3));

        // Inner frame with > 9 entries exercising open-addressed hash-table dedup.
        stack.push_frame();
        let batch: Vec<_> = (10u8..22u8).map(child).collect();
        stack.merge_into_top_frame(&batch, child(22));
        stack.merge_into_top_frame(&[child(10), child(15), child(23)], child(22));
        let inner = stack.pop_frame();
        assert_eq!(inner.len(), 14);
        assert_eq!(inner[0].store_key[0], 10);
        assert_eq!(inner[12].store_key[0], 22);
        assert_eq!(inner[13].store_key[0], 23);

        // Empty nested frame returns empty Vec without disturbing outer frame.
        stack.push_frame();
        assert!(stack.pop_frame().is_empty());

        // Outer frame preserved intact.
        let outer = stack.pop_frame();
        assert_eq!(outer.len(), 3);
        assert_eq!(outer[0].store_key[0], 1);
        assert_eq!(outer[1].store_key[0], 2);
        assert_eq!(outer[2].store_key[0], 3);
        assert!(!stack.has_active_frame());
    }
}

#[cfg(test)]
mod product_tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::path::Path;

    #[test]
    fn warm_window_products_replan_on_handoff_input_miss() {
        // Use a private source cache without changing other tests' environment.
        let workspace = TemporaryDirectory::create("window-handoffs", false).unwrap();
        if std::env::var_os("OMEGA_WINDOW_CACHE_TEST").is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .arg("--exact")
                .arg(std::thread::current().name().unwrap())
                .env("OMEGA_WINDOW_CACHE_TEST", "1")
                .env("OMEGA_CACHE_DIR", workspace.path())
                .status()
                .unwrap();
            assert!(status.success());
            return;
        }
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        package_compilation::toolchain_library::configure(
            &manifest.join("../../../source/library"),
        )
        .unwrap();
        let fixtures = manifest.join("../../application/tests/fixtures");
        let mut session = crate::PackageBuildSession::create(workspace.path()).unwrap();
        let open = |session: &mut crate::PackageBuildSession, case: &str| {
            let (product, _) = super::super::open_products_with_scoped(
                super::super::ProjectInput::File(&fixtures.join(case).join("build.omg")),
                &[TargetProfile::LinuxX64],
                true,
                false,
                session,
                Default::default(),
                super::super::OpenPurpose::Product,
            )
            .unwrap()
            .into_product()
            .unwrap()
            .into_single()
            .unwrap();
            product
                .package_inputs()
                .unwrap()
                .dependency_build_handoffs()
                .cloned()
                .collect::<Vec<_>>()
        };
        assert!(!open(&mut session, "linux_window/run/selection").is_empty());
        let handoffs = open(&mut session, "linux_window/run/paste");
        // Live Products need not precompute any handoffs. Seed a real target
        // slot with a mismatched input digest and a different package's handoff.
        // Accepting it by target alone would lose a required dependency.
        let expected = handoffs
            .iter()
            .find(|handoff| handoff.purpose() == DependencyPurpose::Product)
            .unwrap();
        // All window fixtures now use the same bundled system package.
        // Obtain another product handoff for the same target from hardware.
        let hardware = open(&mut session, "simd/positive/i8x32");
        let other = hardware
            .iter()
            .find(|handoff| {
                handoff.package() != expected.package()
                    && handoff.target() == expected.target()
                    && handoff.purpose() == expected.purpose()
            })
            .unwrap();
        let record = session
            .bundled
            .builds
            .iter_mut()
            .find(|record| record.inputs.root() == expected.package())
            .unwrap();
        let mut digest = record.inputs.structural_content_digest();
        digest[0] ^= 1;
        record.stored_handoffs = Arc::from([(
            (expected.purpose(), expected.target(), digest),
            other.clone(),
        )]);
        let replanned = open(&mut session, "linux_window/run/portable");
        assert!(
            replanned
                .iter()
                .any(|handoff| handoff.package() == expected.package()
                    && handoff.target() == expected.target()
                    && handoff.purpose() == expected.purpose())
        );
        session.close().unwrap();
        assert!(!session.bundled.has_builds());
    }
}
