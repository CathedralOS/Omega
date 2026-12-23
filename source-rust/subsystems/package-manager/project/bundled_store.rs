// Custody-verified persistent and in-process store for immutable bundled Build and Product handoffs under `bundled-build-store/v1`.

use super::{
    AcquiredBuildSource, PackageCommandError, SettledRegistration, SettledSource, SourceHost,
};
use crate::resolution::graph::PackageRootSourceRequest;
use build_consent::source_acquisition::bundled_store::PrivateArtifactStoreRoot;
use build_consent::source_acquisition::capture::{CapturedSourceNode, CapturedSourceTree};
use build_consent::source_acquisition::local::resolution_observations::CapturedLocalSource;
use build_consent::source_acquisition::{ImmutableSourceResolution, SourceLineage};
use package_compilation::build_declarations::{BuildDeclaration, BuildRequest, DependencyPurpose};
use package_compilation::bundled_record::{
    read_build_handoff, read_compilation_inputs, read_vec_with, write_build_handoff,
    write_compilation_inputs, write_slice_with,
};
use package_compilation::{PackageBuildEntries, PackageBuildHandoff, PackageCompilationInputs};
use project_build::build_evaluation_result::EvaluatedBuild;
use project_build::build_evaluation_result::bundled_record::{
    read_evaluated_build, write_evaluated_build,
};
use record_storage::{Record, RecordError, RecordLimits, RecordReader, RecordWriter};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use target::TargetProfile;
use wire::digest_encoder::DomainDigestEncoder;

const RECORD_MAGIC: &[u8; 8] = b"OMGBUND5";

const KEY_DOMAIN: &[u8] = b"omega-bundled-build-store-v3\0";
const INPUTS_DOMAIN: &[u8] = b"omega-bundled-compilation-inputs-v2\0";
const PAYLOAD_DOMAIN: &[u8] = b"omega-bundled-store-payload-v2\0";
const MAXIMUM_ENTRY_BYTES: usize = 64 * 1024 * 1024;

/// Record limits aligned with `MAXIMUM_ENTRY_BYTES`.
///
/// `RecordLimits::default().elements` is 4 MiB, which `String`/`Vec<u8>` byte
/// lengths exhaust on bundled packages like `{system}` (~4.5 MiB) even though
/// `bytes` already allows 64 MiB.
fn bundled_record_limits() -> RecordLimits {
    RecordLimits {
        bytes: MAXIMUM_ENTRY_BYTES,
        elements: MAXIMUM_ENTRY_BYTES,
        ..RecordLimits::default()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct StoredBundledChild {
    pub(super) package_name: String,
    pub(super) purpose: DependencyPurpose,
    pub(super) store_key: [u8; 32], // Domain-separated BLAKE3 key into `bundled-build-store/v1`.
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
    pub(super) stored_handoffs: Vec<(
        (DependencyPurpose, TargetProfile, [u8; 32]),
        PackageBuildHandoff,
    )>,
    pub(super) transitive_children: Vec<StoredBundledChild>,
}

/// Flat sorted table of in-process retained bundled records keyed by store digest.
///
/// Replaces `BTreeMap<[u8; 32], Arc<BundledStoreRecord>>` with one contiguous
/// allocation and binary-search lookup.
struct RetainedEntries<V> {
    entries: Vec<([u8; 32], V)>, // Kept strictly sorted by 32-byte store key.
}

impl<V> RetainedEntries<V> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    // Check the ends first before binary-searching the interior so monotonic
    // appends and single-entry tables avoid binary search overhead.
    fn lookup_slot(&self, key: &[u8; 32]) -> Result<usize, usize> {
        let Some((last_key, _)) = self.entries.last() else {
            return Err(0);
        };
        let last_index = self.entries.len() - 1;
        match last_key.cmp(key) {
            std::cmp::Ordering::Less => return Err(self.entries.len()),
            std::cmp::Ordering::Equal => return Ok(last_index),
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 0 {
            return Err(0);
        }
        match self.entries[0].0.cmp(key) {
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Less => {}
        }
        if last_index == 1 {
            return Err(1);
        }
        match self.entries[1..last_index].binary_search_by_key(key, |(entry_key, _)| *entry_key) {
            Ok(offset) => Ok(offset + 1),
            Err(offset) => Err(offset + 1),
        }
    }

    fn get(&self, key: &[u8; 32]) -> Option<&V> {
        let slot = self.lookup_slot(key).ok()?;
        Some(&self.entries[slot].1)
    }

    fn insert(&mut self, key: [u8; 32], value: V) {
        match self.lookup_slot(&key) {
            Ok(slot) => self.entries[slot].1 = value,
            Err(slot) => {
                if slot == self.entries.len() {
                    self.entries.push((key, value));
                } else {
                    self.entries.insert(slot, (key, value));
                }
            }
        }
    }
}

static RETAINED_BUNDLED_RECORDS: OnceLock<Mutex<RetainedEntries<Arc<BundledStoreRecord>>>> =
    OnceLock::new();

fn retained_records() -> &'static Mutex<RetainedEntries<Arc<BundledStoreRecord>>> {
    RETAINED_BUNDLED_RECORDS.get_or_init(|| Mutex::new(RetainedEntries::new()))
}

/// Release process-local retained bundled Build/Product records once project
/// opening has completed so their memory is reclaimed before Stage 06 checking.
struct PendingStoreWrites {
    in_flight: Mutex<usize>,
    drained: Condvar,
}

impl PendingStoreWrites {
    fn new() -> Self {
        Self {
            in_flight: Mutex::new(0),
            drained: Condvar::new(),
        }
    }

    fn begin(&self) {
        let mut guard = self
            .in_flight
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        *guard += 1;
    }

    fn finish(&self) {
        let mut guard = self
            .in_flight
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        *guard = guard.saturating_sub(1);
        if *guard == 0 {
            self.drained.notify_all();
        }
    }

    fn flush(&self) {
        let mut guard = self
            .in_flight
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        while *guard > 0 {
            guard = self
                .drained
                .wait(guard)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
    }
}

static PENDING_STORE_WRITES: OnceLock<PendingStoreWrites> = OnceLock::new();

fn pending_store_writes() -> &'static PendingStoreWrites {
    PENDING_STORE_WRITES.get_or_init(PendingStoreWrites::new)
}

struct PendingStoreWriteGuard;

impl Drop for PendingStoreWriteGuard {
    fn drop(&mut self) {
        pending_store_writes().finish();
    }
}

/// Wait for every asynchronous `bundled-build-store/v1` persistence task to finish
/// writing its verified entry before callers inspect disk state or drop memory tables.
pub(super) fn flush_pending_store_writes() {
    if let Some(pending) = PENDING_STORE_WRITES.get() {
        pending.flush();
    }
}

pub fn clear_in_process_bundled_records() {
    flush_pending_store_writes();
    if let Some(table) = RETAINED_BUNDLED_RECORDS.get()
        && let Ok(mut guard) = table.lock()
    {
        guard.entries.clear();
        guard.entries.shrink_to_fit();
    }
    crate::review::clear_in_process_bundled_reviews();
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
) -> Result<Option<usize>, PackageCommandError> {
    let Some(record) = load_record(key, child.source_capture().tree()) else {
        return Ok(None);
    };
    if record.evaluated.configuration.project_declaration.as_ref() != Some(&record.declaration) {
        return Ok(None);
    }
    let (toolchain_identity, toolchain_root) = host.toolchain_identity()?;
    // Stage every transitive grandchild before mutating `host.settled` so any
    // validation mismatch falls back cleanly without leaving partial state.
    let mut pending_grandchildren: Vec<SettledSource> = Vec::new();
    for grandchild in &record.transitive_children {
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
            &toolchain_identity,
            &toolchain_root,
            &gc_backing,
        ) else {
            return Ok(None);
        };
        if expected_gc_key != grandchild.store_key {
            return Ok(None);
        }
        let Some(gc_record) =
            load_record(grandchild.store_key, gc_acquired.source_capture().tree())
        else {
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
    for pending in pending_grandchildren {
        host.remember_settled(pending)?;
    }
    let settled = project_build::SettledDependency::from_restored_bundled(
        record.evaluated.clone(),
        record.inputs.clone(),
    );
    let restored_source_index = host.remember_settled(SettledSource {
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
        transitive_bundled_children: record.transitive_children.clone(),
    })?;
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
            &record.transitive_children,
            StoredBundledChild {
                package_name: child_name,
                purpose,
                store_key: key,
            },
        );
    }
    Ok(Some(restored_source_index))
}

// Commit the immutable capture in its canonical order. Never reopen paths after
// acquisition. Framing includes empty files, directory structure and link spelling.
fn hash_capture(hasher: &mut DomainDigestEncoder, tree: &CapturedSourceTree) {
    for (path, node) in tree.entries() {
        hasher.bytes(path.as_os_str().as_encoded_bytes());
        match node {
            CapturedSourceNode::Directory => hasher.byte(0),
            CapturedSourceNode::File { bytes, executable } => {
                hasher.byte(1);
                hasher.bool(*executable);
                hasher.bytes(bytes);
            }
            CapturedSourceNode::Symlink { target } => {
                hasher.byte(2);
                hasher.bytes(target.as_os_str().as_encoded_bytes());
            }
        }
    }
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
    hash_capture(&mut hasher, child.source_capture().tree());
    Some(hasher.finish())
}

pub(super) fn compilation_inputs_digest(
    inputs: &PackageCompilationInputs,
) -> Result<[u8; 32], String> {
    let mut writer = RecordWriter::new(bundled_record_limits());
    write_compilation_inputs(inputs, &mut writer)
        .map_err(|error| format!("cannot digest compilation inputs: {error}"))?;
    let bytes = writer.finish();
    let mut hasher = DomainDigestEncoder::new(INPUTS_DOMAIN);
    hasher.bytes(&bytes);
    Ok(hasher.finish())
}

fn payload_digest(magic: &[u8], key: &[u8; 32], payload: &[u8]) -> [u8; 32] {
    let mut hasher = DomainDigestEncoder::new(PAYLOAD_DOMAIN);
    hasher.bytes(magic);
    hasher.raw(key);
    hasher.bytes(payload);
    hasher.finish()
}

impl Record for BundledStoreRecord {
    fn write(&self, writer: &mut RecordWriter) -> Result<(), RecordError> {
        writer.record(|output| {
            self.declaration.write(output)?;
            self.build_entries.write(output)?;
            self.source_requests.write(output)?;
            write_evaluated_build(&self.evaluated, output)?;
            write_compilation_inputs(&self.inputs, output)?;
            write_slice_with(&self.stored_handoffs, output, |(key, handoff), output| {
                output.record(|output| {
                    key.0.write(output)?;
                    key.1.write(output)?;
                    key.2.write(output)?;
                    write_build_handoff(handoff, output)
                })
            })?;
            write_slice_with(&self.transitive_children, output, |child, output| {
                output.record(|output| {
                    child.package_name.write(output)?;
                    child.purpose.write(output)?;
                    child.store_key.write(output)
                })
            })
        })
    }
    fn read<Context>(reader: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        reader.record(|input| {
            let declaration = BuildDeclaration::read(input)?;
            let build_entries = PackageBuildEntries::read(input)?;
            let source_requests = Vec::<BuildRequest>::read(input)?;
            let evaluated = read_evaluated_build(input)?;
            let inputs = read_compilation_inputs(input)?;
            let stored_handoffs = read_vec_with(input, |input| {
                input.record(|input| {
                    let purpose = DependencyPurpose::read(input)?;
                    let target = TargetProfile::read(input)?;
                    let digest = <[u8; 32]>::read(input)?;
                    let handoff = read_build_handoff(input)?;
                    if handoff.package() != inputs.root()
                        || handoff.purpose() != purpose
                        || handoff.target() != target
                    {
                        return Err(input.error(
                            "bundled handoff does not match its package, purpose or target",
                        ));
                    }
                    Ok(((purpose, target, digest), handoff))
                })
            })?;
            if stored_handoffs.len() > 1 {
                let mut seen_handoff_keys: Vec<_> = stored_handoffs
                    .iter()
                    .map(|((purpose, target, digest), _)| (*purpose, target.target_name(), *digest))
                    .collect();
                seen_handoff_keys.sort_unstable();
                if seen_handoff_keys.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err(input.error("bundled store record has duplicate handoff key"));
                }
            }
            let transitive_children = read_vec_with(input, |input| {
                input.record(|input| {
                    let package_name = String::read(input)?;
                    if package_name.is_empty() {
                        return Err(
                            input.error("bundled store transitive child has empty package name")
                        );
                    }
                    Ok(StoredBundledChild {
                        package_name,
                        purpose: DependencyPurpose::read(input)?,
                        store_key: <[u8; 32]>::read(input)?,
                    })
                })
            })?;
            if transitive_children.len() > 1 {
                let mut seen_child_keys: Vec<[u8; 32]> = transitive_children
                    .iter()
                    .map(|child| child.store_key)
                    .collect();
                seen_child_keys.sort_unstable();
                if seen_child_keys.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err(
                        input.error("bundled store record has duplicate transitive child key")
                    );
                }
            }
            Ok(BundledStoreRecord {
                declaration,
                build_entries,
                source_requests,
                evaluated,
                inputs,
                stored_handoffs,
                transitive_children,
            })
        })
    }
}

pub(super) fn encode_verified_entry(
    key: [u8; 32],
    record: &BundledStoreRecord,
    tree: &CapturedSourceTree,
) -> Result<Vec<u8>, String> {
    // Reserve one record identity per captured file. Both the filesystem
    // and Build inputs refer to these buffers. Replacing only the tree would
    // split those shared references and change the compilation input digest.
    let mut writer = RecordWriter::new(bundled_record_limits());
    for bytes in captured_files(tree) {
        let (_, first) = writer
            .shared_identity(Arc::as_ptr(bytes), bytes.len())
            .map_err(|error| error.to_string())?;
        if !first {
            return Err("bundled capture has duplicate file buffer identities".to_owned());
        }
    }
    record
        .write(&mut writer)
        .map_err(|error| error.to_string())?;
    let payload = writer.finish();
    let digest = payload_digest(RECORD_MAGIC, &key, &payload);
    let mut out = Vec::with_capacity(RECORD_MAGIC.len() + 64 + payload.len());
    out.extend_from_slice(RECORD_MAGIC);
    out.extend_from_slice(&key);
    out.extend_from_slice(&digest);
    out.extend_from_slice(&payload);
    Ok(out)
}

pub(super) fn decode_verified_entry(
    expected_key: [u8; 32],
    bytes: &[u8],
    tree: &CapturedSourceTree,
) -> Result<BundledStoreRecord, String> {
    let header_len = RECORD_MAGIC.len() + 64;
    if !(header_len..=MAXIMUM_ENTRY_BYTES).contains(&bytes.len()) {
        return Err("bundled store entry has invalid length".to_owned());
    }
    let (magic, body) = bytes.split_at(RECORD_MAGIC.len());
    let (stored_key, body) = body.split_at(32);
    let (digest, payload) = body.split_at(32);
    if stored_key != expected_key || payload_digest(magic, &expected_key, payload) != digest {
        return Err("bundled store entry failed context or payload verification".to_owned());
    }
    if magic != RECORD_MAGIC {
        return Err("bundled store entry has invalid header".to_owned());
    }
    read_payload(payload, tree).map_err(|error| format!("invalid bundled artifact: {error}"))
}

fn captured_files(tree: &CapturedSourceTree) -> impl Iterator<Item = &Arc<[u8]>> {
    tree.entries().filter_map(|(_, node)| {
        if let CapturedSourceNode::File { bytes, .. } = node {
            Some(bytes)
        } else {
            None
        }
    })
}

fn read_payload(
    payload: &[u8],
    tree: &CapturedSourceTree,
) -> Result<BundledStoreRecord, RecordError> {
    let mut reader = RecordReader::<()>::new(payload, bundled_record_limits())?;
    for (index, bytes) in captured_files(tree).enumerate() {
        let identity = index as u64 + 1;
        reader.begin_shared(identity)?;
        reader.finish_shared(identity, Arc::clone(bytes))?;
    }
    let record = BundledStoreRecord::read(&mut reader)?;
    reader.finish()?;
    Ok(record)
}

fn entry_file_name<'a>(key: &[u8; 32], buffer: &'a mut [u8; 68]) -> &'a str {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for (index, &byte) in key.iter().enumerate() {
        buffer[index * 2] = HEX[(byte >> 4) as usize];
        buffer[index * 2 + 1] = HEX[(byte & 0x0f) as usize];
    }
    buffer[64..68].copy_from_slice(b".bin");
    std::str::from_utf8(buffer).expect("hex filename is valid ASCII")
}

pub(super) fn load_record(
    key: [u8; 32],
    tree: &CapturedSourceTree,
) -> Option<Arc<BundledStoreRecord>> {
    if let Ok(entries) = retained_records().lock()
        && let Some(record) = entries.get(&key)
    {
        return Some(Arc::clone(record));
    }
    let root = PrivateArtifactStoreRoot::open_bundled_build_v1().ok()?;
    let mut name_buffer = [0u8; 68];
    let entry_name = entry_file_name(&key, &mut name_buffer);
    let bytes = root
        .read_verified_entry(entry_name, MAXIMUM_ENTRY_BYTES)
        .ok()??;
    let decoded = Arc::new(decode_verified_entry(key, &bytes, tree).ok()?);
    retain_in_memory(key, Arc::clone(&decoded));
    Some(decoded)
}

fn persist_record_to_disk(key: [u8; 32], record: &BundledStoreRecord, tree: &CapturedSourceTree) {
    if let Ok(bytes) = encode_verified_entry(key, record, tree)
        && bytes.len() <= MAXIMUM_ENTRY_BYTES
        && let Ok(root) = PrivateArtifactStoreRoot::open_bundled_build_v1()
    {
        let mut name_buffer = [0u8; 68];
        let entry_name = entry_file_name(&key, &mut name_buffer);
        let _ = root.write_verified_entry(entry_name, &bytes);
    }
}

pub(super) fn store_record(
    key: [u8; 32],
    record: Arc<BundledStoreRecord>,
    capture: CapturedLocalSource,
) {
    retain_in_memory(key, Arc::clone(&record));
    if worker_budget::on_budget_worker() && worker_budget::current_workers() > 1 {
        pending_store_writes().begin();
        worker_budget::spawn(move || {
            let _guard = PendingStoreWriteGuard;
            persist_record_to_disk(key, &record, capture.tree());
        });
    } else {
        persist_record_to_disk(key, &record, capture.tree());
    }
}

fn retain_in_memory(key: [u8; 32], record: Arc<BundledStoreRecord>) {
    if let Ok(mut entries) = retained_records().lock() {
        entries.insert(key, record);
    }
}

#[cfg(test)]
mod bundled_child_stack_tests {
    use super::*;

    #[test]
    fn current_envelope_binds_version_and_rejects_a_valid_previous_envelope() {
        let mut key = [0; 32];
        key[0] = 0x11;
        key[31] = 0x22;
        let payload = b"bundled-v5-entry";
        let digest = payload_digest(RECORD_MAGIC, &key, payload);
        // Same envelope vector as the Omega bundled store.
        assert_eq!(
            digest,
            [
                241, 133, 184, 9, 36, 226, 204, 148, 196, 159, 10, 106, 151, 54, 160, 14, 48, 69,
                133, 108, 218, 56, 67, 112, 23, 18, 208, 220, 105, 105, 141, 3
            ]
        );
        let old_digest = payload_digest(b"OMGBUND4", &key, payload);
        assert_ne!(digest, old_digest);
        let mut stale = b"OMGBUND4".to_vec();
        stale.extend_from_slice(&key);
        stale.extend_from_slice(&old_digest);
        stale.extend_from_slice(payload);
        let tree = CapturedSourceTree::new([]).unwrap();
        let Err(error) = decode_verified_entry(key, &stale, &tree) else {
            panic!("prior bundled format admitted");
        };
        assert_eq!(error, "bundled store entry has invalid header");
    }

    #[test]
    fn capture_commitment_distinguishes_contents_paths_modes_and_boundaries() {
        let digest = |path: &str, bytes: &[u8], executable: bool| {
            let tree = CapturedSourceTree::new([(
                path.into(),
                CapturedSourceNode::File {
                    bytes: Arc::from(bytes),
                    executable,
                },
            )])
            .unwrap();
            let mut hasher = DomainDigestEncoder::new(KEY_DOMAIN);
            hash_capture(&mut hasher, &tree);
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

    #[test]
    fn pending_store_writes_barrier_waits_for_background_writers() {
        let tracker = PendingStoreWrites::new();
        let completed = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        std::thread::scope(|scope| {
            for _ in 0..4 {
                tracker.begin();
                let completed_flag = std::sync::Arc::clone(&completed);
                let tracker_ref = &tracker;
                scope.spawn(move || {
                    completed_flag.fetch_add(1, std::sync::atomic::Ordering::Release);
                    tracker_ref.finish();
                });
            }
            tracker.flush();
        });
        assert_eq!(completed.load(std::sync::atomic::Ordering::Acquire), 4);
    }
}

#[cfg(test)]
mod product_tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::path::Path;

    #[test]
    fn warm_window_products_replan_on_handoff_input_miss() {
        // Isolate both the process-wide retained records and the persistent store.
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
        let fixtures = manifest.join("../../application/tests/fixtures/linux_window/run");
        let open = |case: &str| {
            super::super::open_products(
                super::super::ProjectInput::File(&fixtures.join(case).join("build.omg")),
                &[TargetProfile::LinuxX64],
                true,
                false,
                workspace.path(),
                Default::default(),
            )
            .unwrap()
            .into_single()
            .unwrap();
        };
        open("selection");
        open("paste");
        // A valid target slot can describe a different transitive input graph.
        // Force that miss independently of the host and prior cache contents.
        let mut records = retained_records().lock().unwrap();
        assert!(!records.entries.is_empty());
        for (_, record) in &mut records.entries {
            for ((_, _, digest), _) in &mut Arc::make_mut(record).stored_handoffs {
                digest[0] ^= 1;
            }
        }
        drop(records);
        open("portable");
    }
}
