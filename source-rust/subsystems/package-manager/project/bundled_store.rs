/*
Custody-verified persistent store for immutable bundled Build and Product handoffs.

Stores checked `EvaluatedBuild`s, `PackageCompilationInputs`, and precomputed
`PackageBuildHandoff`s under `<current_user_cache_base()>/CathedralOS/Omega/bundled-build-store/v1/`,
plus an in-process warm store so repeated resolutions within one CLI invocation
or across warm invocations skip re-evaluating `{system}`, `{core}`,
`{allocation}`, and `{allocation_bump}` while never bypassing checks for
local, Git, staged, or grant-bearing packages.
*/

use super::{
    AcquiredBuildSource, PackageCommandError, SettledRegistration, SettledSource, SourceHost,
};
use crate::resolution::graph::PackageRootSourceRequest;
use build_consent::source_acquisition::bundled_store::{DomainSha256, PrivateArtifactStoreRoot};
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
use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};
use std::sync::{Arc, Mutex, OnceLock};
use target::TargetProfile;

const RECORD_MAGIC: &[u8; 8] = b"OMGBUND2";
const KEY_DOMAIN: &[u8] = b"omega-bundled-build-store-v1";
const INPUTS_DOMAIN: &[u8] = b"omega-bundled-compilation-inputs-v1";
const PAYLOAD_DOMAIN: &[u8] = b"omega-bundled-store-payload-v1";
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
    pub(super) store_key: [u8; 32],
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
    entries: Vec<([u8; 32], V)>,
}

impl<V> RetainedEntries<V> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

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
pub fn clear_in_process_bundled_records() {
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
    let Some(record) = load_record(key) else {
        return Ok(None);
    };
    if record.evaluated.configuration.project_declaration.as_ref() != Some(&record.declaration) {
        return Ok(None);
    }
    let (toolchain_identity, toolchain_root) = host.toolchain_identity()?;
    for grandchild in &record.transitive_children {
        if host
            .settled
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
        let Some(gc_record) = load_record(grandchild.store_key) else {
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
        host.remember_settled(SettledSource {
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
        })?;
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
    if let Some(frame) = host.active_bundled_children.last_mut() {
        for gc in &record.transitive_children {
            if !frame
                .iter()
                .any(|existing| existing.store_key == gc.store_key)
            {
                frame.push(gc.clone());
            }
        }
        if !frame.iter().any(|existing| existing.store_key == key) {
            let child_name = match child.root_request() {
                PackageRootSourceRequest::Bundled { name } => name.as_str().to_owned(),
                _ => host.settled[restored_source_index]
                    .declaration
                    .package_name()
                    .to_owned(),
            };
            frame.push(StoredBundledChild {
                package_name: child_name,
                purpose,
                store_key: key,
            });
        }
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

    let mut hasher = DomainSha256::new(KEY_DOMAIN);
    hasher.update_bytes(&compiler_identity::compiler_identity());
    hasher.update_bytes(host_profile.target_name().as_bytes());
    hasher.update_bytes(build_host_profile.target_name().as_bytes());
    hasher.update_bytes(toolchain_identity.as_bytes());
    hasher.update_bytes(toolchain_root.to_string_lossy().as_bytes());
    hasher.update_bytes(name.as_str().as_bytes());
    hasher.update_bytes(&crate::lock::hex::encode_hex_digest(library.digest()));
    hasher.update_bytes(directory.as_str().as_bytes());
    hasher.update_bytes(&crate::lock::hex::encode_hex_digest(content.digest()));
    hasher.update_bytes(
        child
            .source_capture()
            .normalized()
            .content_identity
            .as_bytes(),
    );
    hasher.update_bytes(
        child
            .source_capture()
            .canonical_live_root()
            .to_string_lossy()
            .as_bytes(),
    );
    hasher.update_u64(canonical_targets.len() as u64);
    for target in canonical_targets {
        hasher.update_bytes(target.target_name().as_bytes());
    }
    hasher.update_u64(match purpose {
        DependencyPurpose::Product => 1,
        DependencyPurpose::Build => 2,
    });
    hasher.update_bool(staged);
    let limits = child.limits();
    hasher.update_u64(limits.max_bytes);
    hasher.update_u64(limits.max_entries as u64);
    hasher.update_u64(limits.max_depth as u64);
    hasher.update_bool(backing.directories.is_empty());
    hasher.update_bool(backing.programs.is_empty());
    hasher.update_bool(backing.delegated_filesystem.is_none());
    hasher.update_bool(backing.network.is_none());
    hasher.update_bool(backing.frozen.is_none());
    Some(hasher.finish())
}

pub(super) fn compilation_inputs_digest(
    inputs: &PackageCompilationInputs,
) -> Result<[u8; 32], String> {
    let mut writer = RecordWriter::new(bundled_record_limits());
    write_compilation_inputs(inputs, &mut writer)
        .map_err(|error| format!("cannot digest compilation inputs: {error}"))?;
    let bytes = writer.finish();
    let mut hasher = DomainSha256::new(INPUTS_DOMAIN);
    hasher.update_bytes(&bytes);
    Ok(hasher.finish())
}

fn payload_digest(payload: &[u8]) -> [u8; 32] {
    let mut hasher = DomainSha256::new(PAYLOAD_DOMAIN);
    hasher.update_bytes(payload);
    hasher.finish()
}

pub(super) fn encode_verified_entry(
    key: [u8; 32],
    record: &BundledStoreRecord,
) -> Result<Vec<u8>, String> {
    let mut payload_writer = RecordWriter::new(bundled_record_limits());
    payload_writer
        .record(|output| {
            record.declaration.write(output)?;
            record.build_entries.write(output)?;
            record.source_requests.write(output)?;
            write_evaluated_build(&record.evaluated, output)?;
            write_compilation_inputs(&record.inputs, output)?;
            write_slice_with(&record.stored_handoffs, output, |(key, handoff), output| {
                output.record(|output| {
                    key.0.write(output)?;
                    key.1.write(output)?;
                    key.2.write(output)?;
                    write_build_handoff(handoff, output)
                })
            })?;
            write_slice_with(&record.transitive_children, output, |child, output| {
                output.record(|output| {
                    child.package_name.write(output)?;
                    child.purpose.write(output)?;
                    child.store_key.write(output)
                })
            })
        })
        .map_err(|error| format!("cannot encode bundled store payload: {error}"))?;
    let payload = payload_writer.finish();
    let digest = payload_digest(&payload);
    let mut out = Vec::with_capacity(RECORD_MAGIC.len() + 32 + 32 + payload.len());
    out.extend_from_slice(RECORD_MAGIC);
    out.extend_from_slice(&key);
    out.extend_from_slice(&digest);
    out.extend_from_slice(&payload);
    Ok(out)
}

pub(super) fn decode_verified_entry(
    expected_key: [u8; 32],
    bytes: &[u8],
) -> Result<BundledStoreRecord, String> {
    let header_len = RECORD_MAGIC.len() + 32 + 32;
    if bytes.len() < header_len || &bytes[..RECORD_MAGIC.len()] != RECORD_MAGIC {
        return Err("bundled store entry has invalid header".to_owned());
    }
    let stored_key = &bytes[RECORD_MAGIC.len()..RECORD_MAGIC.len() + 32];
    if stored_key != expected_key {
        return Err("bundled store entry key does not match requested build context".to_owned());
    }
    let expected_digest = &bytes[RECORD_MAGIC.len() + 32..header_len];
    let payload = &bytes[header_len..];
    if payload_digest(payload) != expected_digest {
        return Err("bundled store entry failed payload digest verification".to_owned());
    }
    let mut reader = RecordReader::<()>::new(payload, bundled_record_limits())
        .map_err(|error| format!("bundled store entry payload header invalid: {error}"))?;
    let record = reader
        .record(|input| {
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
                    Ok(((purpose, target, digest), handoff))
                })
            })?;
            let transitive_children = read_vec_with(input, |input| {
                input.record(|input| {
                    Ok(StoredBundledChild {
                        package_name: String::read(input)?,
                        purpose: DependencyPurpose::read(input)?,
                        store_key: <[u8; 32]>::read(input)?,
                    })
                })
            })?;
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
        .map_err(|error| format!("bundled store entry payload is malformed: {error}"))?;
    reader
        .finish()
        .map_err(|error| format!("bundled store entry has trailing bytes: {error}"))?;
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

pub(super) fn load_record(key: [u8; 32]) -> Option<Arc<BundledStoreRecord>> {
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
    let decoded = Arc::new(decode_verified_entry(key, &bytes).ok()?);
    retain_in_memory(key, Arc::clone(&decoded));
    Some(decoded)
}

pub(super) fn store_record(key: [u8; 32], record: Arc<BundledStoreRecord>) {
    retain_in_memory(key, Arc::clone(&record));
    if let Ok(bytes) = encode_verified_entry(key, &record)
        && bytes.len() <= MAXIMUM_ENTRY_BYTES
        && let Ok(root) = PrivateArtifactStoreRoot::open_bundled_build_v1()
    {
        let mut name_buffer = [0u8; 68];
        let entry_name = entry_file_name(&key, &mut name_buffer);
        let _ = root.write_verified_entry(entry_name, &bytes);
    }
}

fn retain_in_memory(key: [u8; 32], record: Arc<BundledStoreRecord>) {
    if let Ok(mut entries) = retained_records().lock() {
        entries.insert(key, record);
    }
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests {
    use super::*;
    use crate::operations::begin_local_project_preparation;
    use build_consent::source_acquisition::{ExternalSourceContext, LocalSourceLimits};
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::fs;

    #[test]
    fn bundled_store_rejects_tampered_bytes_and_key_mismatches() {
        let host = TargetProfile::host_if_supported().unwrap();
        let library =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library");
        package_compilation::toolchain_library::configure(&library).unwrap();

        let temp = TemporaryDirectory::create("bundled-store-verify", false).unwrap();
        let root = temp.path();
        let app = root.join("app");
        fs::create_dir_all(&app).unwrap();
        fs::write(app.join("main.omg"), "machine main() {}").unwrap();
        fs::write(
            app.join("build.omg"),
            r#"use {omega}/build/dependency.omg;
use main.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "allocation" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |main|::main);
}
"#,
        )
        .unwrap();

        let local = AcquiredBuildSource::capture_local(
            &app,
            LocalSourceLimits::default(),
            ExternalSourceContext::derive(b"bundled-store-verify"),
        )
        .unwrap();
        assert!(!is_eligible_bundled_child(&local, &Default::default()));

        let lib_id = package_compilation::toolchain_library::identity().unwrap();
        let lib_root = package_compilation::toolchain_library::root().unwrap();
        let preparation =
            begin_local_project_preparation(&app.join("build.omg"), &[host], false).unwrap();
        let mut acquisitions = preparation.source_acquisitions().unwrap();
        let allocation = acquisitions
            .acquire_bundled_package("allocation", Default::default())
            .unwrap();
        assert!(is_eligible_bundled_child(&allocation, &Default::default()));

        let k1 = compute_bundled_store_key(
            &allocation,
            DependencyPurpose::Product,
            host,
            host,
            &[host],
            false,
            &lib_id,
            &lib_root,
            &Default::default(),
        )
        .unwrap();
        let k_other_purpose = compute_bundled_store_key(
            &allocation,
            DependencyPurpose::Build,
            host,
            host,
            &[host],
            false,
            &lib_id,
            &lib_root,
            &Default::default(),
        )
        .unwrap();
        let k_other_targets = compute_bundled_store_key(
            &allocation,
            DependencyPurpose::Product,
            host,
            host,
            &[TargetProfile::LinuxX64, TargetProfile::WindowsX64],
            false,
            &lib_id,
            &lib_root,
            &Default::default(),
        )
        .unwrap();
        assert_ne!(k1, k_other_purpose);
        assert_ne!(k1, k_other_targets);

        let with_network = project_build::build_execution::DependencyBacking {
            network: Some(Arc::new(
                package_compilation::BuildNetworkInvocation::Granted { peer: None },
            )),
            ..Default::default()
        };
        assert!(!is_eligible_bundled_child(&allocation, &with_network));

        assert!(decode_verified_entry(k1, b"OMGBUND1short").is_err());

        // Real open_products_with populates and hits the persistent store on the 2nd invocation,
        // and encoding/tampering verifies cryptographic commitments end to end.
        let build_dir_1 = root.join("out-1");
        let build_dir_2 = root.join("out-2");
        let products_1 = crate::project::open_products(
            crate::project::ProjectInput::File(&app.join("build.omg")),
            &[host],
            false,
            false,
            &build_dir_1,
            Default::default(),
        )
        .unwrap();
        assert!(products_1.select(host).is_ok());

        let loaded = load_record(k1).expect("bundled allocation store entry must exist after open");
        let encoded = encode_verified_entry(k1, &loaded).unwrap();
        let round_tripped = decode_verified_entry(k1, &encoded).unwrap();
        assert_eq!(round_tripped.declaration, loaded.declaration);
        assert_eq!(round_tripped.inputs, loaded.inputs);
        assert_eq!(round_tripped.stored_handoffs, loaded.stored_handoffs);
        assert!(decode_verified_entry(k_other_purpose, &encoded).is_err());
        let mut tampered = encoded.clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 0x5A;
        assert!(decode_verified_entry(k1, &tampered).is_err());

        let products_2 = crate::project::open_products(
            crate::project::ProjectInput::File(&app.join("build.omg")),
            &[host],
            false,
            false,
            &build_dir_2,
            Default::default(),
        )
        .unwrap();
        assert!(products_2.select(host).is_ok());
    }

    #[test]
    fn staged_audio_build_reopens_product_only_bundled_dependency() {
        let Some(host) = TargetProfile::host_if_supported() else {
            return;
        };
        if host == TargetProfile::WindowsArm64 {
            return;
        }
        let workspace = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        package_compilation::toolchain_library::configure(&workspace.join("source/library"))
            .unwrap();
        let temp = TemporaryDirectory::create("staged-bundled-handoff", false).unwrap();
        let build = workspace.join("samples/programs/audio/sine_tone/build.omg");
        let preparation =
            crate::operations::LocalProjectPreparation::for_staged_entry(&build, &[host], true)
                .unwrap();
        let mut acquisitions = preparation.source_acquisitions().unwrap();
        let bundled_system = acquisitions
            .acquire_bundled_package("system", Default::default())
            .unwrap();
        let product_key = compute_bundled_store_key(
            &bundled_system,
            DependencyPurpose::Product,
            host,
            host,
            &[host],
            true,
            &package_compilation::toolchain_library::identity().unwrap(),
            &package_compilation::toolchain_library::root().unwrap(),
            &Default::default(),
        )
        .unwrap();
        let open = |output: &str| {
            crate::project::open_products(
                crate::project::ProjectInput::Staged(&build),
                &[host],
                true,
                false,
                &temp.path().join(output),
                Default::default(),
            )
            .and_then(|products| products.select(host).map(|_| ()))
            .unwrap();
        };
        open("populate");
        let cached = load_record(product_key).expect("expected a bundled system Product record");
        let [((purpose, _, _), _)] = cached.stored_handoffs.as_slice() else {
            panic!("expected one cached handoff for the requested target");
        };
        assert_eq!(*purpose, DependencyPurpose::Product);
        open("restore");
    }

    #[test]
    fn bundled_store_persists_and_round_trips_system_package() {
        let host = TargetProfile::host_if_supported().unwrap();
        let library =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library");
        package_compilation::toolchain_library::configure(&library).unwrap();
        let temp = TemporaryDirectory::create("bundled-sys-roundtrip", false).unwrap();
        let app = temp.path().join("app");
        fs::create_dir_all(&app).unwrap();
        fs::write(app.join("main.omg"), "machine main() {}").unwrap();
        let fs_build = app.join("build.omg");
        fs::write(
            &fs_build,
            r#"use {omega}/build/dependency.omg;
use main.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |main|::main);
}
"#,
        )
        .unwrap();
        let lib_id = package_compilation::toolchain_library::identity().unwrap();
        let lib_root = package_compilation::toolchain_library::root().unwrap();
        let preparation = begin_local_project_preparation(&fs_build, &[host], false).unwrap();
        let mut acquisitions = preparation.source_acquisitions().unwrap();
        assert_eq!(acquisitions.bundled_library_identity(), None);
        let system = acquisitions
            .acquire_bundled_package("system", Default::default())
            .unwrap();
        assert_eq!(
            acquisitions.bundled_library_identity(),
            Some(lib_id.as_str())
        );
        let key = compute_bundled_store_key(
            &system,
            DependencyPurpose::Product,
            host,
            host,
            &[host],
            false,
            &lib_id,
            &lib_root,
            &Default::default(),
        )
        .unwrap();

        let products_1 = crate::project::open_products(
            crate::project::ProjectInput::File(&fs_build),
            &[host],
            false,
            false,
            &temp.path().join("out-1"),
            Default::default(),
        )
        .unwrap();
        assert!(products_1.select(host).is_ok());

        let loaded = load_record(key).expect("bundled system store entry must exist after open");
        let encoded = encode_verified_entry(key, &loaded)
            .expect("bundled system store entry must encode within limits");
        let decoded = decode_verified_entry(key, &encoded)
            .expect("bundled system store entry must decode cleanly");
        assert_eq!(decoded.declaration, loaded.declaration);
        assert_eq!(decoded.inputs, loaded.inputs);
        assert_eq!(decoded.stored_handoffs, loaded.stored_handoffs);

        // Second open must hit the restored `{system}` entry cleanly.
        let products_2 = crate::project::open_products(
            crate::project::ProjectInput::File(&fs_build),
            &[host],
            false,
            false,
            &temp.path().join("out-2"),
            Default::default(),
        )
        .unwrap();
        let first = products_1.select(host).unwrap();
        let restored = products_2.select(host).unwrap();
        assert_eq!(first.package_inputs(), restored.package_inputs());
        assert!(
            first.source().parsed.files == restored.source().parsed.files,
            "restoring a bundled dependency changed the application's source map"
        );
    }

    #[test]
    fn retained_entries_keep_sorted_order_and_overwrite_in_place() {
        let mut retained = RetainedEntries::new();
        let key_a = [1u8; 32];
        let key_b = [2u8; 32];
        let key_c = [3u8; 32];
        let key_missing = [4u8; 32];

        retained.insert(key_c, 30u64);
        retained.insert(key_a, 10u64);
        retained.insert(key_b, 20u64);
        assert_eq!(retained.get(&key_a), Some(&10u64));
        assert_eq!(retained.get(&key_b), Some(&20u64));
        assert_eq!(retained.get(&key_c), Some(&30u64));
        assert_eq!(retained.get(&key_missing), None);

        retained.insert(key_b, 25u64);
        assert_eq!(retained.get(&key_b), Some(&25u64));
        assert_eq!(retained.entries.len(), 3);
        assert_eq!(retained.entries[0].0, key_a);
        assert_eq!(retained.entries[1].0, key_b);
        assert_eq!(retained.entries[2].0, key_c);
    }
}
