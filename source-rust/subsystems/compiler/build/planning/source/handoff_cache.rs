//! Reuse only the result of successful declaration admission. Source binding,
//! Product selection and independent dependency checks still run on every open.

// Support module for `planning::source`: content-addressed cache entry in the
// `"handoff"` lane storing a serialized `PackageBuildHandoff` prefixed with a
// 32-byte key-bound domain digest so tampered or colliding cache entries fail
// closed on `load()`.

use crate::build_evaluation_result::{ComputedBuildConfig, bundled_record::write_handoff_policy};
use artifacts::compile_timings::{BoundaryCounts, CompileTimings, StageMeta};
use build_consent::source_acquisition::bundled_store::format_hex_digest;
use package_compilation::source_assembly::HandoffWrites;
use package_compilation::{
    PackageBuildHandoff,
    bundled_record::{read_build_handoff, write_build_handoff},
};
use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};
use source_compiler::{CoreArtifactBackend, compiler_binary_identity, core_artifact_digest};

// @Volatile: bump `KEY` or `PAYLOAD` whenever `write_build_handoff` or
// `write_handoff_policy` changes wire layout so old cache entries cannot decode
// against a new schema.
const LANE: &str = "handoff";
const KEY: &[u8] = b"omega-admitted-handoff-v7";
const PAYLOAD: &[u8] = b"omega-admitted-handoff-payload-v2";

thread_local! {
    static HANDOFF_BYTES: std::cell::Cell<Vec<u8>> = const { std::cell::Cell::new(Vec::new()) };
}

// Take the buffer out before encoding. A nested package load cannot observe
// the outer writer, even when the backend calls back on this worker.
fn handoff_writer() -> RecordWriter {
    let bytes = HANDOFF_BYTES
        .try_with(std::cell::Cell::take)
        .unwrap_or_default();
    RecordWriter::with_buffer(RecordLimits::default(), bytes)
}

fn recycle(mut bytes: Vec<u8>) {
    // Bound only idle capacity. Larger records retain the ordinary wire limits.
    if bytes.capacity() <= 8 << 20 {
        bytes.clear();
        let _ = HANDOFF_BYTES.try_with(|slot| slot.set(bytes));
    }
}

pub(super) struct Entry<'store> {
    backend: &'store dyn CoreArtifactBackend,
    key: [u8; 32], // Domain hash binding source key, initial handoff, and Build handoff policy.
}

fn entry_key(compiler: &str, bytes: &[u8]) -> [u8; 32] {
    core_artifact_digest(KEY, &[compiler.as_bytes(), bytes])
}

impl<'store> Entry<'store> {
    pub(super) fn new(
        backend: &'store dyn CoreArtifactBackend,
        parsed: &source_compiler::ParsedStageSources,
        initial: &PackageBuildHandoff,
        build: &ComputedBuildConfig,
        writes: &super::HandoffWrites,
        timings: &mut CompileTimings,
    ) -> Option<Self> {
        let mut writer = handoff_writer();
        let started = timings.is_enabled().then(std::time::Instant::now);
        let project = writes.upgrade().unwrap_or_default();
        let encoded = write_declaration_sources(parsed, &mut writer, &project)?;
        if let Some(started) = started {
            timings.add_completed_with_counts(
                StageMeta::new(
                    "dependency handoff / encode coordinates",
                    "SourceMap",
                    "DeclarationKey",
                ),
                started.elapsed().as_micros(),
                BoundaryCounts::new(
                    parsed.files.len() as u64,
                    "coordinates",
                    encoded as u64,
                    "encoded_rows",
                ),
            );
        }
        // The initial handoff binds both profiles, package, closure, generated
        // sources, source consumption commitment and enabled unsafe atoms.
        write_build_handoff(initial, &mut writer).ok()?;
        write_handoff_policy(build, &mut writer).ok()?;
        let bytes = writer.finish();
        let key = entry_key(compiler_binary_identity(), &bytes);
        recycle(bytes);
        Some(Self { backend, key })
    }

    pub(super) fn load(&self) -> Option<PackageBuildHandoff> {
        let limits = RecordLimits::default();
        let bytes =
            self.backend
                .read_entry(LANE, &format_hex_digest(&self.key), limits.bytes + 32)?;
        let (digest, payload) = bytes.split_at_checked(32)?;
        if digest != core_artifact_digest(PAYLOAD, &[&self.key, payload]) {
            return None;
        }
        let mut reader = RecordReader::<()>::new(payload, limits).ok()?;
        let handoff = read_build_handoff(&mut reader).ok()?;
        reader.finish().ok()?;
        Some(handoff)
    }

    pub(super) fn save(&self, handoff: &PackageBuildHandoff, writes: &super::HandoffWrites) {
        if !self.backend.is_writable() {
            return;
        }
        let mut writer = handoff_writer();
        if write_build_handoff(handoff, &mut writer).is_err() {
            return;
        }
        let mut bytes = writer.finish();
        let digest = core_artifact_digest(PAYLOAD, &[&self.key, &bytes]);
        // The digest is outside the payload's byte budget. Prefix it only
        // after encoding so record offsets and bounds stay payload-relative.
        bytes.splice(..0, digest);
        let key = format_hex_digest(&self.key);
        if let Some(writes) = writes.upgrade() {
            // The scratch buffer can still have room for the whole catalogue
            // key. Retain only the encoded handoff until the batch is written.
            writes.submit(key, bytes.clone());
        } else {
            self.backend.write_entry(LANE, &key, &bytes);
        }
        recycle(bytes);
    }
}

#[test]
fn package_writers_isolate_nested_records_and_reuse_capacity() {
    let mut outer = handoff_writer();
    outer.extend(&[7; 4096]).unwrap();
    let mut nested = handoff_writer();
    nested.push(3).unwrap();
    assert_eq!(nested.finish(), [3]);
    let bytes = outer.finish();
    assert_eq!(bytes, [7; 4096]);
    let pointer = bytes.as_ptr();
    recycle(bytes);
    let mut next = handoff_writer();
    next.push(9).unwrap();
    let bytes = next.finish();
    assert_eq!(bytes.as_ptr(), pointer);
    assert_eq!(bytes, [9]);
}

#[test]
fn handoff_cache_key_changes_with_compiler_binary_identity() {
    let key_a = entry_key("compiler-a", b"handoff");
    let key_b = entry_key("compiler-b", b"handoff");
    assert_ne!(key_a, key_b);
    assert_eq!(key_a, entry_key("compiler-a", b"handoff"));
    assert_ne!(key_a, entry_key("compiler-a", b"other"));
}

#[test]
fn declaration_key_binds_contents_selection_and_root_order() {
    use source_compiler::representations::source_inputs::SourceMap;
    let key = |text: &str, select_second: bool, reverse: bool| {
        let mut files = SourceMap::default();
        let first = files
            .add("first.omg".into(), "data First {}".into())
            .source_id;
        let second = files.add("second.omg".into(), text.into()).source_id;
        if !select_second {
            files.retain_selected_sources(|file| file.source_id == first);
        }
        let mut roots = vec![first];
        if select_second {
            roots.push(second);
        }
        if reverse {
            roots.reverse();
        }
        let parsed = source_compiler::ParsedStageSources {
            files: std::sync::Arc::new(files),
            roots,
            syntax: Default::default(),
            imports: Vec::new(),
        };
        let mut writer = handoff_writer();
        write_declaration_sources(&parsed, &mut writer, &HandoffWrites::default()).unwrap();
        entry_key("compiler", &writer.finish())
    };
    let original = key("data Right {}", true, false);
    assert_eq!(original, key("data Right {}", true, false));
    assert_ne!(original, key("data Wrong {}", true, false));
    assert_ne!(original, key("data Right {}", false, false));
    assert_ne!(original, key("data Right {}", true, true));
    assert_ne!(
        key("data Right {}", false, false),
        key("data Wrong {}", false, false)
    );
}

// Bind all row coordinates, including unselected ones. The sorted selected
// IDs plus the catalogue length encode the complete selection bit vector.

const DECLARATION_CAPTURE_KEY_DOMAIN: &[u8] = b"omega-retained-handoff-declarations-v1";
const RETAINED_DECLARATION_TABLE_CAPACITY: usize = 64;

#[derive(Clone)]
struct RetainedDeclarationSnapshot {
    providers: Vec<retained_product_selections::RetainedProviderSelection>,
    native: Vec<retained_product_selections::CapturedNativeDeclaration>,
    intents: Vec<source_compiler::representations::declaration_selection::CapturedNativeIntent>,
    deferred_services: Vec<(String, [u8; 32])>,
}

impl RetainedDeclarationSnapshot {
    fn from_captured(declarations: &source_compiler::PackageHandoffDeclarations) -> Self {
        Self {
            providers: declarations.providers.clone(),
            native: declarations.native.clone(),
            intents: declarations.intents.clone(),
            deferred_services: declarations.deferred_services.clone(),
        }
    }

    fn into_captured(self) -> source_compiler::PackageHandoffDeclarations {
        source_compiler::PackageHandoffDeclarations {
            providers: self.providers,
            native: self.native,
            intents: self.intents,
            deferred_services: self.deferred_services,
        }
    }
}

fn retained_declaration_table()
-> &'static std::sync::Mutex<Vec<([u8; 32], RetainedDeclarationSnapshot)>> {
    static TABLE: std::sync::OnceLock<
        std::sync::Mutex<Vec<([u8; 32], RetainedDeclarationSnapshot)>>,
    > = std::sync::OnceLock::new();
    TABLE.get_or_init(|| std::sync::Mutex::new(Vec::new()))
}

fn write_canonical_source_file(
    file: &source_admission::SourceFile,
    content_digest: [u8; 32],
    output: &mut RecordWriter,
) -> Option<()> {
    file.path.write(output).ok()?;
    file.package_root.write(output).ok()?;
    file.package_identity.write(output).ok()?;
    file.origin.write(output).ok()?;
    file.resolution_stratum.write(output).ok()?;
    file.dependency_scope.write(output).ok()?;
    output.extend(&content_digest).ok()?;
    Some(())
}

/// Computes a SourceId-offset-independent and purpose-independent cryptographic
/// key committing to every input read by `PackageHandoffDeclarations::capture`.
pub(super) fn declaration_capture_key(
    parsed: &source_compiler::ParsedStageSources,
    package: semantic_vocabulary::PackageKeyIdentity,
    target_profile: target::TargetProfile,
    build_profile: target::TargetProfile,
    build: &ComputedBuildConfig,
    authors: &source_compiler::representations::source_inputs::SourceMap,
) -> Option<[u8; 32]> {
    let files = &parsed.files;
    let total_files = files.len();
    let mut dense_by_source_id: Vec<Option<source_text::SourceId>> = vec![None; total_files];

    let mut writer = handoff_writer();
    package.write(&mut writer).ok()?;
    target_profile
        .target_name()
        .to_owned()
        .write(&mut writer)
        .ok()?;
    build_profile
        .target_name()
        .to_owned()
        .write(&mut writer)
        .ok()?;

    // Bind every selected file in deterministic order, normalized to dense
    // selected-file indices so independent catalogues with different SourceId
    // prefixes share the same declaration-capture key.
    let selected_len = files.selected_files().count();
    writer.sequence(selected_len).ok()?;
    for (selected_index, file) in files.selected_files().enumerate() {
        let slot = file.source_id.0;
        if slot >= total_files {
            recycle(writer.finish());
            return None;
        }
        dense_by_source_id[slot] = Some(source_text::SourceId(selected_index));
        let digest = files.content_digest(file.source_id)?;
        write_canonical_source_file(file, digest, &mut writer)?;
    }

    writer.sequence(parsed.roots.len()).ok()?;
    for &root in &parsed.roots {
        let normalized = dense_by_source_id.get(root.0).copied().flatten()?;
        normalized.write(&mut writer).ok()?;
    }

    writer.sequence(parsed.imports.len()).ok()?;
    for binding in &parsed.imports {
        let mut normalized = binding.clone();
        let all_mapped = std::cell::Cell::new(true);
        normalized.remap_sources(|id| match dense_by_source_id.get(id.0).copied().flatten() {
            Some(mapped) => mapped,
            None => {
                all_mapped.set(false);
                id
            }
        });
        if !all_mapped.get() {
            recycle(writer.finish());
            return None;
        }
        normalized.write(&mut writer).ok()?;
    }

    // Bind every Build selection policy and native formation input.
    write_handoff_policy(build, &mut writer).ok()?;

    // Bind every selected author source (keeping author SourceIds because
    // operand SourceSpans inside `build` reference `authors` by SourceId).
    writer.sequence(authors.selected_files().count()).ok()?;
    for author_file in authors.selected_files() {
        author_file.source_id.write(&mut writer).ok()?;
        let digest = authors.content_digest(author_file.source_id)?;
        write_canonical_source_file(author_file, digest, &mut writer)?;
    }

    let bytes = writer.finish();
    let key = core_artifact_digest(
        DECLARATION_CAPTURE_KEY_DOMAIN,
        &[compiler_binary_identity().as_bytes(), &bytes],
    );
    recycle(bytes);
    Some(key)
}

pub(super) fn lookup_retained_declarations(
    key: [u8; 32],
) -> Option<source_compiler::PackageHandoffDeclarations> {
    let table = retained_declaration_table().lock().ok()?;
    table
        .iter()
        .find(|(existing_key, _)| *existing_key == key)
        .map(|(_, snapshot)| snapshot.clone().into_captured())
}

pub(super) fn record_retained_declarations(
    key: [u8; 32],
    declarations: &source_compiler::PackageHandoffDeclarations,
) {
    let Ok(mut table) = retained_declaration_table().lock() else {
        return;
    };
    if table.iter().any(|(existing_key, _)| *existing_key == key) {
        return;
    }
    if table.len() >= RETAINED_DECLARATION_TABLE_CAPACITY {
        table.remove(0);
    }
    table.push((
        key,
        RetainedDeclarationSnapshot::from_captured(declarations),
    ));
}

fn write_declaration_sources(
    parsed: &source_compiler::ParsedStageSources,
    output: &mut RecordWriter,
    writes: &HandoffWrites,
) -> Option<usize> {
    let files = &parsed.files;
    let (digest, encoded) = writes.coordinate_digest(files)?;
    output.sequence(files.len()).ok()?;
    output.extend(&digest).ok()?;
    output.sequence(files.selected_files().count()).ok()?;
    for file in files.selected_files() {
        file.source_id.write(output).ok()?;
    }
    parsed.roots.write(output).ok()?;
    parsed.imports.write(output).ok()?;
    Some(encoded)
}

#[test]
fn declaration_capture_key_is_source_id_offset_invariant_and_content_sensitive() {
    use source_compiler::representations::source_inputs::SourceMap;
    use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;

    let build_key = |prepend_unselected: bool, body_text: &str, include_import: bool| {
        let mut files = SourceMap::default();
        if prepend_unselected {
            let filler = files
                .add("unrelated_prefix.omg".into(), "data Prefix {}".into())
                .source_id;
            let _ = filler;
        }
        let first = files
            .add("first.omg".into(), "data First {}".into())
            .source_id;
        let second = files.add("second.omg".into(), body_text.into()).source_id;
        files.retain_selected_sources(|file| file.source_id == first || file.source_id == second);
        let mut imports = Vec::new();
        if include_import {
            imports.push(SourceScopedTopLevelBinding::file_import(
                first, second, "second",
            ));
        }
        let parsed = source_compiler::ParsedStageSources {
            files: std::sync::Arc::new(files),
            roots: vec![first, second],
            syntax: Default::default(),
            imports,
        };
        let authors = SourceMap::default();
        let build = ComputedBuildConfig {
            entry_schema: package_compilation::build_declarations::CheckedEntrySchema::check(
                None,
                &[],
                &[],
                &[],
                &[],
            )
            .unwrap(),
            enabled_unsafe_atoms: Default::default(),
            accepted_builds: Vec::new(),
            dependency_preparations: Default::default(),
            settings: Default::default(),
            native_binding_evaluation: None,
            root_binding_requests: Vec::new(),
            declared_product_selections: Vec::new(),
            product_selection_requests: Vec::new(),
            native_formations: Vec::new(),
            native_binding_requests: Vec::new(),
            native_export_requests: Vec::new(),
            behavior_exclusion_requests: Vec::new(),
            project_declaration: None,
            optimization_report_request: Default::default(),
            evaluation_usage: None,
            observation_summary: None,
            executed_entry: None,
            generated_sources: Vec::new(),
        };
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let profile = target::TargetProfile::LinuxX64;
        declaration_capture_key(&parsed, package, profile, profile, &build, &authors)
            .expect("declaration capture key")
    };

    let base = build_key(false, "data Second {}", true);
    let shifted = build_key(true, "data Second {}", true);
    assert_eq!(
        base, shifted,
        "unselected SourceId prefix must not change key"
    );

    let edited = build_key(false, "data Changed {}", true);
    assert_ne!(base, edited, "content change must change key");

    let without_import = build_key(false, "data Second {}", false);
    assert_ne!(base, without_import, "import change must change key");

    let sample = source_compiler::PackageHandoffDeclarations {
        providers: Vec::new(),
        native: Vec::new(),
        intents: Vec::new(),
        deferred_services: vec![("demo".to_owned(), [9; 32])],
    };
    record_retained_declarations(base, &sample);
    let restored = lookup_retained_declarations(base).expect("recorded declarations");
    assert_eq!(restored.deferred_services, sample.deferred_services);
}
