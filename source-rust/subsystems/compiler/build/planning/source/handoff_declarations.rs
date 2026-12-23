//! In-process deduplication of captured dependency Product declarations within
//! one invocation. Source binding, Product selection, and independent dependency
//! checks run directly on every cold build with zero disk persistence.

use crate::build_evaluation_result::{ComputedBuildConfig, bundled_record::write_handoff_policy};
use record_storage::{Record, RecordLimits, RecordWriter};
use source_compiler::{compiler_binary_identity, core_artifact_digest};

thread_local! {
    static HANDOFF_BYTES: std::cell::Cell<Vec<u8>> = const { std::cell::Cell::new(Vec::new()) };
}

// Take the buffer out before encoding so nested package loads never observe the outer writer.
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

#[cfg(test)]
mod tests {
    use super::*;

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
            files.retain_selected_sources(|file| {
                file.source_id == first || file.source_id == second
            });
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
                config: Default::default(),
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
}
